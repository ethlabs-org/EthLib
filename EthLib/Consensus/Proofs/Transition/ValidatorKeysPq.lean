module

public import EthLib.Consensus.Proofs.Transition.ValidatorKeys
public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
public import EthLib.Consensus.Proofs.Transition.RegistrationKeys
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.BoundKeySteps
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.IzarValidators
import EthLib.Consensus.Proofs.Transition.LegacyValidatorExits
import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Mutators
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: distinct validator keys across the upgrade to Izar

The upgrade to Izar rewrites the key field of each validator.

So the keys before it are no prefix of the keys after it.

The keys stay distinct along a run from genesis at every fork, unless Keccak-256 collides.

That collision is two different inputs from which the upgrade derives one XMSS key.

An input is the BLS key of a validator, or the key and credentials of a leftover deposit.

Heze keeps the registered keys distinct.

The direct upgrade overwrites derived keys without comparing them.

A run crossing into Izar therefore assumes `AppliedKeysPossessed`.

Upstream EthLib `44f7f83b` proves the same for its Keccak-256 derivation.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The witness -/

/-- What `compute_legacy_xmss_pubkey` hashes: the BLS key and one domain byte. -/
def legacyKeyInput (key : BLSPubkey) : ByteArray :=
  (bytesOfVector key.bytes).push LEGACY_XMSS_PUBKEY_DOMAIN

/-- What the key of a leftover deposit hashes: its BLS key, its credentials and a domain byte. -/
def leftoverKeyInput (deposit : PendingDeposit) : ByteArray :=
  (bytesOfVector (deposit.pubkey.bytes ++ deposit.withdrawalCredentials)).push
    LEGACY_DEPOSIT_PUBKEY_DOMAIN

/-- Two different inputs of the list derive one XMSS key.

The upgrade to Izar hashes each input with Keccak-256 and pads the digest with zero bytes.

So this is a collision of Keccak-256. -/
def LegacyKeyCollision (inputs : List ByteArray) : Prop :=
  ∃ one ∈ inputs, ∃ other ∈ inputs, one ≠ other ∧ keccakBytes40 one = keccakBytes40 other

/-- Different BLS keys give different inputs. -/
theorem legacyKeyInput_injective : Function.Injective legacyKeyInput := by
  intro a b same
  have bytes := bytesOfVector_injective (ByteArray.ext
    (Array.push_inj_left.mp (congrArg ByteArray.data same)))
  cases a
  cases b
  exact congrArg _ bytes

/-- The input of a validator is shorter than that of a leftover deposit. -/
theorem legacyKeyInput_ne_leftoverKeyInput (key : BLSPubkey) (deposit : PendingDeposit) :
    legacyKeyInput key ≠ leftoverKeyInput deposit := by
  intro same
  have := congrArg ByteArray.size same
  simp [legacyKeyInput, leftoverKeyInput] at this

/-- A collision among some inputs is a collision among more inputs. -/
theorem LegacyKeyCollision.mono {keys more : List ByteArray} (sub : keys ⊆ more)
    (collision : LegacyKeyCollision keys) : LegacyKeyCollision more := by
  obtain ⟨one, oneIn, other, otherIn, differ, same⟩ := collision
  exact ⟨one, sub oneIn, other, sub otherIn, differ, same⟩

/-! ## The keys after the upgrade -/

/-- Two members of a list with distinct images under a map are equal when their images are. -/
private theorem eq_of_nodup_map {α β : Type} {f : α → β} :
    ∀ {l : List α}, (l.map f).Nodup → ∀ {a b : α}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, inA, _, _ => absurd inA (List.not_mem_nil)
  | x :: rest, distinct, a, b, inA, inB, same => by
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp inA with rfl | restA <;> rcases List.mem_cons.mp inB with rfl | restB
    · rfl
    · exact absurd (same ▸ List.mem_map_of_mem restB) distinct.1
    · exact absurd (same.symm ▸ List.mem_map_of_mem restA) distinct.1
    · exact eq_of_nodup_map distinct.2 restA restB same

/-- The XMSS key that `upgradePqKeys` writes: that of the PQ data, or the derived one. -/
theorem upgradePqKeys_xmssPubkey (data : Option (PQData)) (v : Validator) :
    (upgradePqKeys data v).xmssPubkey =
      match data with
      | some data => pqKey data
      | none => computeLegacyXmssPubkey v.pubkey.bytes := by
  unfold upgradePqKeys
  cases data <;> rfl

/-- The upgrade of the epochs of a validator keeps its key field. -/
theorem upgradePqValidator_pubkey {v w : Validator} {epoch delay : Epoch} {registered : Bool}
    (ok : upgradePqValidator epoch delay registered v = .ok w) : w.pubkey = v.pubkey := by
  rw [upgradePqValidator_eq ok]
  split <;> rfl

/-- An index with PQ data at the upgrade has a kept registration that gives it that data.

The key of a kept registration is the derived key of no validator of the state. -/
theorem upgradePqData_eq_some {pre : BeaconState preset .hegota} {index : Nat}
    {data : PQData} (found : upgradePqData pre index = some data) :
    ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data.toList,
      r.validatorIndex.toNat = index ∧ r.pqData = data ∧ r.targetIndex = r.validatorIndex ∧
        ∀ v ∈ pre.validators.data, computeLegacyXmssPubkey v.pubkey.bytes ≠ pqKey data := by
  unfold upgradePqData at found
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp found
  rw [Array.findRev?_eq_find?_reverse] at hr
  have holds := Array.find?_some hr
  have member := Array.mem_reverse.mp (Array.mem_of_find?_eq_some hr)
  rw [getValidatorPqRegistrations_eq_filter] at member
  obtain ⟨inList, fresh⟩ := Array.mem_filter.mp member
  simp only [Bool.and_eq_true, beq_iff_eq] at fresh
  refine ⟨r, Array.mem_toList_iff.mpr inList, by simpa using holds, rfl, fresh.1,
    fun v inside same => ?_⟩
  -- A kept registration avoids the derived key of every validator.
  have avoid := fresh.2
  simp at avoid
  exact avoid v inside same

/-- After the upgrade of a filtered Heze state to PQ, no two validators share a key.

Otherwise two BLS keys of the registry derive one XMSS key.

The self-registrations of the filtered state hold distinct keys.

A registered key is the derived key of no validator, so a registered and a derived key differ. -/
theorem upgradeToIzarMerged_pubkeysDistinct {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzarMerged config pre = .ok post)
    (distinct : PubkeysDistinct pre)
    (keys : (validatorPqKeys pre (by decide)).Nodup) :
    PubkeysDistinct post ∨ LegacyKeyCollision ((validatorKeys pre).map legacyKeyInput) := by
  by_cases collision : LegacyKeyCollision ((validatorKeys pre).map legacyKeyInput)
  · exact .inr collision
  refine .inl ?_
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToIzarMerged_validators ok)
  -- The key field after the upgrade is the request form of the registered or derived key.
  have keyAt : ∀ i (hi : i < pre.validators.data.size) (ho : i < post.validators.data.size),
      post.validators.data[i].pubkey = requestPubkey (match upgradePqData pre i with
        | some data => pqKey data
        | none => computeLegacyXmssPubkey pre.validators.data[i].pubkey.bytes) := by
    intro i hi ho
    obtain ⟨w, role, eq⟩ := each i hi ho
    rw [eq, upgradePqKeys_pubkey, upgradePqKeys_xmssPubkey, upgradePqValidator_pubkey role]
  unfold PubkeysDistinct validatorKeys
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro p q hp hq lt equal
  simp only [List.length_map, Array.length_toList] at hp hq
  simp only [List.getElem_map, Array.getElem_toList] at equal
  have hp' : p < pre.validators.data.size := size ▸ hp
  have hq' : q < pre.validators.data.size := size ▸ hq
  rw [keyAt p hp' hp, keyAt q hq' hq] at equal
  have inner := requestPubkey_injective equal
  -- Two positions before the upgrade hold different BLS keys.
  have before : pre.validators.data[p].pubkey ≠ pre.validators.data[q].pubkey := by
    have := List.pairwise_iff_getElem.mp distinct p q (by simpa [validatorKeys] using hp')
      (by simpa [validatorKeys] using hq') lt
    simpa [validatorKeys] using this
  cases dp : upgradePqData pre p <;> cases dq : upgradePqData pre q <;>
    simp only [dp, dq] at inner
  · -- Two derived keys meet only on a collision.
    exact collision ⟨_, List.mem_map_of_mem (List.mem_map_of_mem (Array.getElem_mem_toList hp')),
      _, List.mem_map_of_mem (List.mem_map_of_mem (Array.getElem_mem_toList hq')),
      fun same => before (legacyKeyInput_injective same), inner⟩
  · obtain ⟨-, -, -, -, -, notLegacy⟩ := upgradePqData_eq_some dq
    exact notLegacy _ (Array.getElem_mem hp') inner
  · obtain ⟨-, -, -, -, -, notLegacy⟩ := upgradePqData_eq_some dp
    exact notLegacy _ (Array.getElem_mem hq') inner.symm
  · -- Two registered keys are the keys of two registrations with different owners.
    obtain ⟨rp, memberP, indexP, rfl, selfP, -⟩ := upgradePqData_eq_some dp
    obtain ⟨rq, memberQ, indexQ, rfl, selfQ, -⟩ := upgradePqData_eq_some dq
    have sameR := eq_of_nodup_map keys (List.mem_filter.mpr ⟨memberP, by simp [selfP]⟩)
      (List.mem_filter.mpr ⟨memberQ, by simp [selfQ]⟩) inner
    subst sameR
    omega

/-- After the upgrade to Izar, no two validators share a key.

Otherwise two BLS keys of the registry before it derive one XMSS key.

The Heze state must hold distinct keys, and registrations with distinct keys and owners. -/
theorem upgradeToIzar_pubkeysDistinct {pre : BeaconState preset .hegota}
    {post : BeaconState preset .izar} (ok : upgradeToIzar config pre = .ok post)
    (distinct : PubkeysDistinct pre) (keys : PqKeysDistinct pre (by decide)) :
    PubkeysDistinct post ∨ LegacyKeyCollision ((validatorKeys pre).map legacyKeyInput) := by
  obtain ⟨merged, mid, merge, upgraded, midPost⟩ := upgradeToIzar_merged ok
  -- The filter keeps the key at every position.
  have positions := removeUnfinalizedPqRegistrations_positions merge
  have sameKeys : validatorKeys merged = validatorKeys pre := by
    refine List.ext_getElem (by simp [validatorKeys, positions.1]) fun i inMerged inPre => ?_
    simp only [validatorKeys, List.length_map, Array.length_toList] at inMerged inPre
    obtain ⟨w, found, keep⟩ := positions.2.2 i _ (Array.getElem?_eq_getElem inPre)
    simp only [validatorKeys, List.getElem_map, Array.getElem_toList,
      Option.some.inj ((Array.getElem?_eq_getElem inMerged).symm.trans found)]
    exact keep.1
  -- The filter keeps a sublist of the registrations.
  have regs : (validatorPqKeys merged (by decide)).Nodup := by
    rw [← merge]
    exact keys.removeUnfinalizedPqRegistrations.1
  have mergedDistinct : PubkeysDistinct merged := by
    unfold PubkeysDistinct
    rw [sameKeys]
    exact distinct
  subst midPost
  rcases upgradeToIzarMerged_pubkeysDistinct upgraded mergedDistinct regs with done | collision
  · exact .inl done
  · exact .inr (sameKeys ▸ collision)

/-! ## The direct upgrade -/

/-- No registration that the upgrade to Izar applies names a Keccak digest as its key.

The upgrade derives the key of an unregistered validator, and of a leftover deposit, that way.

`upgradeValidatorsToIzar` applies self-registrations through the finalized epoch's start slot.

It writes `pq_data[:40]` as the key, without a comparison with the keys that it derives.

A later registration is out of the premise, because the upgrade ignores it. -/
def AppliedKeysPossessed (state : BeaconState preset fork)
    (heze : .hegota ≤ fork ∧ fork < .izar) : Prop :=
  ∀ finalizedSlot, computeStartSlotAtEpoch preset state.finalizedCheckpoint.epoch =
      .ok finalizedSlot →
    ∀ r ∈ (state.validatorPqRegistrations heze).data.toList,
      isAppliedRegistration finalizedSlot r = true →
      ∀ data : ByteArray, pqKey r.pqData ≠ keccakBytes40 data

/-- From Izar, no queued deposit names a Keccak digest as its key.

There a deposit joins the queue only by a late registration, with the key registered. -/
def QueuedKeysPossessed (state : BeaconState preset fork) : Prop :=
  ∀ pq : .pq ≤ fork, ∀ d ∈ (state.pendingDeposits (Nat.le_trans (by decide) pq)).data,
    ∀ data : ByteArray, requestXmssPubkey d.pubkey.bytes ≠ keccakBytes40 data

/-- A validator with its effective balance cleared: what the update of effective balances keeps. -/
private def stripEffective (v : Validator) : Validator := { v with effectiveBalance := 0 }

/-- The update of effective balances changes no field of a validator but its effective balance. -/
private theorem processEffectiveBalanceUpdates_stripped {fork : Fork}
    {s t : BeaconState preset fork} (ok : processEffectiveBalanceUpdates s = .ok t) (k : Nat) :
    (t.validators.data[k]?).map stripEffective = (s.validators.data[k]?).map stripEffective := by
  refine processEffectiveBalanceUpdates_induction
    (fun u : BeaconState preset fork =>
      (u.validators.data[k]?).map stripEffective = (s.validators.data[k]?).map stripEffective)
    (fun current index next held step => ?_) rfl ok
  obtain ⟨v, -, r, found, -, -, set⟩ := IzarEffectiveBalance.updateEffectiveBalance_ok step
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  rw [← held]
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  split
  · rename_i same
    subst same
    rw [found]
    rfl
  · rfl

/-- The consolidations of the direct upgrade change only the balances. -/
private theorem processConsolidations_validators {pre : BeaconState preset .hegota}
    {epoch : Epoch}
    {party : BeaconState preset .pq → ValidatorIndex → Except AccessorError ConsolidationParty}
    {cap : BeaconState preset .pq → ValidatorIndex → Except AccessorError Gwei}
    {s t : BeaconState preset .pq} (ok : processConsolidations pre epoch party cap s = .ok t) :
    t.validators = s.validators := by
  unfold processConsolidations at ok
  obtain ⟨_, -, fold⟩ := bind_ok_iff.mp ok
  unfold processConsolidationsWith at fold
  refine foldlM_ok_invariant (fun a : BeaconState preset .pq => a.validators = s.validators)
    ?_ rfl fold
  rintro a ⟨source, target⟩ b same step
  simp only [bind_ok_iff] at step
  obtain ⟨_, -, _, -, applied⟩ := step
  split at applied
  · simp only [applyConsolidation, bind_ok_iff] at applied
    obtain ⟨_, -, _, -, _, -, _, -, _, lowered, raised⟩ := applied
    obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
    obtain ⟨_, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
    exact same
  · cases applied
    exact same

/-- The legacy exit of a validator keeps its key field. -/
private theorem legacyValidatorExit_pubkey {currentEpoch withdrawable : Epoch} {old v : Validator} :
    (legacyValidatorExit currentEpoch withdrawable old v).pubkey = v.pubkey := by
  unfold legacyValidatorExit
  split
  · rfl
  split
  · rfl
  split <;> rfl

/-- After the direct upgrade each old validator keeps what `read` reads of its record.

`read` must not depend on the effective balance or on the dates that a legacy exit writes. -/
private theorem upgradeToIzar1880_read {α : Type} (read : Validator → α)
    -- Clearing the effective balance does not change what `read` reads.
    (stripped : ∀ v, read (stripEffective v) = read v)
    -- Writing the dates of a legacy exit does not change what `read` reads.
    (dated : ∀ epoch withdrawable old v,
      read (legacyValidatorExit epoch withdrawable old v) = read v)
    {pre : BeaconState preset .hegota}
    -- The direct upgrade from Heze takes `pre` to `post`.
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    -- Converting the validators of `pre` gives the records `vs`.
    ∃ vs : Array IzarValidator, upgradeValidatorsToIzar LegacyKeccak.computeLegacyXmssPubkey
        LegacyKeccak.computeLegacyVrfRoot
        (izarSweepThreshold preset preset.MAX_EFFECTIVE_BALANCE_IZAR) pre = .ok vs ∧
      -- At each old index, `read` reads the same of `post` as of the record in `vs`.
      ∀ k < pre.validators.data.size, (post.validators.data[k]?).map read =
        (vs[k]?).map fun w : IzarValidator => read (IzarUpgrade.record w) := by
  unfold upgradeToIzar1880 at ok
  obtain ⟨epoch, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨vs, converted, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨builders, payments, withdrawals⟩, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨start, built, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨moved, transfers, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨exited, exits, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨applied, leftovers, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨updated, balances, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨sets, drawn, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, result⟩ := bind_ok_iff.mp ok
  cases result
  refine ⟨vs, converted, fun k within => ?_⟩
  -- The first state holds the records.
  have first : start.validators.data = vs.map IzarUpgrade.record := by
    unfold IzarUpgrade.initial at built
    simp only at built
    split at built
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at built
      obtain ⟨_, -, rfl⟩ := built
      rfl
    · simp [liftSsz, Except.mapError, bind, Except.bind] at built
  have kept := processConsolidations_validators (liftAccessor_ok.mp transfers)
  -- The last steps keep the registry.
  have drawnKept := congrArg BeaconState.validators
    (upgradeAttestingSets_frame (liftAccessor_ok.mp drawn))
  simp only at drawnKept
  have updatedRead := processEffectiveBalanceUpdates_stripped balances k
  have readOf : ∀ o : Option Validator, o.map read = (o.map stripEffective).map read :=
    fun o => by cases o <;> simp [stripped]
  show (sets.validators.data[k]?).map read = _
  rw [drawnKept, readOf, updatedRead, ← readOf]
  -- The legacy exits keep each key.
  have exitsRun := liftAccessor_ok.mp exits
  unfold initiateLegacyValidatorExits at exitsRun
  obtain ⟨_, -, exitsRun⟩ := bind_ok_iff.mp exitsRun
  rw [kept, first] at exitsRun
  obtain ⟨size, each⟩ := legacyValidatorExitsWith_ok_iff.mp exitsRun
  have exitedSize : k < exited.size := by
    rw [size, Array.size_map, upgradeValidatorsToIzar_size converted]
    exact within
  -- The leftover deposits keep each validator at its position.
  rw [(IzarUpgrade.processLegacyDeposits_frame leftovers).getElem? exitedSize]
  show (exited[k]?).map read = _
  by_cases inside : k < (vs.map IzarUpgrade.record).size
  · obtain ⟨old, -, same, changed⟩ := each k inside
    have key : read (exited[k]'(by omega)) = read (vs.map IzarUpgrade.record)[k] := by
      cases legacy : IzarUpgrade.legacy old (vs.map IzarUpgrade.record)[k]
      · rw [same legacy]
      · rw [changed legacy, dated]
    rw [Array.getElem?_eq_getElem (by omega), Option.map_some, key]
    simp only [Array.size_map] at inside
    simp [Array.getElem?_eq_getElem inside]
  · simp only [Array.size_map] at inside
    rw [Array.getElem?_eq_none (by simp at size; omega), Array.getElem?_eq_none (by omega)]
    rfl

/-- After the direct upgrade each validator holds the request form of the key of its record. -/
theorem upgradeToIzar1880_pubkeys {pre : BeaconState preset .hegota}
    -- The direct upgrade from Heze takes `pre` to `post`.
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) :
    -- Converting the validators of `pre` gives the records `vs`.
    ∃ vs : Array IzarValidator, upgradeValidatorsToIzar LegacyKeccak.computeLegacyXmssPubkey
        LegacyKeccak.computeLegacyVrfRoot
        (izarSweepThreshold preset preset.MAX_EFFECTIVE_BALANCE_IZAR) pre = .ok vs ∧
      -- At each old index, `post` holds the request form of the key of the record in `vs`.
      ∀ k < pre.validators.data.size,
        (post.validators.data[k]?).map (fun v : Validator => v.pubkey) =
        (vs[k]?).map fun w : IzarValidator => requestPubkey w.pubkey :=
  upgradeToIzar1880_read (fun v : Validator => v.pubkey) (fun _ => rfl)
    (fun _ _ _ _ => legacyValidatorExit_pubkey) ok

/-- An old validator that is not legacy after the upgrade holds the key of a registration.

The upgrade applied that registration. -/
theorem upgradeToIzar1880_registered {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (after : post.validators.data[i]? = some w) (other : IzarUpgrade.legacy v w = false) :
    ∃ slot, computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch = .ok slot ∧
      ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data.toList,
        isAppliedRegistration slot r = true ∧ w.pubkey = requestPubkey (pqKey r.pqData) := by
  have inside := (Array.getElem?_eq_some_iff.mp before).1
  obtain ⟨vs, converted, keyAt⟩ := upgradeToIzar1880_read
    (fun v : Validator => (v.pubkey, v.xmssPubkey)) (fun _ => rfl)
    (fun _ _ _ _ => by unfold legacyValidatorExit; split_ifs <;> rfl) ok
  obtain ⟨slot, start, -⟩ := upgradeValidatorsToIzar_getElem? converted
  have key := keyAt i inside
  rw [after, Option.map_some] at key
  cases held : lastAppliedRegistration slot (pre.validatorPqRegistrations (by decide)).data.toList
      none i with
  | none =>
    -- Without a registration the record holds the key derived from the BLS key.
    rw [upgradeValidatorsToIzar_unregistered converted start before held, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at key
    have legacy : IzarUpgrade.legacy v w = true := by
      unfold IzarUpgrade.legacy
      rw [key.2]
      exact beq_self_eq_true _
    rw [legacy] at other
    cases other
  | some r =>
    obtain ⟨record, atIndex, registered, -⟩ :=
      upgradeValidatorsToIzar_registered converted start before held
    rw [atIndex, Option.map_some, Option.some.injEq, Prod.mk.injEq] at key
    rcases lastAppliedRegistration_some held with none | ⟨member, applied, -⟩
    · cases none
    · exact ⟨slot, start, r, member, applied, by rw [key.1, IzarUpgrade.record, registered]⟩

/-! ## The deposits left at the upgrade -/

/-- Each pending deposit is one of `known`, or it names the key of a validator.

The upgrade to Electra queues deposits for validators, so an earlier queue misses these. -/
def QueueKnown (known : List PendingDeposit) (state : BeaconState preset fork) : Prop :=
  ∀ electra : .pectra ≤ fork, ∀ d ∈ (state.pendingDeposits electra).data,
    d ∈ known ∨ d.pubkey ∈ validatorKeys state

/-- A step that keeps the keys and queues only deposits for validators keeps the queue known. -/
private theorem QueueKnown.of_push {known : List PendingDeposit} {s t : BeaconState preset fork}
    (held : QueueKnown known s) (keys : validatorKeys t = validatorKeys s)
    (pushed : ∀ electra : .pectra ≤ fork, ∀ d ∈ (t.pendingDeposits electra).data,
      d ∈ (s.pendingDeposits electra).data ∨ d.pubkey ∈ validatorKeys s) : QueueKnown known t := by
  intro electra d member
  rw [keys]
  exact (pushed electra d member).elim (held electra d) .inr

/-- The key of a validator that a state holds is a key of its registry. -/
private theorem pubkey_mem_validatorKeys {state : BeaconState preset fork} {index : ValidatorIndex}
    {v : Validator} (found : getValidator state index = .ok v) : v.pubkey ∈ validatorKeys state :=
  List.mem_map_of_mem (Array.mem_toList_iff.mpr (mem_of_getValidator found))

/-- The upgrade to Electra queues only deposits for validators. -/
private theorem upgradeToElectra_queueKnown {pre : BeaconState preset .dencun}
    {post : BeaconState preset .pectra} (ok : upgradeToElectra config pre = .ok post)
    (known : List PendingDeposit) : QueueKnown known post := by
  simp only [upgradeToElectra, bind_ok_iff] at ok
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := ok
  refine foldlM_ok_invariant (QueueKnown known) (fun s i t held step => ?_)
    (foldlM_ok_invariant (QueueKnown known) (fun s i t held step => ?_) ?_ queued) compounded
  · refine held.of_push (validatorKeys_eq_of_prefix_size
      (frame_queueCompoundingExcess step).toFrame.pubkeysPrefix
      (electraKept_queueCompoundingExcess step).1.1) fun electra d member => ?_
    rcases queueCompoundingExcess_cases step with rfl | ⟨_, -, -, queueOk⟩
    · exact .inl member
    obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps queueOk
    unfold QueueExcessActiveBalanceRun.result at member
    split at member
    · rename_i above
      rw [show ({ run.lowered with pendingDeposits := fun _ => run.pending } :
        BeaconState preset .pectra).pendingDeposits electra = run.pending from rfl,
        appendWithinLimit_data (run.pendingOk above), Array.mem_push] at member
      rcases member with old | rfl
      · exact .inl old
      · exact .inr (pubkey_mem_validatorKeys (run.validatorOk above))
    · exact .inl member
  · refine held.of_push (validatorKeys_eq_of_prefix_size
      (frame_queuePreActivation step).toFrame.pubkeysPrefix
      (electraKept_queuePreActivation step).1.1) fun electra d member => ?_
    obtain ⟨_, _, _, _, _, found, -, appended, -, rfl⟩ := queuePreActivation_steps step
    rw [appendWithinLimit_data appended, Array.mem_push] at member
    rcases member with old | rfl
    · exact .inl old
    · exact .inr (pubkey_mem_validatorKeys found)
  · -- The queue starts empty.
    intro electra d member
    have empty : ¬ Fork.pectra ≤ Fork.dencun := by decide
    simp [carryFields, empty] at member

/-- An upgrade before Izar keeps the queue known. -/
theorem upgradeNext_queueKnown {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (early : post.val.fork < .izar)
    {known : List PendingDeposit} (held : QueueKnown known pre.state) :
    QueueKnown known post.val.state := by
  have keys := validatorKeys_eq_of_prefix_size
    ((upgradeFrame_upgradeNext ok).pubkeysPrefix early)
    (upgradeNext_validators_size_eq ok (Nat.lt_trans early (by decide)))
  -- From Electra an upgrade keeps each deposit of the queue, or drops it.
  have carried : ∀ (before : .pectra ≤ pre.fork) (electra : .pectra ≤ post.val.fork),
      (∀ d ∈ (post.val.state.pendingDeposits electra).data,
        d ∈ (pre.state.pendingDeposits before).data) → QueueKnown known post.val.state := by
    intro before electra sub _ d member
    rw [keys]
    exact held before d (sub d member)
  clear keys
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  case dencun =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    exact upgradeToElectra_queueKnown upgraded known
  case pectra =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToFulu, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at upgraded
    obtain ⟨_, -, rfl⟩ := upgraded
    exact carried (by dsimp; decide) (by dsimp; decide) fun _ member => member
  case fusaka =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    exact carried (by dsimp; decide) (by dsimp; decide) fun _ member => Array.mem_toList_iff.mp
      ((upgradeToGloas_pendingDeposits_sublist upgraded).subset (Array.mem_toList_iff.mpr member))
  case glamsterdam =>
    obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact carried (by dsimp; decide) (by dsimp; decide) fun _ member => member
  case hegota =>
    obtain ⟨_, -, rfl⟩ := ok
    exact absurd early (by dsimp; decide)
  case phase0 =>
    obtain ⟨_, -, rfl⟩ := ok
    exact fun electra => absurd electra (by dsimp; decide)
  all_goals
    subst ok
    exact fun electra => absurd electra (by dsimp; decide)

/-- The dictionary of the Heze keys misses no key of the registry. -/
private theorem not_mem_of_knownKeys_eq_none {pre : BeaconState preset .hegota}
    {key : BLSPubkey} (missing : (IzarUpgrade.knownKeys pre)[key]? = none) :
    key ∉ validatorKeys pre := by
  unfold IzarUpgrade.knownKeys at missing
  rw [← Array.foldl_toList, Array.toList_zipIdx] at missing
  suffices ∀ (xs : List (Validator × Nat)) (m : Std.TreeMap BLSPubkey Nat),
      (xs.foldl (fun m x => m.insert x.1.pubkey x.2) m)[key]? = none →
        m[key]? = none ∧ ∀ x ∈ xs, x.1.pubkey ≠ key by
    intro member
    obtain ⟨v, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨position, atPosition⟩ := List.mem_iff_getElem?.mp inside
    exact (this _ _ missing).2 (v, position)
      (List.mk_mem_zipIdx_iff_getElem?.mpr atPosition) rfl
  intro xs
  induction xs with
  | nil => exact fun _ held => ⟨held, by simp⟩
  | cons x xs ih =>
    intro m held
    obtain ⟨inserted, rest⟩ := ih _ held
    rw [Std.TreeMap.getElem?_insert] at inserted
    split at inserted
    · cases inserted
    · rename_i differ
      refine ⟨inserted, List.forall_mem_cons.mpr ⟨fun same => differ ?_, rest⟩⟩
      rw [same]
      exact Std.ReflCmp.compare_self

/-- The upgrade preserves distinct keys unless two inputs derive one XMSS key.

The inputs are those of the registry, and those of the deposits left in the Heze queue.

`queued` holds each of these deposits whose key no validator holds.

Heze must have distinct validator keys and registrations with distinct keys and owners.

Applied registrations must also satisfy `AppliedKeysPossessed`. -/
theorem upgradeToIzar1880_pubkeysDistinct {pre : BeaconState preset .hegota}
    -- The direct upgrade from Heze takes `pre` to `post`.
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post)
    -- Each validator of `pre` has one balance, and no two validators of `pre` share a key.
    (matched : BalancesMatch pre) (distinct : PubkeysDistinct pre)
    -- The self-registrations of `pre` hold distinct keys, one for each validator.
    (keys : PqKeysDistinct pre (by decide))
    -- No registration of `pre` that the upgrade applies names a Keccak digest as its key.
    (possessed : AppliedKeysPossessed pre (by decide)) {queued : List PendingDeposit}
    -- Each pending deposit of `pre` is in `queued`, or it names the key of a validator.
    (leftover : QueueKnown queued pre) :
    -- The keys of `post` are distinct.
    PubkeysDistinct post ∨ LegacyKeyCollision
      -- Or two inputs of the registry and of the leftover deposits derive one XMSS key.
      ((validatorKeys pre).map legacyKeyInput ++ queued.map leftoverKeyInput) := by
  by_cases collision : LegacyKeyCollision
      ((validatorKeys pre).map legacyKeyInput ++ queued.map leftoverKeyInput)
  · exact .inr collision
  refine .inl ?_
  obtain ⟨vs, converted, keyAt⟩ := upgradeToIzar1880_pubkeys ok
  obtain ⟨s, slot, -⟩ := upgradeValidatorsToIzar_getElem? converted
  have vsSize := upgradeValidatorsToIzar_size converted
  -- The record key of each index: that of its applied registration, or the derived one.
  have recordKey : ∀ k (hk : k < pre.validators.data.size), ∃ w, vs[k]? = some w ∧
      ((∃ r ∈ (pre.validatorPqRegistrations (by decide)).data.toList,
          isAppliedRegistration s r = true ∧ r.targetIndex = r.validatorIndex ∧
          r.validatorIndex.toNat = k ∧ w.pubkey = pqKey r.pqData) ∨
        w.pubkey = computeLegacyXmssPubkey pre.validators.data[k].pubkey.bytes) := by
    intro k hk
    have before := Array.getElem?_eq_getElem hk
    cases held : lastAppliedRegistration s (pre.validatorPqRegistrations (by decide)).data.toList
        none k with
    | none =>
      have := upgradeValidatorsToIzar_unregistered converted slot before held
      exact ⟨_, this, .inr rfl⟩
    | some r =>
      obtain ⟨w, found, key, -⟩ := upgradeValidatorsToIzar_registered converted slot before held
      rcases lastAppliedRegistration_some held with start | ⟨member, applied, index⟩
      · cases start
      · have self : r.targetIndex = r.validatorIndex := by
          simp only [isAppliedRegistration, Bool.and_eq_true, beq_iff_eq] at applied
          exact applied.2.symm
        exact ⟨w, found, .inl ⟨r, member, applied, self, index, key⟩⟩
  obtain ⟨created, sub, unknown, createdDistinct, createdAt⟩ :=
    upgradeToIzar1880_created matched ok
  -- The input of an old validator, and that of a created one, are inputs of the list.
  have oldInput : ∀ k (hk : k < pre.validators.data.size),
      legacyKeyInput pre.validators.data[k].pubkey ∈
        (validatorKeys pre).map legacyKeyInput ++ queued.map leftoverKeyInput := fun k hk =>
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem (Array.getElem_mem_toList hk)))
  have newInput : ∀ d ∈ created, leftoverKeyInput d ∈
      (validatorKeys pre).map legacyKeyInput ++ queued.map leftoverKeyInput := fun d member =>
    List.mem_append_right _ (List.mem_map_of_mem
      ((leftover (by decide) d (Array.mem_toList_iff.mp (sub.subset member))).resolve_right
        (not_mem_of_knownKeys_eq_none (unknown d member))))
  unfold PubkeysDistinct validatorKeys
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro p q hp hq lt equal
  simp only [List.length_map, Array.length_toList] at hp hq
  simp only [List.getElem_map, Array.getElem_toList] at equal
  -- The key of an old validator after the upgrade is that of its record.
  have oldKey : ∀ k (inPre : k < pre.validators.data.size) (hk : k < post.validators.data.size),
      ∀ w, vs[k]? = some w → post.validators.data[k].pubkey = requestPubkey w.pubkey := by
    intro k inPre hk w found
    have key := keyAt k inPre
    rw [Array.getElem?_eq_getElem hk, Option.map_some, found, Option.map_some,
      Option.some.injEq] at key
    exact key
  -- The key of a created validator is derived from its deposit.
  have newKey : ∀ k (hk : k < post.validators.data.size), ¬ k < pre.validators.data.size →
      ∃ d, created[k - pre.validators.data.size]? = some d ∧
        post.validators.data[k].pubkey = requestPubkey (IzarUpgrade.leftoverKey d) := by
    intro k hk out
    refine createdAt _ _ ?_
    rw [Nat.add_sub_cancel' (Nat.le_of_not_lt out), Array.getElem?_eq_getElem hk]
  by_cases inQ : q < pre.validators.data.size
  · have inP : p < pre.validators.data.size := Nat.lt_trans lt inQ
    obtain ⟨wp, foundP, roleP⟩ := recordKey p inP
    obtain ⟨wq, foundQ, roleQ⟩ := recordKey q inQ
    rw [oldKey p inP hp wp foundP, oldKey q inQ hq wq foundQ] at equal
    have inner := requestPubkey_injective equal
    -- Two positions before the upgrade hold different BLS keys.
    have differ : pre.validators.data[p].pubkey ≠ pre.validators.data[q].pubkey := by
      have := List.pairwise_iff_getElem.mp distinct p q (by simpa [validatorKeys] using inP)
        (by simpa [validatorKeys] using inQ) lt
      simpa [validatorKeys] using this
    rcases roleP with ⟨rp, memberP, appliedP, selfP, indexP, keyP⟩ | derivedP <;>
      rcases roleQ with ⟨rq, memberQ, appliedQ, selfQ, indexQ, keyQ⟩ | derivedQ
    · -- Two registered keys belong to two registrations, which name different owners.
      rw [keyP, keyQ] at inner
      have sameR := eq_of_nodup_map keys.1 (List.mem_filter.mpr ⟨memberP, by simp [selfP]⟩)
        (List.mem_filter.mpr ⟨memberQ, by simp [selfQ]⟩) inner
      subst sameR
      omega
    · -- A registered key is the derived key of no other validator.
      rw [keyP, derivedQ] at inner
      exact possessed s slot rp memberP appliedP _ inner
    · rw [derivedP, keyQ] at inner
      exact possessed s slot rq memberQ appliedQ _ inner.symm
    · -- Two derived keys meet only on a collision.
      rw [derivedP, derivedQ] at inner
      exact collision ⟨_, oldInput p inP, _, oldInput q inQ,
        fun same => differ (legacyKeyInput_injective same), inner⟩
  obtain ⟨dq, atQ, keyQ⟩ := newKey q hq inQ
  by_cases inP : p < pre.validators.data.size
  · obtain ⟨wp, foundP, roleP⟩ := recordKey p inP
    rw [oldKey p inP hp wp foundP, keyQ] at equal
    have inner := requestPubkey_injective equal
    rcases roleP with ⟨rp, memberP, appliedP, -, -, keyP⟩ | derivedP
    · -- A registered key is no Keccak digest, so no deposit derives it.
      rw [keyP] at inner
      exact possessed s slot rp memberP appliedP _ inner
    · -- A validator and a deposit hash inputs of different sizes.
      rw [derivedP] at inner
      exact collision ⟨_, oldInput p inP, _, newInput dq (List.mem_of_getElem? atQ),
        legacyKeyInput_ne_leftoverKeyInput _ _, inner⟩
  · -- The upgrade creates one validator for each derived key.
    obtain ⟨dp, atP, keyP⟩ := newKey p hp inP
    rw [keyP, keyQ] at equal
    have inner := requestPubkey_injective equal
    obtain ⟨insideP, rfl⟩ := List.getElem?_eq_some_iff.mp atP
    obtain ⟨insideQ, rfl⟩ := List.getElem?_eq_some_iff.mp atQ
    exact List.pairwise_iff_getElem.mp createdDistinct _ _ (by simpa using insideP)
      (by simpa using insideQ) (by omega) (by simpa using inner)

/-! ## The keys along a run -/

/-- An upgrade that reaches Izar keeps the keys distinct, unless two inputs derive one key.

The registrations before it must hold distinct keys and owners, and be held by their owners. -/
theorem upgradeNext_keysDistinct_of_pq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    -- The next upgrade takes `pre` to `post`, at Izar or later.
    (ok : upgradeNext config checks pre = .ok post) (late : .izar ≤ post.val.fork)
    -- Each validator of `pre` has one balance, and no two validators of `pre` share a key.
    (matched : BalancesMatch pre.state) (distinct : PubkeysDistinct pre.state)
    -- At Heze the self-registrations of `pre` hold distinct keys, one for each validator.
    (registrations : ∀ heze : .hegota ≤ pre.fork ∧ pre.fork < .izar,
      PqKeysDistinct pre.state heze)
    -- At Heze no registration that the upgrade applies names a Keccak digest as its key.
    (possessed : ∀ heze : .hegota ≤ pre.fork ∧ pre.fork < .izar,
      AppliedKeysPossessed pre.state heze)
    -- Each pending deposit of `pre` is in `queued`, or it names the key of a validator.
    {queued : List PendingDeposit} (leftover : QueueKnown queued pre.state) :
    -- The keys of `post` are distinct, and from Izar its queued keys are distinct and new.
    (PubkeysDistinct post.val.state ∧ ∀ pq : .pq ≤ post.val.fork, KeysDistinct pq post.val.state) ∨
      -- Or two inputs of the registry and of the leftover deposits derive one XMSS key.
      LegacyKeyCollision
        ((validatorKeys pre.state).map legacyKeyInput ++ queued.map leftoverKeyInput) := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  case hegota =>
    -- The direct upgrade goes from Heze to the complete Izar state, tagged PQ.
    have heze : Fork.hegota ≤ Fork.hegota ∧ Fork.hegota < Fork.izar := ⟨by decide, by decide⟩
    refine (upgradeToIzar1880_pubkeysDistinct upgraded matched distinct (registrations heze)
      (possessed heze) leftover).imp_left fun after => ⟨after, fun _ => ?_⟩
    -- The queue starts empty.
    have queue := upgradeToIzar1880_pendingDeposits upgraded
    exact ⟨after, by rw [queue]; simp, by rw [queue]; simp, by rw [queue]; simp⟩
  all_goals exact absurd late (by dsimp; decide)

/-- The pending deposits of a state, none before Electra. -/
def queuedDeposits (state : BeaconState preset fork) : List PendingDeposit :=
  if electra : .pectra ≤ fork then (state.pendingDeposits electra).data.toList else []

/-- What the upgrade to Izar of a step hashes to derive XMSS keys.

For the slot step that reaches Izar they are read from the state after the slot.

Each validator and each builder gives its BLS key.

Each pending deposit gives its BLS key and its credentials, since it may create a validator.

No other step derives a key. -/
def Step.legacyKeys {before after : ForkedBeaconState preset} :
    Step config checks before after → List ByteArray
  | .slot _ =>
    if before.fork < .izar ∧ .izar ≤ after.fork then
      match advanceSlot config checks before.state with
      | .ok advanced => (validatorKeys advanced ++
          (if gloas : .glamsterdam ≤ before.fork then builderKeys advanced gloas else [])).map
            legacyKeyInput ++ (queuedDeposits advanced).map leftoverKeyInput
      | .error _ => []
    else []
  | .block .. => []

/-- What the upgrade to Izar of a run hashes to derive XMSS keys. -/
def Run.legacyKeys {first last : ForkedBeaconState preset} :
    Run config checks first last → List ByteArray
  | .nil => []
  | .snoc pre step => pre.legacyKeys ++ step.legacyKeys

/-- A run that ends before Izar derives no key. -/
theorem Run.legacyKeys_eq_nil {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (early : last.fork < .izar) : run.legacyKeys = [] := by
  induction run with
  | nil => rfl
  | snoc pre step ih =>
    have middle := Nat.lt_of_le_of_lt step.chainStep.fork_le early
    have late : ¬ (Fork.izar ≤ _) := Nat.not_le_of_lt early
    cases step <;> simp [Run.legacyKeys, Step.legacyKeys, ih middle, late]

/-- A step that crosses into Izar applies no registration for a Keccak digest.

The condition reads the Heze state at the end of the slot, before the upgrade. -/
def Step.AppliedKeysPossessed {before after : ForkedBeaconState preset} :
    Step config checks before after → Prop
  | .slot _ => before.fork < .izar → .izar ≤ after.fork → ∀ advanced,
      advanceSlot config checks before.state = .ok advanced →
      ∀ heze : .hegota ≤ before.fork ∧ before.fork < .izar,
        EthLib.Consensus.AppliedKeysPossessed advanced heze
  | .block .. => True

/-- **No registration that a run applies names a Keccak digest as its key.**

The upgrade to Izar applies Heze registrations, and later blocks apply late registrations.

The upgrade derives other keys itself: a Keccak-256 digest, padded with eight zero bytes.

They go to the validators without a registration and to those of leftover deposits.

The registration contract (EIP-8483) checks a proof of possession for each registered key.

So whoever registers a key holds its secret, and nobody holds a secret for a Keccak digest.

The transition does not check this, so a theorem that needs it takes this premise.

Any key whose last eight bytes are not all zero meets it (`ne_keccakBytes40_of_extract_tail_ne`).

It asks nothing of an unregistered validator, slashed or not, nor of a leftover deposit. -/
def Run.RegistrationsPossessed {first last : ForkedBeaconState preset} :
    Run config checks first last → Prop
  | .nil => True
  | .snoc pre step => pre.RegistrationsPossessed ∧ step.AppliedKeysPossessed ∧
      QueuedKeysPossessed last.state

/-- The part of `Run.RegistrationsPossessed` about the upgrade to Izar.

It is all that distinct keys need, and a run that does not cross into Izar has it. -/
def Run.AppliedKeysPossessed {first last : ForkedBeaconState preset} :
    Run config checks first last → Prop
  | .nil => True
  | .snoc pre step => pre.AppliedKeysPossessed ∧ step.AppliedKeysPossessed

/-- The premise on every registration covers those of the upgrade. -/
theorem Run.RegistrationsPossessed.applied {first last : ForkedBeaconState preset}
    {run : Run config checks first last} (possessed : run.RegistrationsPossessed) :
    run.AppliedKeysPossessed := by
  induction run with
  | nil => trivial
  | snoc pre step ih => exact ⟨ih possessed.1, possessed.2.1⟩

/-- The registrations of a run are held by their owners in its first part too. -/
theorem Run.RegistrationsPossessed.of_append
    {first middle last : ForkedBeaconState preset}
    {one : Run config checks first middle} {two : Run config checks middle last}
    (possessed : (one.append two).RegistrationsPossessed) : one.RegistrationsPossessed := by
  induction two with
  | nil => exact possessed
  | snoc pre step ih => exact ih possessed.1

/-- The registrations of two runs in a row are held by their owners if those of each run are. -/
theorem Run.RegistrationsPossessed.append
    {first middle last : ForkedBeaconState preset}
    {one : Run config checks first middle} {two : Run config checks middle last}
    (first : one.RegistrationsPossessed) (second : two.RegistrationsPossessed) :
    (one.append two).RegistrationsPossessed := by
  induction two with
  | nil => exact first
  | snoc pre step ih => exact ⟨ih second.1, second.2⟩

/-- The registrations of the upgrade are held by their owners in the first part of a run too. -/
theorem Run.AppliedKeysPossessed.of_append
    {first middle last : ForkedBeaconState preset}
    {one : Run config checks first middle} {two : Run config checks middle last}
    (possessed : (one.append two).AppliedKeysPossessed) : one.AppliedKeysPossessed := by
  induction two with
  | nil => exact possessed
  | snoc pre step ih => exact ih possessed.1

/-- The premise on the upgrade covers two runs in a row if it covers each. -/
theorem Run.AppliedKeysPossessed.append
    {first middle last : ForkedBeaconState preset}
    {one : Run config checks first middle} {two : Run config checks middle last}
    (first : one.AppliedKeysPossessed) (second : two.AppliedKeysPossessed) :
    (one.append two).AppliedKeysPossessed := by
  induction two with
  | nil => exact first
  | snoc pre step ih => exact ⟨ih second.1, second.2⟩

/-- A run that does not cross into Izar asks nothing of the upgrade's registrations.

Its only premise is that it ends before Izar or starts from Izar, so no step crosses. -/
theorem Run.appliedKeysPossessed_of_uncrossed {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (uncrossed : IzarUncrossed first.fork last.fork) :
    run.AppliedKeysPossessed := by
  induction run with
  | nil => trivial
  | @snoc middle last pre step ih =>
    have before := fork_le_of_chainSteps pre.chainSteps
    have after := step.chainStep.fork_le
    refine ⟨ih (uncrossed.prefix after), ?_⟩
    cases step with
    | slot _ =>
      -- No slot step crosses into Izar.
      intro early late
      rcases uncrossed with ended | started
      · exact absurd (Nat.lt_of_le_of_lt late ended) (Nat.lt_irrefl _)
      · exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans started before) early) (Nat.lt_irrefl _)
    | block _ _ _ _ => trivial

/-- A run that ends before Izar applies no registration. -/
theorem Run.registrationsPossessed_of_lt_izar {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (early : last.fork < .izar) :
    run.RegistrationsPossessed := by
  have applied := run.appliedKeysPossessed_of_uncrossed (.inl early)
  induction run with
  | nil => trivial
  | snoc pre step ih =>
    exact ⟨ih (Nat.lt_of_le_of_lt step.chainStep.fork_le early) applied.1, applied.2,
      fun pq => absurd (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq) (Nat.not_le_of_lt early)⟩

/-- A state that Gloas upgrades into Heze holds no registration. -/
private theorem upgradeToHeze_appliedKeysPossessed {pre : BeaconState preset .glamsterdam}
    {post : BeaconState preset .hegota} (ok : upgradeToHeze config pre = .ok post) :
    AppliedKeysPossessed post (by decide) := by
  obtain rfl := upgradeToHeze_ok_iff.mp ok
  intro _ _ r member
  simp [upgradeHezeFields] at member

/-- An upgrade into Heze starts with no registration, so its registrations are held. -/
theorem upgradeNext_appliedKeysPossessed {x : ForkedBeaconState preset}
    {y : {post : ForkedBeaconState preset // x.fork < post.fork}}
    (ok : upgradeNext config checks x = .ok y) (late : .hegota ≤ y.val.fork)
    (before : y.val.fork < .izar) : AppliedKeysPossessed y.val.state ⟨late, before⟩ := by
  obtain ⟨fork, s⟩ := x
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  all_goals first
    | exact upgradeToHeze_appliedKeysPossessed upgraded
    | exact absurd late (by dsimp; decide)
    | exact absurd before (by dsimp; decide)

/-- **Along a run from genesis, no two validators share a key, at every fork.**

From Izar the queued late registrations count too: none names a key that is in use.

Otherwise the upgrade to Izar derives one XMSS key from two different inputs.

That is a collision of Keccak-256. -/
theorem Run.keysDistinct_or_legacyKeyCollision {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (genesis : Genesis config checks g)
    (possessed : run.AppliedKeysPossessed) :
    (PubkeysDistinct a.state ∧ ∀ pq : .pq ≤ a.fork, KeysDistinct pq a.state) ∨
      LegacyKeyCollision run.legacyKeys := by
  induction run with
  | nil =>
    obtain ⟨fork, state⟩ := g
    obtain ⟨_, _, _, phase0, initialized⟩ := genesis
    change fork = .phase0 at phase0
    have early : fork < .izar := by rw [phase0]; decide
    exact .inl
      ⟨(validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized .refl early).2,
        fun pq => absurd (Nat.le_trans (by decide : Fork.izar ≤ .pq) pq) (Nat.not_le_of_lt early)⟩
  | @snoc middle last pre step ih =>
    obtain ⟨distinct, queued⟩ | collision := ih possessed.1
    rotate_left
    · exact .inr (collision.mono (List.subset_append_left _ _))
    have registrations := pre.validatorPqKeysDistinct genesis
    cases step with
    | @block fork _ _ engine signed due applied =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
      by_cases pq : .pq ≤ fork
      · have after := (queued pq).processBlock blockRun.processedOk
        exact .inl ⟨after.registry, fun _ => after⟩
      · exact .inl ⟨(frame_processBlock blockRun.processedOk).pubkeysDistinct
          (Nat.lt_of_not_le pq) distinct, fun late => absurd late pq⟩
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      by_cases pq : .pq ≤ middle.fork
      · -- From Izar no upgrade is due, and the slot keeps the keys distinct.
        have after := (queued pq).advanceSlot advancedOk
        rw [processUpgrades] at upgraded
        split at upgraded
        · obtain ⟨_, stepOk, -⟩ := bind_ok_iff.mp upgraded
          exact absurd (fork_lt_pq_of_upgradeNext stepOk) (Nat.not_lt_of_le pq)
        · cases upgraded
          exact .inl ⟨after.registry, fun _ => after⟩
      have advancedDistinct := (keys_advanceSlot advancedOk).2 (Nat.lt_of_not_le pq) distinct
      -- Whether the Heze state after the slot, if any, has its registrations held.
      let held : Prop := ∀ heze : .hegota ≤ middle.fork ∧ middle.fork < .izar,
        EthLib.Consensus.AppliedKeysPossessed advanced heze
      -- Before Izar an upgrade keeps the keys and the registrations.
      --
      -- The upgrade to Izar keeps the keys distinct, or two keys derive one XMSS key.
      have advancedMatched : BalancesMatch advanced :=
        advanceSlot_balancesMatch (pre.invariant genesis.invariant).balancesMatch advancedOk
      obtain ⟨-, -, -, result⟩ := processUpgrades_induction (forked := ⟨middle.fork, advanced⟩)
        (property := fun s => middle.fork ≤ s.fork ∧ BalancesMatch s.state ∧
          (s.fork < .izar → validatorKeys s.state = validatorKeys advanced ∧
            (∀ heze : .hegota ≤ s.fork ∧ s.fork < .izar, PqKeysDistinct s.state heze) ∧
            (held → ∀ heze : .hegota ≤ s.fork ∧ s.fork < .izar,
              EthLib.Consensus.AppliedKeysPossessed s.state heze) ∧
            QueueKnown (queuedDeposits advanced) s.state) ∧
          ((PubkeysDistinct s.state ∧ ∀ pq : .pq ≤ s.fork, KeysDistinct pq s.state) ∨
            (LegacyKeyCollision ((validatorKeys advanced).map legacyKeyInput ++
                (queuedDeposits advanced).map leftoverKeyInput) ∧
              middle.fork < .izar ∧ .izar ≤ s.fork) ∨
            (¬ held ∧ middle.fork < .izar ∧ .izar ≤ s.fork)))
        (fun {s t} ⟨forward, matched, kept, carried⟩ stepOk => by
          have frame := upgradeFrame_upgradeNext stepOk
          refine ⟨Nat.le_trans forward (Nat.le_of_lt t.property), frame.balancesMatch matched, ?_⟩
          have start := upgradeNext_fork_lt_izar stepOk
          obtain ⟨keys, regs, owned, leftover⟩ := kept start
          refine ⟨fun early => ?_, ?_⟩
          · refine ⟨(validatorKeys_eq_of_prefix_size (frame.pubkeysPrefix early)
              (upgradeNext_validators_size_eq stepOk
                (Nat.lt_trans early (by decide)))).trans keys, fun heze => ?_,
              fun _ heze => upgradeNext_appliedKeysPossessed stepOk heze.1 early,
              upgradeNext_queueKnown stepOk early leftover⟩
            exact upgradeNext_pqKeysDistinct stepOk (fun l b => regs ⟨l, b⟩) heze.1 early
          · rcases carried with ⟨sDistinct, -⟩ | ⟨-, -, sLate⟩ | ⟨-, -, sLate⟩
            · by_cases early : t.val.fork < .izar
              · exact .inl ⟨frame.pubkeysDistinct early sDistinct, fun late =>
                  absurd (Nat.le_trans (by decide : Fork.izar ≤ .pq) late)
                    (Nat.not_le_of_lt early)⟩
              · by_cases ownedHere : held
                · rcases upgradeNext_keysDistinct_of_pq stepOk (Nat.le_of_not_lt early)
                      matched sDistinct regs (owned ownedHere) leftover with tDistinct | collision
                  · exact .inl tDistinct
                  · exact .inr (.inl ⟨keys ▸ collision, Nat.lt_of_le_of_lt forward start,
                      Nat.le_of_not_lt early⟩)
                · exact .inr (.inr ⟨ownedHere, Nat.lt_of_le_of_lt forward start,
                    Nat.le_of_not_lt early⟩)
            · exact absurd sLate (Nat.not_le_of_lt start)
            · exact absurd sLate (Nat.not_le_of_lt start))
        ⟨Nat.le_refl _, advancedMatched, fun early => ⟨rfl, fun heze =>
          advanceSlot_pqKeysDistinct advancedOk (registrations heze.1 early),
          fun owned heze => owned heze, fun electra d member => .inl (by
            simpa only [queuedDeposits, electra, ↓reduceDIte] using
              Array.mem_toList_iff.mpr member)⟩,
          .inl ⟨advancedDistinct, fun late => absurd late pq⟩⟩ upgraded
      rcases result with lastDistinct | ⟨collision, early, late⟩ | ⟨notHeld, early, late⟩
      · exact .inl lastDistinct
      · refine .inr (collision.mono ?_)
        simp only [Run.legacyKeys, Step.legacyKeys, early, late, and_self, ↓reduceIte,
          advancedOk]
        refine fun key member => List.mem_append_right _ ?_
        rw [List.map_append]
        exact (List.mem_append.mp member).elim
          (fun old => List.mem_append_left _ (List.mem_append_left _ old))
          (List.mem_append_right _)
      · -- A step that crosses into Izar has its registrations held, by the premise.
        exact absurd (possessed.2 early late advanced advancedOk) notHeld

/-- Along a run from genesis, no two validators share a key, or two derived keys collide. -/
theorem Run.pubkeysDistinct_or_legacyKeyCollision {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (genesis : Genesis config checks g)
    (possessed : run.AppliedKeysPossessed) :
    PubkeysDistinct a.state ∨ LegacyKeyCollision run.legacyKeys :=
  (run.keysDistinct_or_legacyKeyCollision genesis possessed).imp_left (·.1)

/-- No two different inputs that the upgrade of the run hashes give one XMSS key. -/
def NoLegacyKeyCollision {first last : ForkedBeaconState preset}
    (run : Run config checks first last) : Prop :=
  ¬ LegacyKeyCollision run.legacyKeys

/-- The keys of a run are those of its first part, then those of its second part. -/
theorem Run.legacyKeys_append {first middle last : ForkedBeaconState preset}
    (one : Run config checks first middle) (two : Run config checks middle last) :
    (one.append two).legacyKeys = one.legacyKeys ++ two.legacyKeys := by
  induction two with
  | nil => simp [Run.append, Run.legacyKeys]
  | snoc pre step ih => simp [Run.append, Run.legacyKeys, ih]

/-- A run without a collision has none in its first part. -/
theorem NoLegacyKeyCollision.of_append {first middle last : ForkedBeaconState preset}
    {one : Run config checks first middle} {two : Run config checks middle last}
    (clear : NoLegacyKeyCollision (one.append two)) : NoLegacyKeyCollision one :=
  fun collision => clear (by
    rw [Run.legacyKeys_append]
    exact collision.mono (List.subset_append_left _ _))

/-- A run that ends before Izar has no collision: it derives no key. -/
theorem NoLegacyKeyCollision.of_lt_pq {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (early : last.fork < .izar) :
    NoLegacyKeyCollision run := by
  intro collision
  rw [run.legacyKeys_eq_nil early] at collision
  obtain ⟨_, member, -⟩ := collision
  cases member

/-- Along a run from genesis without a collision of derived keys, no two validators share a key. -/
theorem Run.pubkeysDistinct_of_noLegacyKeyCollision {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (genesis : Genesis config checks g)
    (possessed : run.AppliedKeysPossessed)
    (clear : NoLegacyKeyCollision run) : PubkeysDistinct a.state :=
  (run.pubkeysDistinct_or_legacyKeyCollision genesis possessed).resolve_right clear

/-- Along a run from genesis without a collision of derived keys, the keys stay distinct.

From Izar no queued key is one of a validator, and no two queued keys are the same. -/
theorem Run.keysDistinct_of_noLegacyKeyCollision {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (genesis : Genesis config checks g)
    (possessed : run.AppliedKeysPossessed) (clear : NoLegacyKeyCollision run)
    (pq : .pq ≤ a.fork) : KeysDistinct pq a.state :=
  ((run.keysDistinct_or_legacyKeyCollision genesis possessed).resolve_right clear).2 pq

/-- From Izar, a step of a chain keeps the keys distinct, those of the queue included. -/
theorem KeysDistinct.chainStep {first last : ForkedBeaconState preset} {pq : .pq ≤ first.fork}
    (holds : KeysDistinct pq first.state) (step : ChainStep config checks first last) :
    KeysDistinct (Nat.le_trans pq step.fork_le) last.state := by
  cases step with
  | slot computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- From Izar no upgrade is due.
    rw [processUpgrades] at upgraded
    split at upgraded
    · obtain ⟨_, stepOk, -⟩ := bind_ok_iff.mp upgraded
      exact absurd (fork_lt_pq_of_upgradeNext stepOk) (Nat.not_lt_of_le pq)
    · cases upgraded
      exact holds.advanceSlot advancedOk
  | block engine signed validateResult computed =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
    exact holds.processBlock blockRun.processedOk

/-- From Izar, a chain keeps the keys distinct, those of the queue included. -/
theorem KeysDistinct.chainSteps {first last : ForkedBeaconState preset} {pq : .pq ≤ first.fork}
    (holds : KeysDistinct pq first.state)
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    KeysDistinct (Nat.le_trans pq (fork_le_of_chainSteps steps)) last.state := by
  induction steps with
  | refl => exact holds
  | tail _ step ih => exact ih.chainStep step

/-- **A pending deposit for a validator still tops it up after the upgrade.**

Take a pending deposit of the filtered Heze state whose key is first held by validator `position`.

After the upgrade the queue holds it with only its key changed.

Its key is the request form of that validator's XMSS key.

If the keys after the upgrade are distinct, `position` is the first validator with that key. -/
theorem upgradeToIzarMerged_pendingDeposit_topUp {config : Config}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .izar}
    (ok : upgradeToIzarMerged config pre = .ok post) (distinct : PubkeysDistinct post)
    {position : Nat} {deposit : PendingDeposit}
    (queued : deposit ∈ (pre.pendingDeposits (by decide)).data)
    (first : pre.validators.data.findIdx? (·.pubkey == deposit.pubkey) = some position) :
    ∃ after ∈ (post.pendingDeposits (by decide)).data,
      { after with pubkey := deposit.pubkey } = deposit ∧
      post.validators.data.findIdx? (·.pubkey == after.pubkey) = some position := by
  have size := (computeValidators_spec (upgradeToIzarMerged_validators ok)).1
  obtain ⟨inPre, found, before⟩ := Array.findIdx?_eq_some_iff_getElem.mp first
  have inside : position < post.validators.data.size := size ▸ inPre
  have firstFin : pre.validators.data.findFinIdx? (·.pubkey == deposit.pubkey) =
      some ⟨position, inPre⟩ :=
    Array.findFinIdx?_eq_some_iff.mpr ⟨found, fun j earlier => by simpa using before j earlier⟩
  refine ⟨{ deposit with pubkey := requestPubkey post.validators.data[position].xmssPubkey },
    ?_, rfl, ?_⟩
  · rw [upgradeToIzarMerged_pendingDeposits ok, computePendingDeposits,
      computePendingDepositsWith_eq_scan, Array.mem_filterMap]
    refine ⟨deposit, queued, ?_⟩
    simp only [firstFin, Fin.getElem_fin, upgradePqDataMap_getElem?]
    rw [upgradeToIzarMerged_pendingKey ok inPre, upgradeToIzarMerged_pubkey ok inside]
  · rw [← upgradeToIzarMerged_pubkey ok inside]
    refine Array.findIdx?_eq_some_iff_getElem.mpr ⟨inside, by simp, fun j before same => ?_⟩
    -- Distinct keys put the key at one position only.
    have equal := distinct.index_eq (Array.getElem?_eq_getElem (Nat.lt_trans before inside))
      (Array.getElem?_eq_getElem inside) (by simpa using same)
    omega

/-- **After the upgrade to Izar a pending top-up still tops up its validator.**

Take a pending deposit of the Heze state whose key is first held by validator `position`.

The filter keeps the pending deposits and the keys of the validators.

The upgrade then keeps the deposit with only its key changed, whatever its credentials.

If the keys after the upgrade are distinct, it reaches `position` with any credentials.

So `applyPendingDeposit` adds its amount to `position`. -/
theorem upgradeToIzar_pendingDeposit_topUp {config : Config} {checks : SignatureChecks}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .izar}
    (ok : upgradeToIzar config pre = .ok post) (distinct : PubkeysDistinct post)
    {position : Nat} {deposit : PendingDeposit}
    (queued : deposit ∈ (pre.pendingDeposits (by decide)).data)
    (first : pre.validators.data.findIdx? (·.pubkey == deposit.pubkey) = some position) :
    ∃ after ∈ (post.pendingDeposits (by decide)).data,
      { after with pubkey := deposit.pubkey } = deposit ∧
      (∀ withdrawalCredentials : Bytes32,
        depositTargetPosition post after.pubkey withdrawalCredentials = some position) ∧
      applyPendingDeposit config checks post after = liftAccessor (do
        increaseBalance post (← liftArith (Uint64.ofNatChecked position)) deposit.amount) := by
  obtain ⟨merged, mid, merge, upgraded, rfl⟩ := upgradeToIzar_merged ok
  -- The filter keeps the pending deposits.
  have pending :
      (merged.pendingDeposits (by decide)).data = (pre.pendingDeposits (by decide)).data := by
    obtain ⟨_, _, _, _, _, _, shape⟩ := removeUnfinalizedPqRegistrations_shape merge
    rw [shape]
  -- The filter keeps the key of each validator, so the first holder of the key stays.
  have firstMerged :
      merged.validators.data.findIdx? (·.pubkey == deposit.pubkey) = some position := by
    have keys : merged.validators.data.map (·.pubkey) = pre.validators.data.map (·.pubkey) :=
      Array.toList_inj.mp (by simpa using removeUnfinalizedPqRegistrations_pubkeys merge)
    have found := congrArg (Array.findIdx? (· == deposit.pubkey)) keys
    simp only [Array.findIdx?_map, Function.comp_def] at found
    exact found.trans first
  obtain ⟨after, found, same, holder⟩ :=
    upgradeToIzarMerged_pendingDeposit_topUp upgraded distinct (pending ▸ queued) firstMerged
  have amount : after.amount = deposit.amount := by rw [← same]
  -- The deposit names its validator by the request form of its XMSS key, whatever its credentials.
  have target : ∀ withdrawalCredentials : Bytes32,
      depositTargetPosition mid after.pubkey withdrawalCredentials = some position := by
    intro withdrawalCredentials
    obtain ⟨inside, named, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp holder
    -- Each key after the upgrade is the request form of its XMSS key.
    have request : after.pubkey = requestPubkey mid.validators.data[position].xmssPubkey := by
      rw [← upgradeToIzarMerged_pubkey upgraded inside]
      exact (beq_iff_eq.mp named).symm
    unfold depositTargetPosition validatorDepositRecordPubkey
    rw [ite_eq_left (show Fork.izar ≤ Fork.izar from Nat.le_refl _),
      congrArg (fun key : Cryptography.Bls.BLSPubkey => requestPubkey
        (computeValidatorDepositPubkey key.bytes withdrawalCredentials)) request,
      computeValidatorDepositPubkey_requestPubkey, ← request]
    exact holder
  refine ⟨after, found, same, target, ?_⟩
  simp only [applyPendingDeposit, target, amount]

end EthLib.Consensus
