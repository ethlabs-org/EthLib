module

public import EthLib.Consensus.Proofs.Transition.ValidatorKeys
public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
public import EthLib.Consensus.Proofs.Transition.RegistrationKeys
public import EthLib.Consensus.Proofs.Transition.Trace

/-!
# Proofs: distinct validator keys across the upgrade to Izar

The upgrade to Izar rewrites the key field of each validator.

So the keys before it are no prefix of the keys after it.

The keys stay distinct along a run from genesis at every fork, unless SHAKE256 collides.

That collision is two different BLS keys of the registry that derive one XMSS key.

Heze keeps the registered keys distinct.

The upgrade drops a registration of a validator's derived key (`get_validator_pq_registrations`).

Upstream EthLib `44f7f83b` proves the same for its Keccak-256 derivation.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The witness -/

/-- The keys of the builders of a state, from Gloas, in registry order. -/
def builderKeys (state : BeaconState preset fork) : List BLSPubkey :=
  if gloas : .glamsterdam ≤ fork then (state.builders gloas).data.toList.map (·.pubkey) else []

/-- Two different BLS keys of the list derive one XMSS key.

The derived key is SHAKE256 of the BLS key and one domain byte (`compute_legacy_xmss_pubkey`).

So this is a collision of SHAKE256. -/
def LegacyKeyCollision (keys : List BLSPubkey) : Prop :=
  ∃ one ∈ keys, ∃ other ∈ keys, one ≠ other ∧
    computeLegacyXmssPubkey one.bytes = computeLegacyXmssPubkey other.bytes

/-- A collision among some keys is a collision among more keys. -/
theorem LegacyKeyCollision.mono {keys more : List BLSPubkey} (sub : keys ⊆ more)
    (collision : LegacyKeyCollision keys) : LegacyKeyCollision more := by
  obtain ⟨one, oneIn, other, otherIn, differ, same⟩ := collision
  exact ⟨one, sub oneIn, other, sub otherIn, differ, same⟩

/-- The request form names one XMSS key. -/
theorem requestPubkey_injective {a b : XMSSPubkey} (same : requestPubkey a = requestPubkey b) :
    a = b := by
  have bytes := congrArg (fun key : BLSPubkey => key.bytes.toList) same
  simp only [requestPubkey, Vector.toList_append] at bytes
  exact Vector.toList_inj.mp (List.append_cancel_left bytes)

/-- The request form of an XMSS key is not legacy: its first 8 bytes are the XMSS prefix. -/
theorem isLegacyPubkey_requestPubkey (key : XMSSPubkey) :
    isLegacyPubkey (requestPubkey key).bytes = false := by
  have prefixLength : XMSS_DEPOSIT_PREFIX.toList.length = 8 := by simp
  have front : (requestPubkey key).bytes.extract 0 8 = XMSS_DEPOSIT_PREFIX := by
    apply Vector.toList_inj.mp
    simp only [requestPubkey, Vector.toList_extract, Vector.toList_append, List.drop_zero]
    exact List.take_left' prefixLength
  simp only [isLegacyPubkey, front, bne_self_eq_false]

/-- The last 40 bytes of the request form are the XMSS key. -/
theorem requestXmssPubkey_requestPubkey (key : XMSSPubkey) :
    requestXmssPubkey (requestPubkey key).bytes = key := by
  have prefixLength : XMSS_DEPOSIT_PREFIX.toList.length = 8 := by simp
  apply Vector.toList_inj.mp
  simp only [requestXmssPubkey, requestPubkey, Vector.toList_extract, Vector.toList_append]
  rw [List.drop_left' prefixLength, List.take_of_length_le (by simp)]

/-- `compute_deposit_pubkey` reads the XMSS key back from its request form.

The request form starts with the XMSS prefix, so it is not legacy. -/
theorem computeDepositPubkey_requestPubkey (key : XMSSPubkey) :
    computeDepositPubkey (requestPubkey key).bytes = key := by
  simp only [computeDepositPubkey, isLegacyPubkey_requestPubkey, Bool.false_eq_true, ↓reduceIte,
    requestXmssPubkey_requestPubkey]

/-- `compute_validator_deposit_pubkey` reads the XMSS key back from its request form.

It ignores the withdrawal credentials, since the request form is not legacy. -/
theorem computeValidatorDepositPubkey_requestPubkey (key : XMSSPubkey)
    (withdrawalCredentials : Bytes32) :
    computeValidatorDepositPubkey (requestPubkey key).bytes withdrawalCredentials = key := by
  simp only [computeValidatorDepositPubkey, isLegacyPubkey_requestPubkey, Bool.false_eq_true,
    ↓reduceIte, requestXmssPubkey_requestPubkey]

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
    PubkeysDistinct post ∨ LegacyKeyCollision (validatorKeys pre) := by
  by_cases collision : LegacyKeyCollision (validatorKeys pre)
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
    exact collision ⟨_, List.mem_map.mpr ⟨_, Array.getElem_mem_toList hp', rfl⟩, _,
      List.mem_map.mpr ⟨_, Array.getElem_mem_toList hq', rfl⟩, before, inner⟩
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
    PubkeysDistinct post ∨ LegacyKeyCollision (validatorKeys pre) := by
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

/-! ## The keys along a run -/

/-- An upgrade that reaches Izar keeps the keys distinct, unless two keys derive one XMSS key.

The registrations before it must hold distinct keys and owners. -/
theorem upgradeNext_pubkeysDistinct_of_pq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (late : .izar ≤ post.val.fork)
    (distinct : PubkeysDistinct pre.state)
    (registrations : ∀ heze : .hegota ≤ pre.fork ∧ pre.fork < .izar,
      PqKeysDistinct pre.state heze) :
    PubkeysDistinct post.val.state ∨ LegacyKeyCollision (validatorKeys pre.state) := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  case hegota =>
    exact upgradeToIzar_pubkeysDistinct upgraded distinct (registrations ⟨show
      Fork.hegota ≤ Fork.hegota by decide, show Fork.hegota < Fork.izar by decide⟩)
  case izar =>
    -- The upgrade to PQ carries the registry.
    left
    unfold PubkeysDistinct validatorKeys at distinct ⊢
    rw [(upgradeToPq_carry upgraded).1]
    exact distinct
  all_goals exact absurd late (by dsimp; decide)

/-- The BLS keys from which the upgrade to Izar of a step derives XMSS keys.

For the slot step that reaches PQ they are the keys of the validators and builders after the slot.

No other step derives a key. -/
def Step.legacyKeys {before after : ForkedBeaconState preset} :
    Step config checks before after → List BLSPubkey
  | .slot _ =>
    if before.fork < .izar ∧ .izar ≤ after.fork then
      match advanceSlot config checks before.state with
      | .ok advanced => validatorKeys advanced ++ builderKeys advanced
      | .error _ => []
    else []
  | .block .. => []

/-- The BLS keys from which the upgrade to Izar of a run derives XMSS keys. -/
def Run.legacyKeys {first last : ForkedBeaconState preset} :
    Run config checks first last → List BLSPubkey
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

/-- Along a run from genesis, no two validators share a key, at every fork.

Otherwise the upgrade to Izar derives one XMSS key from two different BLS keys of the registry.

That is a collision of SHAKE256. -/
theorem Run.pubkeysDistinct_or_legacyKeyCollision {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (genesis : Genesis config checks g) :
    PubkeysDistinct a.state ∨ LegacyKeyCollision run.legacyKeys := by
  induction run with
  | nil =>
    obtain ⟨fork, state⟩ := g
    obtain ⟨_, _, _, phase0, initialized⟩ := genesis
    have early : fork < .izar := by
      change fork = .phase0 at phase0
      rw [phase0]; decide
    exact .inl (validatorKeys_prefix_and_distinct_of_genesis_chainSteps initialized .refl early).2
  | @snoc middle last pre step ih =>
    obtain distinct | collision := ih
    rotate_left
    · exact .inr (collision.mono (List.subset_append_left _ _))
    have registrations := pre.validatorPqKeysDistinct genesis
    cases step with
    | block engine signed due applied =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps applied
      exact .inl ((frame_processBlock blockRun.processedOk).pubkeysDistinct distinct)
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      obtain ⟨-, advancedDistinct⟩ := keys_advanceSlot advancedOk
      -- Before Izar an upgrade keeps the keys and the registrations.
      --
      -- The upgrade to Izar keeps the keys distinct, or two keys derive one XMSS key.
      obtain ⟨-, -, result⟩ := processUpgrades_induction (forked := ⟨middle.fork, advanced⟩)
        (property := fun s => middle.fork ≤ s.fork ∧
          (s.fork < .izar → validatorKeys s.state = validatorKeys advanced ∧
            ∀ heze : .hegota ≤ s.fork ∧ s.fork < .izar, PqKeysDistinct s.state heze) ∧
          (PubkeysDistinct s.state ∨
            (LegacyKeyCollision (validatorKeys advanced) ∧ middle.fork < .izar ∧ .izar ≤ s.fork)))
        (fun {s t} ⟨forward, kept, held⟩ stepOk => by
          refine ⟨Nat.le_trans forward (Nat.le_of_lt t.property), ?_⟩
          by_cases start : s.fork < .izar
          · obtain ⟨keys, regs⟩ := kept start
            have frame := upgradeFrame_upgradeNext stepOk
            refine ⟨fun early => ?_, ?_⟩
            · refine ⟨(validatorKeys_eq_of_prefix_size (frame.pubkeysPrefix early)
                (upgradeNext_validators_size_eq stepOk)).trans keys, fun heze => ?_⟩
              exact upgradeNext_pqKeysDistinct stepOk (fun l b => regs ⟨l, b⟩) heze.1 early
            · rcases held with sDistinct | ⟨-, -, sLate⟩
              · by_cases early : t.val.fork < .izar
                · exact .inl (frame.pubkeysDistinct early sDistinct)
                · rcases upgradeNext_pubkeysDistinct_of_pq stepOk (Nat.le_of_not_lt early)
                      sDistinct regs with tDistinct | collision
                  · exact .inl tDistinct
                  · exact .inr ⟨keys ▸ collision, Nat.lt_of_le_of_lt forward start,
                      Nat.le_of_not_lt early⟩
              · exact absurd sLate (Nat.not_le_of_lt start)
          · -- From Izar the upgrade to PQ carries the registry.
            have late := Nat.le_of_not_lt start
            have same := upgradeNext_validators_of_izar_le stepOk late
            refine ⟨fun early => absurd (Nat.lt_trans t.property early) start, ?_⟩
            rcases held with sDistinct | ⟨collision, early, sLate⟩
            · left
              unfold PubkeysDistinct validatorKeys at sDistinct ⊢
              rw [same]
              exact sDistinct
            · exact .inr ⟨collision, early, Nat.le_trans sLate (Nat.le_of_lt t.property)⟩)
        ⟨Nat.le_refl _, fun early => ⟨rfl, fun heze =>
          advanceSlot_pqKeysDistinct advancedOk (registrations heze.1 early)⟩,
          .inl (advancedDistinct distinct)⟩ upgraded
      rcases result with lastDistinct | ⟨collision, early, late⟩
      · exact .inl lastDistinct
      · refine .inr (collision.mono ?_)
        simp only [Run.legacyKeys, Step.legacyKeys, early, late, and_self, ↓reduceIte,
          advancedOk]
        exact fun key member => List.mem_append_right _ (List.mem_append_left _ member)

/-- No two different BLS keys from which the upgrade of the run derives keys give one XMSS key. -/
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
    (clear : NoLegacyKeyCollision run) : PubkeysDistinct a.state :=
  (run.pubkeysDistinct_or_legacyKeyCollision genesis).resolve_right clear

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
