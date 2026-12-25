module

public import EthLib.Consensus.Transition.UpgradeIzar
public import EthLib.Consensus.Proofs.Transition.IzarThresholds
public import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance
public import EthLib.Consensus.Proofs.Transition.LegacyValidatorExits
public import EthLib.Consensus.Proofs.Transition.IzarConsolidations
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
import EthLib.Consensus.Proofs.Transition.UpgradeAttestingSetsTotal
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.IzarCapAtDeposit
import EthLib.Consensus.Proofs.Transition.LegacyDeposits
import EthLib.Consensus.Proofs.Transition.Totality.PendingDeposits
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
import EthLib.Base.Proofs.Toolchain.ListControl
import EthLib.Base.Proofs.FilterM
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: the direct Heze to Izar upgrade succeeds

`upgradeToIzar1880_ok` proves `Izar1880Statement` with both draw and registration premises visible.

Core ranking fails only on an effective balance above `MAX_EFFECTIVE_BALANCE_IZAR`.

`update_ok` proves that the upgrade leaves none, and `beforeDraws_ok` passes that to the ranking.

## 1. Facts to derive from a run

* The finalized slot fits by `PqFinalizedNotAhead.finalizedSlot_lt`.
* `upgradeIndicesInside_of_steps` supplies five facts from the steps starting at Phase 0.
* Its `registrations` field bounds both the owner and the target of each registration.
* Its `payments` field bounds the builder index of each nonzero payment.
* Its `consolidations` field gives `pairs`, which also follows from `Shaped.inside`.
* Its `partials` field bounds each withdrawal index, unlike `RunBounded.partialWithdrawals`.
* Its `locked` field bounds the sum of each validator's queued partial withdrawals.
* The quorum uses `RunBounded.size_le`, `RunBounded.effective_le`, `tripled` and `slots`.
* `Shaped.balancesMatch` covers reads and writes of balances.
* `RunBounded.supply` and `RunConditions.supplyRoom` bound the initial balances.
* Transfers add at most the target's remaining capacity and preserve registry length.
* Deposit positions therefore stay in range and the two exit arrays have equal lengths.
* `RunBounded.supply` counts the pending deposits, so no balance of a leftover deposit overflows.
* `RunBounded.load` counts them too, so the validators that they create fit.
* `RunConditions.exitRoom` covers the withdrawable epoch of those validators.
* `pqDelayRoom` covers the addition in legacy exits.
* `Shaped.capped` and `caps.compounding` bound old effective balances for hysteresis.
* Core ranking uses the stored cap for changed balances and the Heze bound otherwise.
* `epochRoom` and `slotRoom` cover seeds, lookahead and committee slots within the run horizon.
* `load` bounds conversions and shuffles, and `loadRoom` bounds committee products.

## 2. Real assumptions

* Registration is voluntary, so `EnoughRegistered` counts distinct candidates at each epoch.
* `IzarPqUpgradeDrawsEnd` covers only weighted selection, even with nonempty inputs.

## 3. Preset and configuration facts

* `RunConditions.slots`, `ptcPq` and `bands` cover division, committee width and hysteresis.
* The Izar maximum must dominate Electra and fit below `2^63`.
* `lookahead` and `ring` cover seed subtraction, circular writes and reads of both epochs.
* `RunConditions.setFits` bounds the lists and `PqUpgradePreset.orbit` gives enough seats.
* No payment quorum assumption is needed to show that the payment loop succeeds.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 IzarUpgrade
open Serialization.Ssz (withinBound_forkLimit_none)

variable {preset : Preset} {config : Config}

/-- The last finalized self-registration gives each witness a key different from its legacy key.

An exit after the epoch in question does not disqualify the witness. -/
def EnoughRegistered (_config : Config) (pre : BeaconState preset .hegota) : Prop :=
  let slot := pre.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH
  ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
    ∃ indices : List Nat, indices.Nodup ∧ preset.SLOTS_PER_EPOCH.toNat ≤ indices.length ∧
      ∀ i ∈ indices, ∃ v r, pre.validators.data[i]? = some v ∧ v.slashed = false ∧
        isActiveValidator v (getCurrentEpoch pre + offset.toUInt64) = true ∧
        lastAppliedRegistration slot (pre.validatorPqRegistrations (by decide)).data.toList
          none i = some r ∧ pqKey r.pqData ≠ LegacyKeccak.computeLegacyXmssPubkey v.pubkey.bytes

/-- The exact prefix before the first weighted draw, used only to restrict the draw premises. -/
def IzarUpgrade.beforeDraws (config : Config) (pre : BeaconState preset .hegota) :
    Except TransitionError (BeaconState preset .pq) := do
  let epoch ← liftAccessor (liftArith (divChecked pre.slot preset.SLOTS_PER_EPOCH))
  let vs ← upgradeValidatorsToIzar LegacyKeccak.computeLegacyXmssPubkey
    LegacyKeccak.computeLegacyVrfRoot
    (izarSweepThreshold preset preset.MAX_EFFECTIVE_BALANCE_IZAR) pre
  let (builders, payments, withdrawals) ← buildersAndPayments pre
  let post ← initial config pre (vs.map record) builders
  let post ← liftAccessor (processConsolidations pre epoch (fun s i => do
    let v ← getValidator s i
    return ⟨v.activationEpoch, v.slashed, v.exitEpoch, legacy (← getValidator pre i) v⟩)
    (fun s i => return (← getValidator s i).maxEffectiveBalance) post)
  let partials ← (pre.pendingPartialWithdrawals (by decide)).data.filterM fun w => do
    return !(← isLegacyValidator LegacyKeccak.computeLegacyXmssPubkey pre vs w.validatorIndex)
  let exited ← liftAccessor (initiateLegacyValidatorExits legacy epoch
    config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre.validators.data post.validators.data)
  let post ← processLegacyDeposits config pre { post with
    validators := .ofData exited
      (withinBound_forkLimit_none fun before => absurd before (by decide))
    pendingPartialWithdrawals := fun _ => ⟨partials,
      withinBound_forkLimit_none fun before => absurd before (by decide)⟩ }
  let post ← processEffectiveBalanceUpdates post
  liftAccessor (upgradeAttestingSets config { post with
    builderPendingPayments := fun _ => payments
    builderPendingWithdrawals := fun _ => withdrawals })

/-- Only the random selections on nonempty inputs must finish, at the states that draw them. -/
def IzarPqUpgradeDrawsEnd (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  ∀ s, beforeDraws config pre = .ok s → ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
    let epoch := getCurrentEpoch pre + offset.toUInt64
    (∀ seed, getSeed s epoch DOMAIN_BEACON_PROPOSER = .ok seed →
      ∀ slot, computeEpochAtSlot preset slot = epoch →
      ∀ xs, pqProposerCandidates s (by decide) epoch = .ok xs → xs.size ≠ 0 →
        ∃ i, computeSlotProposer s xs (proposerSlotSeed seed slot) = .ok i) ∧
    ∀ l, initializeProposerLookahead s = .ok l →
      let t := { s with proposerLookahead := fun _ => l }
      ∀ seed, getSeed t epoch DOMAIN_PTC_ATTESTER = .ok seed →
      ∀ slot, computeEpochAtSlot preset slot = epoch →
      ∀ xs, slotCommitteeMembers t slot = .ok xs → xs.size ≠ 0 →
        ∃ c, computeBalanceWeightedSelection t xs (proposerSlotSeed seed slot)
          (ptcSize preset .pq) false = .ok c

/-- The facts of the Heze state that the upgrade needs. `IzarUpgradeContext.of_run` gives them. -/
structure Izar1880RunFacts (config : Config) (pre : BeaconState preset .hegota) : Prop where
  finalized : pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64
  few : pre.validators.data.size + (pre.pendingDeposits (by decide)).data.size ≤ 2 ^ 40
  room : pre.validators.data.size + (pre.pendingDeposits (by decide)).data.size ≤
    preset.VALIDATOR_REGISTRY_LIMIT.toNat
  supply : balanceSum pre + pendingAmount (pre.pendingDeposits (by decide)).data.toList < 2 ^ 63
  flags : ParticipationMatches pre
  scores : InactivityScoresMatch pre
  leftoverDelay : (getCurrentEpoch pre).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
    2 ^ 64
  effective : (pre.validators.data.toList.map (·.effectiveBalance.toNat)).sum < 2 ^ 64
  capped : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA
  balances : pre.balances.data.size = pre.validators.data.size
  registrations : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
    r.validatorIndex.toNat < pre.validators.data.size ∧
      r.targetIndex.toNat < pre.validators.data.size
  payments : ∀ p ∈ (pre.builderPendingPayments (by decide)).elements.toArray,
    p.withdrawal.amount ≠ 0 → p.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size
  pairs : ∀ p ∈ (pre.pendingConsolidations (by decide)).data,
    p.sourceIndex.toNat < pre.validators.data.size ∧ p.targetIndex.toNat < pre.validators.data.size
  partials : ∀ w ∈ (pre.pendingPartialWithdrawals (by decide)).data,
    w.validatorIndex.toNat < pre.validators.data.size
  locked : ∀ i : ValidatorIndex, ((pre.pendingPartialWithdrawals (by decide)).data.toList.map
    fun w => if w.validatorIndex = i then w.amount.toNat else 0).sum < 2 ^ 64
  delay : (getCurrentEpoch pre).toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
    2 ^ 64
  seed : (getCurrentEpoch pre).toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64
  slots : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
    preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64
  committees : (pre.validators.data.size + (pre.pendingDeposits (by decide)).data.size) *
    (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64

/-- The conditions on the preset and the configuration that the upgrade needs. -/
structure Izar1880PresetFacts (preset : Preset) (config : Config) : Prop where
  slots : 6 ≤ preset.SLOTS_PER_EPOCH.toNat
  ptc : preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat
  ordered : preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA
  electra : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR
  small : preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 63
  increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0
  quotient : preset.HYSTERESIS_QUOTIENT ≠ 0
  down : (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
    preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat < 2 ^ 63
  up : (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
    preset.HYSTERESIS_UPWARD_MULTIPLIER.toNat < 2 ^ 63
  lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat
  one : preset.MIN_SEED_LOOKAHEAD = 1
  three : preset.ATTESTING_SET_EPOCHS = 3
  rounds : preset.SHUFFLE_ROUND_COUNT.toNat ≤ 256
  fits : AttestingSetFits preset config
  orbit : preset.SLOTS_PER_EPOCH.toNat ≤ config.ORBIT_SIZE.toNat

/-- The general statement, without a premise that any part of the upgrade succeeds. -/
def Izar1880Statement (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  Izar1880RunFacts config pre → Izar1880PresetFacts preset config →
  EnoughRegistered config pre → IzarPqUpgradeDrawsEnd config pre →
  ∃ post, upgradeToIzar1880 config pre = .ok post

/-- A queue length of one does not ensure that its validator index is in range. -/
theorem upgradeToIzar1880_bad_partial {pre : BeaconState Preset.mainnet .hegota}
    (size : pre.validators.data.size = 32)
    (queue : (pre.pendingPartialWithdrawals (by decide)).data = #[⟨32, 1, 0⟩])
    {post} (ok : upgradeToIzar1880 config pre = .ok post) : False := by
  unfold upgradeToIzar1880 at ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨_, _, _⟩, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, failed, -⟩ := bind_ok_iff.mp ok
  rw [queue] at failed
  have miss : pre.validators.data[(32 : UInt64).toNat]? = none :=
    Array.getElem?_eq_none (by rw [size]; decide)
  rw [← Array.toArray_toList (xs := #[PendingPartialWithdrawal.mk 32 1 0]),
    List.filterM_toArray, Toolchain.List.filterM_eq, Toolchain.List.filterAuxM_cons] at failed
  simp only [Functor.map, Except.map,
    isLegacyValidator, miss, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at failed
  cases failed

variable {pre : BeaconState preset .hegota}

/-- Each lookahead epoch has enough distinct active, unslashed validators after the two writes.

The legacy test compares the final key, even if several registrations name the same owner. -/
theorem EnoughRegistered.afterUpdates (enough : EnoughRegistered config pre)
    {vs : Array IzarValidator} {threshold : Validator → ValidatorPQRegistration → Gwei}
    -- Converting the validators of `pre` with the thresholds `threshold` gives `vs`.
    (converted : upgradeValidatorsToIzar LegacyKeccak.computeLegacyXmssPubkey
      LegacyKeccak.computeLegacyVrfRoot threshold pre = .ok vs)
    {epoch delay : Epoch} {out : Array Validator} {a b : BeaconState preset .pq}
    -- The legacy exits of the converted records give the registry `out`.
    (exits : initiateLegacyValidatorExits legacy epoch delay pre.validators.data (vs.map record) =
      .ok out)
    -- The state `a` holds the validators of `out`.
    (kept : ∀ i < out.size, a.validators.data[i]? = out[i]?)
    -- The update of the effective balances takes `a` to `b`.
    (updated : processEffectiveBalanceUpdates a = .ok b)
    -- The offset is at most the least seed lookahead.
    (offset : Nat) (within : offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat) :
    -- Some distinct positions number at least the slots of an epoch.
    ∃ indices : List Nat, indices.Nodup ∧ preset.SLOTS_PER_EPOCH.toNat ≤ indices.length ∧
      -- Each is a validator of `b`, unslashed and active at the epoch of `pre` plus the offset.
      ∀ i ∈ indices, ∃ v, b.validators.data[i]? = some v ∧ v.slashed = false ∧
        isActiveValidator v (getCurrentEpoch pre + offset.toUInt64) = true := by
  obtain ⟨indices, distinct, count, each⟩ := enough offset within
  obtain ⟨s, slot, -⟩ := upgradeValidatorsToIzar_getElem? converted
  have eq : s = pre.finalizedCheckpoint.epoch * preset.SLOTS_PER_EPOCH := by
    unfold computeStartSlotAtEpoch mulChecked at slot
    split at slot <;> cases slot
    rfl
  subst s
  unfold initiateLegacyValidatorExits at exits
  obtain ⟨_, -, written⟩ := bind_ok_iff.mp exits
  obtain ⟨size, dates⟩ := legacyValidatorExitsWith_ok_iff.mp written
  refine ⟨indices, distinct, count, fun i member => ?_⟩
  obtain ⟨v, r, found, clean, active, last, different⟩ := each i member
  obtain ⟨w, lookup, key, -⟩ := upgradeValidatorsToIzar_registered converted slot found last
  obtain ⟨-, -, -, flag, -, activation, exit, -⟩ :=
    upgradeValidatorsToIzar_fields converted found lookup
  have mapped : (vs.map record)[i]? = some (record w) := by simp [lookup]
  obtain ⟨hi, atIndex⟩ := Array.getElem?_eq_some_iff.mp mapped
  obtain ⟨old, before, keep, -⟩ := dates i hi
  rw [found, Option.some.injEq] at before
  subst old
  have notLegacy : legacy v (vs.map record)[i] = false := by
    rw [atIndex]
    simp [legacy, record, key, different]
  have after : a.validators.data[i]? = some (record w) := by
    rw [kept i (by omega), Array.getElem?_eq_getElem (by omega), keep notLegacy, atIndex]
  obtain ⟨_, balance, _, _, -, read, -⟩ :=
    (IzarEffectiveBalance.processEffectiveBalanceUpdates_ok updated).2 i _ after
  exact ⟨_, read, flag.trans clean, by simpa [isActiveValidator, record, activation, exit] using
    active⟩

/-- Each balance of the old state is below `2^63`. -/
theorem Izar1880RunFacts.low (facts : Izar1880RunFacts config pre) :
    ∀ b ∈ pre.balances.data, b.toNat < 2 ^ 63 := by
  intro b member
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem member
  have := balance_le_balanceSum pre hi
  have := facts.supply
  omega

namespace IzarUpgrade

private theorem convert_ok (facts : Izar1880RunFacts config pre)
    (threshold : Validator → ValidatorPQRegistration → Gwei) :
    ∃ vs, upgradeValidatorsToIzar LegacyKeccak.computeLegacyXmssPubkey
      LegacyKeccak.computeLegacyVrfRoot threshold pre = .ok vs := by
  unfold upgradeValidatorsToIzar
  simp only [computeStartSlotAtEpoch, mulChecked, facts.finalized, ↓reduceIte, liftAccessor,
    liftArith, Except.mapError, bind, Except.bind, ← Array.foldlM_toList]
  refine foldlM_exists_ok_of_invariant (fun vs : Array IzarValidator =>
    vs.size = pre.validators.data.size) ?_ _ (by simp)
  intro vs r mem size
  have h := (facts.registrations r (Array.mem_toList_iff.mp mem)).1
  unfold applyIzarRegistration
  split
  · exact ⟨_, rfl, size⟩
  · simp only [Array.getElem?_eq_getElem h, dite_eq_left (show r.validatorIndex.toNat < vs.size by
      omega)]
    exact ⟨_, rfl, by simp [size]⟩

private theorem exits_ok {vs : Array Validator} (same : vs.size = pre.validators.data.size)
    (facts : Izar1880RunFacts config pre) :
    ∃ out, initiateLegacyValidatorExits legacy (getCurrentEpoch pre)
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY pre.validators.data vs = .ok out := by
  rw [initiateLegacyValidatorExits_eq facts.delay]
  let date := getCurrentEpoch pre + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
  let out := Array.ofFn fun i : Fin vs.size =>
    let old := pre.validators.data[i.val]'(by omega)
    if legacy old vs[i] then legacyValidatorExit (getCurrentEpoch pre) date old vs[i] else vs[i]
  refine ⟨out, legacyValidatorExitsWith_ok_iff.mpr ⟨by simp [out], fun i hi => ?_⟩⟩
  refine ⟨_, Array.getElem?_eq_getElem (by omega), ?_, ?_⟩ <;> intro h <;> simp [out, date, h]

private theorem partials_ok (facts : Izar1880RunFacts config pre) {vs : Array IzarValidator}
    (same : vs.size = pre.validators.data.size) :
    ∃ out, (pre.pendingPartialWithdrawals (by decide)).data.filterM (fun w => do
      return !(← isLegacyValidator LegacyKeccak.computeLegacyXmssPubkey pre vs w.validatorIndex)) =
        .ok out := by
  rw [← Array.toArray_toList (xs := (pre.pendingPartialWithdrawals (by decide)).data),
    List.filterM_toArray]
  simp only [map_ok_iff]
  suffices ∃ out, (pre.pendingPartialWithdrawals (by decide)).data.toList.filterM (fun w => do
      return !(← isLegacyValidator LegacyKeccak.computeLegacyXmssPubkey pre vs w.validatorIndex)) =
        .ok out by
    obtain ⟨out, h⟩ := this
    exact ⟨_, _, h, rfl⟩
  apply filterM_exists_ok
  intro w mem
  have h := facts.partials w (Array.mem_toList_iff.mp mem)
  rw [isLegacyValidator_eq (Array.getElem?_eq_getElem h) (Array.getElem?_eq_getElem (by omega))]
  exact ⟨_, rfl⟩

/-- The leftover deposits succeed when every amount and every new validator fits. -/
private theorem leftovers_ok (facts : Izar1880RunFacts config pre)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0) {s : BeaconState preset .pq}
    (slot : s.slot = pre.slot) (size : s.validators.data.size = pre.validators.data.size)
    (matched : BalancesMatch s) (flags : ParticipationMatches s) (scores : InactivityScoresMatch s)
    (sum : balanceSum s = balanceSum pre) :
    ∃ t, processLegacyDeposits config pre s = .ok t := by
  have known : ∀ (key : Cryptography.Bls.BLSPubkey) (position : Nat),
      (knownKeys pre)[key]? = some position →
      position < pre.validators.data.size := by
    intro key position
    unfold knownKeys
    rw [← Array.foldl_toList, Array.toList_zipIdx]
    suffices ∀ (xs : List (Validator × Nat)) (m : Std.TreeMap Cryptography.Bls.BLSPubkey Nat),
        (∀ x ∈ xs, x.2 < pre.validators.data.size) →
        (m[key]? = some position → position < pre.validators.data.size) →
        (xs.foldl (fun m x => m.insert x.1.pubkey x.2) m)[key]? = some position →
          position < pre.validators.data.size by
      refine this _ _ ?_ (by simp)
      rintro ⟨v, j⟩ member
      simpa using (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp member)).1
    intro xs
    induction xs with
    | nil => exact fun _ _ held => held
    | cons x xs ih =>
      intro m all prior
      refine ih _ (fun y member => all y (List.mem_cons_of_mem _ member)) ?_
      rw [Std.TreeMap.getElem?_insert]
      split
      · intro eq
        exact Option.some.inj eq ▸ all x List.mem_cons_self
      · exact prior
  have load := facts.room
  have funded := facts.supply
  have delay := facts.leftoverDelay
  rw [← Array.length_toList (xs := (pre.pendingDeposits (by decide)).data), ← size] at load
  rw [← sum] at funded
  rw [← size] at known
  suffices ∀ (queue : List PendingDeposit) (mid : BeaconState preset .pq)
      (created : Std.TreeMap XMSSPubkey ValidatorIndex), mid.slot = pre.slot →
      s.validators.data.size ≤ mid.validators.data.size → BalancesMatch mid →
      ParticipationMatches mid → InactivityScoresMatch mid →
      balanceSum mid + pendingAmount queue < 2 ^ 63 →
      mid.validators.data.size + queue.length ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat →
      (∀ key (index : ValidatorIndex), created[key]? = some index →
        index.toNat < mid.validators.data.size) →
      ∃ out, queue.foldlM (applyLegacyDeposit config (knownKeys pre)) (mid, created) = .ok out by
    obtain ⟨out, ok⟩ := this _ s {} slot (Nat.le_refl _) matched flags scores funded load
      (fun _ _ found => by rw [Std.TreeMap.getElem?_emptyc] at found; cases found)
    refine ⟨out.1, ?_⟩
    simp only [processLegacyDeposits, ← Array.foldlM_toList]
    exact bind_ok_iff.mpr ⟨out, ok, rfl⟩
  intro queue
  induction queue with
  | nil => exact fun mid created _ _ _ _ _ _ _ _ => ⟨_, rfl⟩
  | cons d queue ih =>
    intro mid created slot le matched flags scores funded load indexed
    have limit := preset.VALIDATOR_REGISTRY_LIMIT.toNat_lt
    simp only [pendingAmount, List.map_cons, List.sum_cons, List.length_cons] at funded load
    rw [List.foldlM_cons]
    -- One deposit succeeds, and the facts hold again after it.
    have raise {index : ValidatorIndex} (inside : index.toNat < mid.validators.data.size) :
        ∃ next, increaseBalance mid index d.amount = .ok next := by
      have there : index.toNat < mid.balances.data.size := by
        rw [show mid.balances.data.size = _ from matched]
        exact inside
      have := balance_le_balanceSum mid there
      exact ⟨_, increaseBalance_eq_ok_iff.mpr ⟨there, by omega, rfl⟩⟩
    have after {index : ValidatorIndex} {next : BeaconState preset .pq}
        (raised : increaseBalance mid index d.amount = .ok next) :
        ∃ out, queue.foldlM (applyLegacyDeposit config (knownKeys pre)) (next, created) =
          .ok out := by
      have sum := balanceSum_increaseBalance raised
      obtain ⟨_, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      refine ih _ created slot le ?_ flags scores
        (by simp only [pendingAmount]; omega) (by change mid.validators.data.size + _ ≤ _; omega)
        indexed
      exact balancesMatch_of_sameSizes (sameSizes_increaseBalance raised) matched
    have step (out) (ok : applyLegacyDeposit config (knownKeys pre) (mid, created) d = .ok out)
        (rest : ∃ last, queue.foldlM (applyLegacyDeposit config (knownKeys pre)) out = .ok last) :
        ∃ last, (applyLegacyDeposit config (knownKeys pre) (mid, created) d >>= fun out =>
          queue.foldlM (applyLegacyDeposit config (knownKeys pre)) out) = .ok last := by
      rw [ok]
      exact rest
    cases held : (knownKeys pre)[d.pubkey]? with
    | some position =>
      have inside := known _ _ held
      have fits : position < 2 ^ 64 := by omega
      have nat := toNat_toUInt64 fits
      obtain ⟨next, raised⟩ := raise (index := position.toUInt64) (by omega)
      refine step (next, created) ?_ (after raised)
      unfold applyLegacyDeposit
      simp only [held, liftAccessor, liftArith, ofNatChecked_of_lt fits, raised, Except.mapError,
        bind, Except.bind, pure, Except.pure]
    | none =>
      by_cases bls : d.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]
      · refine step (mid, created) ?_ (ih mid created slot le matched flags scores
          (by simp only [pendingAmount]; omega) (by omega) indexed)
        unfold applyLegacyDeposit
        simp only [held, bls, ↓reduceIte, pure, Except.pure]
      cases again : created[leftoverKey d]? with
      | some index =>
        obtain ⟨next, raised⟩ := raise (indexed _ _ again)
        refine step (next, created) ?_ (after raised)
        unfold leftoverKey at again
        unfold applyLegacyDeposit
        simp only [held, bls, again, liftAccessor, raised, Except.mapError, ↓reduceIte,
          bind, Except.bind, pure, Except.pure]
      | none =>
        have small : mid.validators.data.size < 2 ^ 64 := by omega
        obtain ⟨added, addedOk⟩ := addValidatorToRegistry_exists_ok
          (xmssPubkey := leftoverKey d) (vrfRoot := computeLegacyVrfRoot d.pubkey.bytes)
          increment matched flags scores (by omega) (requestPubkey (leftoverKey d))
          d.withdrawalCredentials d.amount
        have epoch : getCurrentEpoch added = getCurrentEpoch pre := by
          simp only [getCurrentEpoch, addValidatorToRegistry_slot addedOk, slot]
        have late := addChecked_of_lt (a := getCurrentEpoch added)
          (b := config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY) (by rw [epoch]; exact delay)
        have nat := toNat_toUInt64 small
        have grown := addValidatorToRegistry_push addedOk matched
        have pushed := addValidatorToRegistry_validators_eq_push addedOk
        have inside : mid.validators.data.size.toUInt64.toNat < added.validators.data.size := by
          rw [nat, pushed, Array.size_push]
          exact Nat.lt_succ_self _
        obtain ⟨v, read⟩ : ∃ v, getValidator added mid.validators.data.size.toUInt64 = .ok v :=
          ⟨_, getValidator_eq_ok_iff.mpr (Array.getElem?_eq_getElem inside)⟩
        let exited := { v with
          exitEpoch := getCurrentEpoch added
          withdrawableEpoch := getCurrentEpoch added + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY }
        have written : added.setValidator mid.validators.data.size.toUInt64 exited = .ok
            (added.putValidator mid.validators.data.size.toUInt64.toNat inside exited) := by
          simp only [BeaconState.setValidator, inside, ↓reduceDIte]
        have newSize : (added.putValidator mid.validators.data.size.toUInt64.toNat inside
            exited).validators.data.size = mid.validators.data.size + 1 := by
          simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, pushed]
        refine step (added.putValidator _ inside exited,
          created.insert (leftoverKey d) mid.validators.data.size.toUInt64) ?_ (ih _ _ ?_ ?_ ?_ ?_
            ?_ ?_ ?_ ?_)
        · unfold leftoverKey at again addedOk
          unfold applyLegacyDeposit leftoverKey
          simp only [held, bls, again, liftAccessor, liftArith, getIndexForNewValidator,
            ofNatChecked_of_lt small, addedOk, late, read, ↓reduceIte, Except.mapError,
            bind, Except.bind, pure, Except.pure]
          rw [written]
        · exact (addValidatorToRegistry_slot addedOk).trans slot
        · omega
        · exact balancesMatch_of_sameSizes (sameSizes_setValidator written)
            (balancesMatch_addValidatorToRegistry addedOk matched)
        · have := (addValidatorToRegistry_matches addedOk flags scores).1
          intro altair
          have := this altair
          rw [pushed, Array.size_push] at this
          rw [newSize]
          exact this
        · have := (addValidatorToRegistry_matches addedOk flags scores).2
          intro altair
          have := this altair
          rw [pushed, Array.size_push] at this
          rw [newSize]
          exact this
        · change balanceSum added + pendingAmount queue < _
          have : balanceSum added = balanceSum mid + d.amount.toNat := by
            simp [balanceSum, grown.2]
          simp only [pendingAmount]
          omega
        · omega
        · intro key index found
          rw [Std.TreeMap.getElem?_insert] at found
          split at found
          · cases found
            omega
          · have := indexed key index found
            omega

private theorem pairs_ok (facts : Izar1880RunFacts config pre) :
    ∃ pairs, consolidationPairs pre = .ok pairs ∧ ∀ p ∈ pairs,
      p.1.toNat < pre.validators.data.size ∧ p.2.toNat < pre.validators.data.size := by
  let inside := fun p : ValidatorIndex × ValidatorIndex =>
    p.1.toNat < pre.validators.data.size ∧ p.2.toNat < pre.validators.data.size
  suffices ∃ pairs, pqConsolidationPairs pre = .ok pairs ∧ ∀ p ∈ pairs, inside p by
    obtain ⟨pairs, ok, valid⟩ := this
    refine ⟨_, consolidationPairs_ok ok, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
      exact facts.pairs _ (Array.mem_toList_iff.mp hc)
    · exact valid p h
  unfold pqConsolidationPairs pqConsolidationPairsOf
  generalize he : (pre.validatorPqRegistrations (by decide)).data.toList = regs
  have valid : ∀ r ∈ regs, inside (r.validatorIndex, r.targetIndex) := by
    subst regs
    exact fun r hr => facts.registrations _ (Array.mem_toList_iff.mp hr)
  clear he
  induction regs with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons r rs ih =>
    obtain ⟨tail, ok, each⟩ := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx))
    have both := valid r List.mem_cons_self
    have read := (getValidator_eq_ok_iff (state := pre) (index := r.validatorIndex)).mpr
      (Array.getElem?_eq_getElem both.1)
    rw [List.filterMapM_cons]
    split
    · rw [ok]
      simp only [read]
      by_cases h : (pre.validators.data[r.validatorIndex.toNat]'both.1).exitEpoch = FAR_FUTURE_EPOCH
      · refine ⟨(r.validatorIndex, r.targetIndex) :: tail, ?_,
          List.forall_mem_cons.mpr ⟨both, each⟩⟩
        simp only [bind, Except.bind, pure, Except.pure, h, ↓reduceIte]
      · refine ⟨tail, ?_, each⟩
        simp only [bind, Except.bind, pure, Except.pure, h, ↓reduceIte]
    · exact ⟨_, ok, each⟩

private theorem move_ok {s : BeaconState preset .pq} {source target : ValidatorIndex}
    (src : source.toNat < s.balances.data.size) (dst : target.toNat < s.balances.data.size)
    (low : ∀ b ∈ s.balances.data, b.toNat < 2 ^ 63) {cap : Gwei} (small : cap.toNat < 2 ^ 63)
    {delta : Gwei} (room : delta ≤ saturatingSub cap s.balances.data[target.toNat]) :
    ∃ t, (do
      let a ← decreaseBalance s source delta
      increaseBalance a target delta) = .ok t ∧ t.validators = s.validators ∧ t.slot = s.slot ∧
      t.attestingSets = s.attestingSets ∧ t.balances.data.size = s.balances.data.size ∧
      ∀ b ∈ t.balances.data, b.toNat < 2 ^ 63 := by
  let lowered := saturatingSub s.balances.data[source.toNat] delta
  let a := s.putBalance source.toNat src lowered
  have size : a.balances.data.size = s.balances.data.size := by simp [a, BeaconState.putBalance]
  have ht : target.toNat < a.balances.data.size := by omega
  have sourceLow : lowered.toNat ≤ s.balances.data[source.toNat].toNat := by
    rw [show lowered = _ from rfl, toNat_saturatingSub]
    omega
  have le : a.balances.data[target.toNat].toNat ≤ s.balances.data[target.toNat].toNat := by
    simp only [a, BeaconState.putBalance, Array.getElem_set]
    split
    · rename_i h
      simpa only [h] using sourceLow
    · exact Nat.le_refl _
  have total : a.balances.data[target.toNat].toNat + delta.toNat < 2 ^ 63 := by
    have := low _ (Array.getElem_mem dst)
    rw [UInt64.le_iff_toNat_le, toNat_saturatingSub] at room
    omega
  have add : a.balances.data[target.toNat].toNat + delta.toNat < 2 ^ 64 := by omega
  refine ⟨_, bind_ok_iff.mpr ⟨a, decreaseBalance_eq_ok_iff.mpr ⟨src, rfl⟩,
    increaseBalance_eq_ok_iff.mpr ⟨ht, add, rfl⟩⟩, rfl, rfl, rfl, ?_, ?_⟩
  · simp [BeaconState.putBalance, size]
  intro b mem
  simp only [BeaconState.putBalance] at mem
  rcases Array.mem_or_eq_of_mem_set mem with old | rfl
  · simp only [a, BeaconState.putBalance] at old
    rcases Array.mem_or_eq_of_mem_set old with before | rfl
    · exact low _ before
    · exact Nat.lt_of_le_of_lt sourceLow (low _ (Array.getElem_mem src))
  · rw [toNat_add_of_lt add]
    exact total

private theorem transfer_ok (facts : Izar1880RunFacts config pre)
    {s : BeaconState preset .pq} {source target : ValidatorIndex}
    (src : source.toNat < s.balances.data.size) (dst : target.toNat < s.balances.data.size)
    (low : ∀ b ∈ s.balances.data, b.toNat < 2 ^ 63)
    {read : BeaconState preset .pq → ValidatorIndex → Except AccessorError Gwei}
    {cap : Gwei} (found : read s target = .ok cap) (small : cap.toNat < 2 ^ 63) :
    ∃ t, applyConsolidation pre read s source target = .ok t ∧ t.validators = s.validators ∧
      t.slot = s.slot ∧ t.attestingSets = s.attestingSets ∧
      t.balances.data.size = s.balances.data.size ∧
      ∀ b ∈ t.balances.data, b.toNat < 2 ^ 63 := by
  have locked : ∃ n, getPendingBalanceToWithdraw pre (by decide) source = .ok n := by
    simp only [getPendingBalanceToWithdraw, ofNat?, dite_eq_left (facts.locked source)]
    exact ⟨_, rfl⟩
  obtain ⟨_, pending⟩ := locked
  have a := (getBalance_eq_ok_iff (state := s) (index := source)).mpr
    (Array.getElem?_eq_getElem src)
  have b := (getBalance_eq_ok_iff (state := s) (index := target)).mpr
    (Array.getElem?_eq_getElem dst)
  unfold applyConsolidation
  rw [found, a, b, pending]
  dsimp only
  apply move_ok src dst low small
  rw [UInt64.le_iff_toNat_le, ConsolidationRounding.toNat_min]
  exact Nat.min_le_left _ _

private theorem consolidate_ok (facts : Izar1880RunFacts config pre)
    {s : BeaconState preset .pq} {epoch : Epoch}
    (same : s.validators.data.size = pre.validators.data.size)
    (size : s.balances.data.size = pre.validators.data.size)
    (low : ∀ b ∈ s.balances.data, b.toNat < 2 ^ 63)
    (caps : ∀ v ∈ s.validators.data, v.maxEffectiveBalance.toNat < 2 ^ 63) :
    ∃ t, processConsolidations pre epoch (fun a i => do
      let v ← getValidator a i
      return ⟨v.activationEpoch, v.slashed, v.exitEpoch, legacy (← getValidator pre i) v⟩)
      (fun a i => return (← getValidator a i).maxEffectiveBalance) s = .ok t ∧
      t.validators = s.validators ∧ t.slot = s.slot ∧ t.attestingSets = s.attestingSets ∧
      t.balances.data.size = pre.validators.data.size ∧
      ∀ b ∈ t.balances.data, b.toNat < 2 ^ 63 := by
  obtain ⟨pairs, collected, valid⟩ := pairs_ok facts
  unfold processConsolidations processConsolidationsWith
  rw [collected]
  let P := fun t : BeaconState preset .pq => t.validators = s.validators ∧ t.slot = s.slot ∧
    t.attestingSets = s.attestingSets ∧
    t.balances.data.size = pre.validators.data.size ∧ ∀ b ∈ t.balances.data, b.toNat < 2 ^ 63
  have start : P s := ⟨rfl, rfl, rfl, size, low⟩
  suffices ∀ {g : BeaconState preset .pq → ValidatorIndex × ValidatorIndex →
      Except AccessorError (BeaconState preset .pq)},
      (∀ a, ∀ x ∈ pairs, P a → ∃ t, g a x = .ok t ∧ P t) →
        ∃ t, pairs.foldlM g s = .ok t ∧ P t by
    simp only [bind, Except.bind]
    apply this
    rintro a ⟨i, j⟩ mem ⟨registry, slot, ring, length, bounded⟩
    obtain ⟨hi, hj⟩ := valid (i, j) mem
    dsimp only at hi hj
    have n : a.validators.data.size = pre.validators.data.size := by rw [registry, same]
    have read (k : ValidatorIndex) (h : k.toNat < pre.validators.data.size) :=
      (getValidator_eq_ok_iff (state := a) (index := k)).mpr (Array.getElem?_eq_getElem (by omega))
    have old (k : ValidatorIndex) (h : k.toNat < pre.validators.data.size) :=
      (getValidator_eq_ok_iff (state := pre) (index := k)).mpr (Array.getElem?_eq_getElem h)
    simp only [read i hi, read j hj, old i hi, old j hj, pure, Except.pure]
    split
    · have h : j.toNat < a.validators.data.size := by omega
      have small := caps a.validators.data[j.toNat] (by rw [← registry]; exact Array.getElem_mem h)
      obtain ⟨t, ok, vr, sl, ar, sz, bound⟩ := transfer_ok facts (s := a)
        (source := i) (target := j) (by omega) (by omega) bounded
        (read := fun a k => return (← getValidator a k).maxEffectiveBalance)
        (by rw [read j hj]; rfl) small
      exact ⟨t, ok, vr.trans registry, sl.trans slot, ar.trans ring, sz.trans length, bound⟩
    · exact ⟨a, rfl, registry, slot, ring, length, bounded⟩
  intro g step
  obtain ⟨t, computed⟩ := foldlM_exists_ok_of_invariant P step s start
  refine ⟨t, computed, foldlM_ok_invariant_of_mem P ?_ start computed⟩
  intro a x b mem holds ok
  obtain ⟨_, eq, kept⟩ := step a x mem holds
  rw [ok, Except.ok.injEq] at eq
  exact eq.symm ▸ kept

private theorem loop_ok {σ : Type} {xs : List Nat} (P : σ → Prop) {init : σ}
    {f : (i : Nat) → i ∈ xs → σ → Except TransitionError (ForInStep σ)} (start : P init)
    (step : ∀ i h a, P a → ∃ b, f i h a = .ok (.yield b) ∧ P b) :
    ∃ b, forIn' xs init f = .ok b := by
  induction xs generalizing init with
  | nil => exact ⟨_, rfl⟩
  | cons i xs ih =>
    obtain ⟨b, ok, kept⟩ := step i List.mem_cons_self init start
    rw [List.forIn'_cons, ok]
    exact ih (f := fun j h => f j (List.mem_cons_of_mem _ h)) kept
      (fun j h => step j (List.mem_cons_of_mem _ h))

private theorem builders_ok (facts : Izar1880RunFacts config pre)
    {q : Gwei} (quorum : getBuilderPaymentQuorumThreshold pre = .ok q) :
    ∃ out, buildersAndPayments pre = .ok out := by
  unfold buildersAndPayments
  simp only [liftAccessor, quorum, Except.mapError]
  let valid := fun ps : Vector BuilderPendingPayment (2 * preset.SLOTS_PER_EPOCH.toNat) =>
    ∀ p ∈ ps.toArray, p.withdrawal.amount ≠ 0 →
      p.withdrawal.builderIndex.toNat < (pre.builders (by decide)).data.size
  have cleared {ps} (holds : valid ps) {i : Nat} (hi : i < 2 * preset.SLOTS_PER_EPOCH.toNat) :
      valid (ps.set i BuilderPendingPayment.empty hi) := by
    intro p mem nonzero
    rw [Vector.toArray_set] at mem
    rcases Array.mem_or_eq_of_mem_set mem with old | rfl
    · exact holds p old nonzero
    · exact absurd rfl nonzero
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range']
  suffices ∀ {α β : Type} {x : Except TransitionError α} {f : α → β},
      (∃ a, x = .ok a) → ∃ b, (x >>= fun a => pure (f a)) = .ok b by
    rw [show (Except.ok q : Except TransitionError Gwei) = pure q from rfl, pure_bind]
    apply this
    refine loop_ok (fun a => valid a.2) facts.payments ?_
    rintro i h ⟨ws, ps⟩ holds
    dsimp only at *
    split
    · rename_i nz
      have hi : i < 2 * preset.SLOTS_PER_EPOCH.toNat := by
        simpa [Std.Legacy.Range.size] using h
      have inside := holds ps[i] (by simp) (by simpa using nz)
      simp only [paymentBuilder, Array.getElem?_eq_getElem inside, bind, Except.bind, pure,
        Except.pure]
      split
      · split <;> exact ⟨_, rfl, cleared holds hi⟩
      · exact ⟨_, rfl, holds⟩
    · exact ⟨_, rfl, holds⟩
  rintro _ _ _ _ ⟨a, h⟩
  rw [h]
  exact ⟨_, rfl⟩

private theorem marked_le (vs : Array Validator) (marks : Array Bool) :
    sumMarked vs marks ≤ (vs.toList.map (·.effectiveBalance.toNat)).sum := by
  rw [sumMarked, ← Array.foldl_toList, Array.toList_zip]
  generalize vs.toList = xs, marks.toList = ys
  suffices ∀ n : Nat, (xs.zip ys).foldl (fun n p =>
      if p.2 then n + p.1.effectiveBalance.toNat else n) n ≤
      n + (xs.map (·.effectiveBalance.toNat)).sum by simpa using this 0
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys =>
      intro n
      simp only [List.zip_cons_cons, List.foldl_cons, List.map_cons, List.sum_cons]
      exact Nat.le_trans (ih ys _) (by split <;> simp [Nat.add_assoc])

private theorem quorum_ok (facts : Izar1880RunFacts config pre)
    (p : Izar1880PresetFacts preset config) :
    ∃ q, getBuilderPaymentQuorumThreshold pre = .ok q := by
  let positions := pre.validators.data.toList.zipIdx.filterMap fun (v, i) =>
    if isActiveValidatorAtFork .hegota v (getCurrentEpoch pre) then some i else none
  have convert : ∀ i ∈ positions, ∃ j, ofNatChecked i = .ok j ∧
      j.toNat < pre.validators.data.size := by
    intro i mem
    obtain ⟨⟨v, k⟩, hk, eq⟩ := List.mem_filterMap.mp mem
    have inside : k < pre.validators.data.size := by simpa using (List.mem_zipIdx' hk).1
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at eq
    have fits : k < 2 ^ 64 := by have := facts.few; omega
    rw [← eq.2]
    exact ⟨_, ofNatChecked_of_lt fits, by rwa [toNat_toUInt64 fits]⟩
  obtain ⟨xs, made, valid⟩ := mapM_exists_ok_forall
    (holds := fun j : UInt64 => j.toNat < pre.validators.data.size) positions convert
  have read : getActiveValidatorIndicesChecked pre (getCurrentEpoch pre) = .ok xs := by
    unfold getActiveValidatorIndicesChecked
    rw [dite_eq_right (by decide)]
    change liftArith (positions.mapM ofNatChecked) = _
    rw [made]; rfl
  have none : xs.find? (pre.validators.data.size ≤ ·.toNat) = none := by
    apply List.find?_eq_none.mpr
    intro j hj
    simp [Nat.not_le.mpr (valid j hj)]
  have total : ∃ t, getTotalActiveBalance pre = .ok t := by
    have lt := Nat.lt_of_le_of_lt (marked_le pre.validators.data
      (markIndices pre.validators.data.size xs)) facts.effective
    simp only [getTotalActiveBalance, read, bind, Except.bind, getTotalBalance, none,
      Nat.not_le.mpr lt, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨t, ht⟩ := total
  have fits : (t / preset.SLOTS_PER_EPOCH).toNat * BUILDER_PAYMENT_THRESHOLD_NUMERATOR.toNat <
      2 ^ 64 := by
    rw [UInt64.toNat_div, show BUILDER_PAYMENT_THRESHOLD_NUMERATOR.toNat = 6 from rfl]
    have : t.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ t.toNat / 6 :=
      Nat.div_le_div_left p.slots (by decide)
    have := t.toNat_lt
    omega
  simp only [getBuilderPaymentQuorumThreshold, ht, bind, Except.bind, mulChecked_of_lt fits]
  exact ⟨_, rfl⟩

private def bounded (preset : Preset) (v : Validator) : Prop :=
  v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR ∧
    v.maxEffectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR

private theorem update_ok (p : Izar1880PresetFacts preset config) {s : BeaconState preset .pq}
    (length : s.balances.data.size = s.validators.data.size)
    (low : ∀ b ∈ s.balances.data, b.toNat < 2 ^ 63)
    (caps : ∀ v ∈ s.validators.data, bounded preset v) :
    ∃ t, processEffectiveBalanceUpdates s = .ok t ∧ t.slot = s.slot ∧
      t.attestingSets = s.attestingSets ∧
      t.validators.data.size = s.validators.data.size ∧
      ∀ v ∈ t.validators.data, bounded preset v := by
  let P := fun t : BeaconState preset .pq => t.slot = s.slot ∧ t.attestingSets = s.attestingSets ∧
    t.validators.data.size = s.validators.data.size ∧
    (∀ v ∈ t.validators.data, bounded preset v) ∧ t.balances = s.balances
  have start : P s := ⟨rfl, rfl, rfl, caps, rfl⟩
  have step : ∀ t, ∀ i ∈ List.range s.validators.data.size, P t →
      ∃ u, updateEffectiveBalance t i = .ok u ∧ P u := by
    rintro t i mem ⟨slot, ring, size, valid, same⟩
    have hi := List.mem_range.mp mem
    have hv : i < t.validators.data.size := by omega
    have hb : i < t.balances.data.size := by rw [same]; omega
    let v := t.validators.data[i]
    let b := t.balances.data[i]
    have hl : b.toNat < 2 ^ 63 := low b (same ▸ Array.getElem_mem hb)
    obtain ⟨he, hc⟩ := valid v (Array.getElem_mem hv)
    have old := Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp he) p.small
    have down := mulChecked_of_lt (Nat.lt_trans p.down (by decide))
    have up := mulChecked_of_lt (Nat.lt_trans p.up (by decide))
    have addDown := addChecked_of_lt (a := b) (b := preset.EFFECTIVE_BALANCE_INCREMENT /
      preset.HYSTERESIS_QUOTIENT * preset.HYSTERESIS_DOWNWARD_MULTIPLIER)
      (by have := (mulChecked_ok_iff.mp down).2; have := p.down; omega)
    have addUp := addChecked_of_lt (a := v.effectiveBalance) (b :=
      preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT *
        preset.HYSTERESIS_UPWARD_MULTIPLIER)
      (by have := (mulChecked_ok_iff.mp up).2; have := p.up; omega)
    have result : ∃ r, updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset .pq v)
        b v.effectiveBalance = .ok r := by
      have step : divChecked preset.EFFECTIVE_BALANCE_INCREMENT preset.HYSTERESIS_QUOTIENT =
          .ok (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT) :=
        divChecked_ok_iff_div_eq.mpr ⟨p.quotient, rfl⟩
      have round := (roundToIncrement_ok_iff (amount := b)).mpr ⟨p.increment, rfl⟩
      simp only [updatedEffectiveBalance, leavesBand, liftAccessor, liftArith, step, down, up,
        addDown, addUp, round, Except.mapError, bind, Except.bind, pure, Except.pure]
      split <;> rename_i eq <;> split at eq <;> simp_all
      split <;> exact ⟨_, rfl⟩
    obtain ⟨r, computed⟩ := result
    obtain ⟨_, _, -, -, value⟩ := IzarEffectiveBalance.updatedEffectiveBalance_toNat computed
    have bound : r ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR := by
      rw [UInt64.le_iff_toNat_le, value, ConsolidationRounding.updated]
      split
      · exact Nat.le_trans (Nat.min_le_right _ _) (UInt64.le_iff_toNat_le.mp hc)
      · exact UInt64.le_iff_toNat_le.mp he
    refine ⟨t.putValidator i hv { v with effectiveBalance := r }, ?_, slot, ring, ?_, ?_, same⟩
    · simp only [updateEffectiveBalance, liftAccessor, bind_ok_iff, mapError_ok_iff]
      exact ⟨v, getValidatorAt_eq_ok_iff.mpr (Array.getElem?_eq_getElem hv), b,
        getBalanceAt_eq_ok_iff.mpr (Array.getElem?_eq_getElem hb), r, computed,
        by simp [BeaconState.setValidatorAt, hv]⟩
    · simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set, size]
    · intro w hw
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at hw
      rcases Array.mem_or_eq_of_mem_set hw with h | rfl
      · exact valid _ h
      · exact ⟨bound, hc⟩
  obtain ⟨t, ok⟩ := foldlM_exists_ok_of_invariant P step s start
  obtain ⟨slot, ring, size, valid, -⟩ := foldlM_ok_invariant_of_mem P
    (fun a i u mem h eq => by
      obtain ⟨_, e, kept⟩ := step a i mem h
      rw [Except.ok.inj (eq.symm.trans e)]
      exact kept) start ok
  exact ⟨t, ok, slot, ring, size, valid⟩

private theorem exit_bounds {vs out : Array Validator} {epoch delay : Epoch}
    (valid : ∀ v ∈ vs, bounded preset v)
    (ok : initiateLegacyValidatorExits legacy epoch delay pre.validators.data vs = .ok out) :
    out.size = vs.size ∧ ∀ v ∈ out, bounded preset v := by
  unfold initiateLegacyValidatorExits at ok
  obtain ⟨_, -, exits⟩ := bind_ok_iff.mp ok
  obtain ⟨size, each⟩ := legacyValidatorExitsWith_ok_iff.mp exits
  refine ⟨size, fun v mem => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem mem
  have inside : i < vs.size := by omega
  obtain ⟨old, -, kept, changed⟩ := each i inside
  have h := valid _ (Array.getElem_mem inside)
  cases eq : legacy old vs[i] with
  | false => rwa [kept eq]
  | true =>
    rw [changed eq]
    unfold legacyValidatorExit
    repeat' split <;> try exact h

/-- Distinct active, unslashed positions for each epoch that the upgrade draws. -/
def Ready (s : BeaconState preset .pq) : Prop :=
  ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
    ∃ indices : List Nat, indices.Nodup ∧ preset.SLOTS_PER_EPOCH.toNat ≤ indices.length ∧
      ∀ i ∈ indices, ∃ v, s.validators.data[i]? = some v ∧ v.slashed = false ∧
        isActiveValidator v (getCurrentEpoch s + offset.toUInt64) = true

private theorem initial_ok (p : Izar1880PresetFacts preset config)
    -- The upgrade starts from the Heze state `pre`.
    (pre : BeaconState preset .hegota)
    (vs : Array Validator) (builders : Builders .pq) :
    -- Building the state before any transfer succeeds, and it holds the validators `vs`.
    ∃ s, initial config pre vs builders = .ok s ∧ s.validators.data = vs ∧
      -- It has the slot and the balances of `pre`.
      s.slot = pre.slot ∧ s.balances.data = pre.balances.data ∧
      -- Its attesting sets are empty.
      (s.attestingSets = fun _ => Vector.replicate _ default) ∧
      -- If `vs` has one validator per old one, the flags and the scores still match the registry.
      (vs.size = pre.validators.data.size → ParticipationMatches pre → InactivityScoresMatch pre →
        ParticipationMatches s ∧ InactivityScoresMatch s) := by
  unfold initial
  dsimp only
  rw [dite_eq_left p.ptc]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl, fun size flags scores =>
    ⟨fun _ => by
      obtain ⟨previous, current⟩ := flags (by decide)
      exact ⟨previous.trans size.symm, current.trans size.symm⟩,
      fun _ => (scores (by decide)).trans size.symm⟩⟩

/-- The upgrade builds both attesting sets and preserves the candidates before the draws. -/
theorem beforeDraws_ok (facts : Izar1880RunFacts config pre)
    (p : Izar1880PresetFacts preset config) (enough : EnoughRegistered config pre) :
    ∃ s t, beforeDraws config pre = .ok t ∧ upgradeAttestingSets config s = .ok t ∧
      (s.attestingSets = fun _ => Vector.replicate _ default) ∧
      t.slot = pre.slot ∧ t.validators.data.size ≤
        pre.validators.data.size + (pre.pendingDeposits (by decide)).data.size ∧ Ready t := by
  have nz : preset.SLOTS_PER_EPOCH ≠ 0 := fun eq => by have := p.slots; simp [eq] at this
  have epoch : liftAccessor (liftArith (divChecked pre.slot preset.SLOTS_PER_EPOCH)) =
      .ok (getCurrentEpoch pre) := by rw [divChecked, ite_eq_right nz]; rfl
  obtain ⟨vs, converted⟩ := convert_ok facts
    (izarSweepThreshold preset preset.MAX_EFFECTIVE_BALANCE_IZAR)
  have size := upgradeValidatorsToIzar_size converted
  have old := fun v h => UInt64.le_trans (facts.capped v h) p.electra
  have valid : ∀ v ∈ vs.map record, bounded preset v := by
    intro v member
    obtain ⟨w, hw, rfl⟩ := Array.mem_map.mp member
    refine ⟨?_, upgradeValidatorsToIzar_thresholdsBounded p.ordered p.electra old converted w hw⟩
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hw
    have h : i < pre.validators.data.size := by omega
    have eq := (upgradeValidatorsToIzar_fields converted (Array.getElem?_eq_getElem h)
      (Array.getElem?_eq_getElem hi)).2.2.1
    exact UInt64.le_trans (UInt64.le_of_eq eq) (old _ (Array.getElem_mem h))
  obtain ⟨q, quorum⟩ := quorum_ok facts p
  obtain ⟨⟨builders, payments, withdrawals⟩, paid⟩ := builders_ok facts quorum
  obtain ⟨s, built, registry, slot, balances, empty, lists⟩ :=
    initial_ok p pre (vs.map record) builders
  have length : s.validators.data.size = pre.validators.data.size := by simp [registry, size]
  obtain ⟨m, moved, same, time, ring, count, low⟩ := consolidate_ok (s := s)
    (epoch := getCurrentEpoch pre) facts length (balances ▸ facts.balances)
    (balances ▸ facts.low) (by
      rw [registry]
      exact fun v h => Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp (valid v h).2) p.small)
  have reg : m.validators.data = vs.map record := by rw [same, registry]
  have len : m.validators.data.size = pre.validators.data.size := by rw [same, length]
  obtain ⟨partials, filtered⟩ := partials_ok facts size
  obtain ⟨exited, exits⟩ := exits_ok len facts
  have written := exits
  rw [reg] at written
  obtain ⟨n, caps⟩ := exit_bounds valid written
  let a : BeaconState preset .pq := { m with
    validators := .ofData exited
      (withinBound_forkLimit_none fun before => absurd before (by decide))
    pendingPartialWithdrawals := fun _ => ⟨partials,
      withinBound_forkLimit_none fun before => absurd before (by decide)⟩ }
  have an : a.validators.data.size = pre.validators.data.size := by
    change exited.size = _
    rw [n, Array.size_map, size]
  have others := (processConsolidations_fields moved).1
  have sum : balanceSum a = balanceSum pre := by
    change balanceSum m = _
    rw [processConsolidations_balanceSum moved, balanceSum, balanceSum, balances]
  obtain ⟨startFlags, startScores⟩ := lists (by rw [Array.size_map, size]) facts.flags facts.scores
  have flags : ParticipationMatches a := by
    intro altair
    rw [an, ← length]
    change (m.previousEpochParticipation altair).data.size = _ ∧
      (m.currentEpochParticipation altair).data.size = _
    rw [others]
    exact startFlags altair
  have scores : InactivityScoresMatch a := by
    intro altair
    rw [an, ← length]
    change (m.inactivityScores altair).data.size = _
    rw [others]
    exact startScores altair
  -- The leftover deposits fit, since the supply and the registry load count them.
  obtain ⟨d, deposited⟩ := leftovers_ok facts p.increment (s := a) (time.trans slot) an
    (count.trans an.symm) flags scores sum
  have leftover := processLegacyDeposits_frame deposited
  have grown := processLegacyDeposits_size_le deposited
  have matched : d.balances.data.size = d.validators.data.size :=
    leftover.balancesSize (count.trans an.symm)
  obtain ⟨_, applied⟩ := processLegacyDeposits_applied
    (show BalancesMatch a from count.trans an.symm) deposited
  have lowAfter : ∀ b ∈ d.balances.data, b.toNat < 2 ^ 63 := by
    intro b member
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem member
    have := balance_le_balanceSum d hi
    have := applied.ether
    have := facts.supply
    omega
  have capsAfter : ∀ v ∈ d.validators.data, bounded preset v := by
    obtain ⟨fresh, eq, new⟩ := leftover.registry
    intro v member
    rw [eq] at member
    rcases Array.mem_append.mp member with old | added
    · exact caps v old
    · obtain ⟨w, e, -, -, rfl⟩ := new v added
      have cap : (leftoverValidator preset (getCurrentEpoch a) w e).maxEffectiveBalance ≤
        preset.MAX_EFFECTIVE_BALANCE_IZAR := getDepositMaxEffectiveBalance_le_izar
      exact ⟨UInt64.le_trans Std.min_le_right cap, cap⟩
  obtain ⟨b, updated, bs, br, bn, bounds⟩ := update_ok (s := d) p matched lowAfter capsAfter
  let c := { b with builderPendingPayments := fun _ => payments
                    builderPendingWithdrawals := fun _ => withdrawals }
  have cs : c.slot = pre.slot := bs.trans (leftover.slot.trans (time.trans slot))
  have cn : c.validators.data.size ≤
      pre.validators.data.size + (pre.pendingDeposits (by decide)).data.size := by
    change b.validators.data.size ≤ _
    rw [bn, ← an]
    exact grown
  have ringKept : d.attestingSets = a.attestingSets := by rw [leftover.rest]
  obtain ⟨t, made⟩ := upgradeAttestingSets_exists_ok (post := c)
    (by simpa only [getCurrentEpoch, cs] using facts.seed) p.lookahead
    (Nat.le_trans cn facts.few) p.rounds p.fits (fun v mem => (bounds v mem).1)
    (by rw [p.three]; decide)
  have frame := upgradeAttestingSets_frame made
  have tv : t.validators = c.validators := by rw [frame]
  have ts : t.slot = c.slot := by rw [frame]
  have result := ts.trans cs
  refine ⟨c, t, ?_, made, br.trans (ringKept.trans (ring.trans empty)), result,
    by rw [tv]; exact cn, ?_⟩
  · unfold beforeDraws
    simp only [bind_ok_iff]
    exact ⟨_, epoch, _, converted, _, paid, _, built, _, mapError_ok_iff.mpr moved,
      _, filtered, _, mapError_ok_iff.mpr exits, _, deposited, _, updated,
      mapError_ok_iff.mpr made⟩
  · unfold Ready
    rw [tv, show getCurrentEpoch t = getCurrentEpoch pre by simp [getCurrentEpoch, result]]
    exact enough.afterUpdates (a := d) (b := b) converted written
      (fun i inside => leftover.getElem? inside) updated

private theorem range_ok {α : Type} {n : Nat} {f : Nat → Except AccessorError α}
    (each : ∀ i < n, ∃ x, f i = .ok x) : ∃ xs, (Vector.range n).mapM f = .ok xs := by
  have h : ∀ i : Fin n, ∃ x, f i.val = .ok x := fun i => each i i.isLt
  let xs := Vector.ofFn fun i => (h i).choose
  refine ⟨xs, vector_mapM_eq_ok_iff.mpr fun i hi => ?_⟩
  simpa [xs] using (h ⟨i, hi⟩).choose_spec

private theorem seed_ok (p : Izar1880PresetFacts preset config) (s : BeaconState preset .pq)
    (domain : DomainType) {epoch : Epoch}
    (room : epoch.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64) :
    ∃ seed, getSeed s epoch domain = .ok seed := by
  have sub : ∀ a b : UInt64, b.toNat ≤ a.toNat → subChecked a b = .ok (a - b) :=
    fun a b le => by simp [subChecked, UInt64.le_iff_toNat_le, le]
  have ahead := p.lookahead
  have sum := toNat_add_of_lt room
  have first := sub (epoch + preset.EPOCHS_PER_HISTORICAL_VECTOR) preset.MIN_SEED_LOOKAHEAD
    (by omega)
  have second := sub (epoch + preset.EPOCHS_PER_HISTORICAL_VECTOR - preset.MIN_SEED_LOOKAHEAD) 1
    (by rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]; simp; omega)
  have nz : preset.EPOCHS_PER_HISTORICAL_VECTOR ≠ 0 := fun eq => by simp [eq] at ahead
  simp only [getSeed, getRandaoMix, readCircular, liftArith, addChecked_of_lt room,
    first, second, nz, bind, Except.bind, Except.mapError, pure, Except.pure, dite_false]
  exact ⟨_, rfl⟩

private theorem epoch_ok (facts : Izar1880RunFacts config pre)
    (p : Izar1880PresetFacts preset config)
    {i : Nat} (hi : i ≤ preset.MIN_SEED_LOOKAHEAD.toNat) :
    let e := getCurrentEpoch pre + i.toUInt64
    addChecked (getCurrentEpoch pre) i.toUInt64 = .ok e ∧
      e.toNat = (getCurrentEpoch pre).toNat + i ∧
      e.toNat + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 := by
  have seed := facts.seed
  rw [p.one, UInt64.toNat_one] at hi
  have nat := toNat_toUInt64 (n := i) (by omega)
  have ok := addChecked_of_lt (a := getCurrentEpoch pre) (b := i.toUInt64) (by omega)
  have eq := (addChecked_ok_iff.mp ok).2
  exact ⟨ok, by omega, by omega⟩

private theorem slot_ok (facts : Izar1880RunFacts config pre)
    (p : Izar1880PresetFacts preset config)
    {i j : Nat} (hi : i ≤ preset.MIN_SEED_LOOKAHEAD.toNat) (hj : j < preset.SLOTS_PER_EPOCH.toNat) :
    let e := getCurrentEpoch pre + i.toUInt64
    ∃ start slot, computeStartSlotAtEpoch preset e = .ok start ∧
      addChecked start j.toUInt64 = .ok slot ∧ computeEpochAtSlot preset slot = e := by
  let e := getCurrentEpoch pre + i.toUInt64
  have eq : e.toNat = (getCurrentEpoch pre).toNat + i := (epoch_ok facts p hi).2.1
  have endLe := Nat.le_trans (Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat
    (show e.toNat + 1 ≤ (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1 by
      omega)) facts.slots
  rw [Nat.add_mul, Nat.one_mul] at endLe
  have pos : 0 < preset.SLOTS_PER_EPOCH.toNat := by omega
  have mul := mulChecked_of_lt (a := e) (b := preset.SLOTS_PER_EPOCH) (by omega)
  have start := (mulChecked_ok_iff.mp mul).2
  have nat := toNat_toUInt64 (n := j) (by omega)
  have add := addChecked_of_lt (a := e * preset.SLOTS_PER_EPOCH) (b := j.toUInt64) (by omega)
  refine ⟨_, _, mul, add, ?_⟩
  rw [computeEpochAtSlot, ← UInt64.toNat_inj, UInt64.toNat_div, (addChecked_ok_iff.mp add).2,
    start, nat, Nat.add_comm, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt hj, Nat.zero_add]

private theorem candidates_ok (p : Izar1880PresetFacts preset config) {s : BeaconState preset .pq}
    (few : s.validators.data.size ≤ 2 ^ 40) (ready : Ready s)
    {i : Nat} (hi : i ≤ preset.MIN_SEED_LOOKAHEAD.toNat) :
    ∃ xs, pqProposerCandidates s (by decide) (getCurrentEpoch s + i.toUInt64) = .ok xs ∧
      xs.size ≠ 0 := by
  obtain ⟨indices, -, count, each⟩ := ready i hi
  have pos := p.slots
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil indices (show indices ≠ [] by
    intro eq; simp [eq] at count; omega)
  obtain ⟨v, read, clean, active⟩ := each k hk
  let entries := s.validators.data.toList.zipIdx.filterMap fun (w, n) =>
    if isActiveValidator w (getCurrentEpoch s + i.toUInt64) && !w.slashed then some n else none
  have member : k ∈ entries := List.mem_filterMap.mpr
    ⟨(v, k), List.mem_zipIdx_iff_getElem?.mpr (by simpa using read), by simp [active, clean]⟩
  have converted : entries.mapM ofNatChecked = .ok (entries.map Nat.toUInt64) := by
    refine mapM_ofNatChecked_eq_ok_iff.mpr ⟨fun n mem => ?_, rfl⟩
    obtain ⟨⟨w, j⟩, hj, eq⟩ := List.mem_filterMap.mp mem
    have inside : j < s.validators.data.size := by simpa using (List.mem_zipIdx' hj).1
    simp only [Option.ite_none_right_eq_some, Option.some.injEq] at eq
    omega
  refine ⟨(entries.map Nat.toUInt64).toArray, ?_, ?_⟩
  · unfold pqProposerCandidates
    exact bind_ok_iff.mpr ⟨_, mapError_ok_iff.mpr converted, rfl⟩
  · simpa only [List.size_toArray, List.length_map] using
      Nat.ne_of_gt (List.length_pos_of_mem member)

private theorem proposers_ok (facts : Izar1880RunFacts config pre)
    (p : Izar1880PresetFacts preset config) (draws : IzarPqUpgradeDrawsEnd config pre)
    {s : BeaconState preset .pq} (made : beforeDraws config pre = .ok s)
    (epoch : getCurrentEpoch s = getCurrentEpoch pre) (few : s.validators.data.size ≤ 2 ^ 40)
    (ready : Ready s) : ∃ l, initializeProposerLookahead s = .ok l := by
  unfold initializeProposerLookahead
  rw [epoch]
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq]
  rw [exists_comm]
  simp only [exists_and_left, exists_eq', and_true]
  apply range_ok
  intro i hi
  have within := Nat.le_of_lt_succ hi
  obtain ⟨checked, -, room⟩ := epoch_ok facts p within
  obtain ⟨xs, found, ne⟩ := candidates_ok p few ready within
  rw [epoch] at found
  obtain ⟨seed, seeded⟩ := seed_ok p s DOMAIN_BEACON_PROPOSER room
  simp only [getBeaconProposerIndices, dite_eq_left (show Fork.pq ≤ Fork.pq by decide),
    computeProposerIndices, bind_ok_iff]
  have start := (slot_ok facts p within (j := 0) (by have := p.slots; omega))
  obtain ⟨first, _, firstOk, -⟩ := start
  suffices ∃ ys, (Vector.range preset.SLOTS_PER_EPOCH.toNat).mapM (fun j => do
      let slot ← liftArith (addChecked first j.toUInt64)
      computeSlotProposer s xs (proposerSlotSeed seed slot)) = .ok ys by
    obtain ⟨ys, ok⟩ := this
    exact ⟨ys, _, mapError_ok_iff.mpr checked, _, found, _, seeded, _, mapError_ok_iff.mpr firstOk,
      ok⟩
  apply range_ok
  intro j hj
  obtain ⟨a, slot, ha, add, atEpoch⟩ := slot_ok facts p within hj
  cases Except.ok.inj (ha.symm.trans firstOk)
  obtain ⟨x, selected⟩ := (draws s made i within).1 seed seeded slot atEpoch xs found ne
  exact ⟨x, bind_ok_iff.mpr ⟨slot, mapError_ok_iff.mpr add, selected⟩⟩

/-! ## The two sets and the members of each slot

These local proofs use the arguments of `OrbitSizes`, `UpgradePqRun` and `PtcWindow`.

Importing those modules here would pull in the run proofs or the old draw bound.
-/

variable {fork : Fork}

private theorem computeAttestingSet_orbitSizes {state : BeaconState preset fork} {epoch : Epoch}
    {core candidates : List ValidatorIndex} {set : AttestingSet preset}
    (ok : computeAttestingSet config state epoch core candidates = .ok set) :
    set.orbitCandidateCount.toNat = (candidates.filter (!core.contains ·)).length ∧
      set.orbit.data.size = min config.ORBIT_SIZE.toNat set.orbitCandidateCount.toNat := by
  simp only [computeAttestingSet, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨orbit, drawn, _, _, stored, storedOk, count, countOk, rfl⟩ := ok
  have size := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp countOk)).2
  refine ⟨size, ?_⟩
  change stored.data.size = min _ count.toNat
  rw [← Array.length_toList, toAttestingSetIndices_ok storedOk, size]
  simp only [computeOrbitIndices, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at drawn
  obtain ⟨_, _, _, _, _, sampled, rfl⟩ := drawn
  simpa using mapM_ok_length sampled

private theorem computeAttestingSet_members_length {state : BeaconState preset .pq} {epoch : Epoch}
    {core candidates : List ValidatorIndex} {set : AttestingSet preset}
    (ok : computeAttestingSet config state epoch core candidates = .ok set)
    (distinct : candidates.Nodup) :
    set.epoch = epoch ∧ min config.ORBIT_SIZE.toNat candidates.length ≤ set.members.length := by
  have sizes := computeAttestingSet_orbitSizes ok
  simp only [computeAttestingSet, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨orbit, -, coreStored, coreOk, orbitStored, -, count, -, rfl⟩ := ok
  refine ⟨rfl, ?_⟩
  obtain ⟨countEq, orbitSize⟩ := sizes
  simp only at countEq orbitSize
  -- The candidates in the core are distinct members of the core.
  have inCore : (candidates.filter (core.contains ·)).length ≤ core.length :=
    ((distinct.filter _).subperm fun x member => by
      simpa using (List.mem_filter.mp member).2).length_le
  have split := List.length_eq_length_filter_add (core.contains ·) (l := candidates)
  have notCore : (candidates.filter (!core.contains ·)).length =
      (candidates.filter (fun x => !(core.contains x))).length := rfl
  simp only [AttestingSet.members_eq_mergeSort, List.length_mergeSort, List.length_append,
    toAttestingSetIndices_ok coreOk, Array.length_toList, orbitSize, countEq]
  rw [← notCore] at split
  omega

/-- The upgrade's attesting sets of its epoch and the next are read back as drawn.

Each is the set that `computeAttestingSet` draws from the candidates of its epoch.

It reads them on a state with the registry of the upgraded state. -/
private theorem getAttestingSet_upgradeAttestingSets {p q : BeaconState preset .pq}
    (three : preset.ATTESTING_SET_EPOCHS = 3) (ok : upgradeAttestingSets config p = .ok q)
    {offset : Nat} (within : offset ≤ 1) :
    ∃ set core candidates, getAttestingSet q (Nat.le_refl _)
        (getCurrentEpoch p + offset.toUInt64) = .ok set ∧
      getAttestingCandidates p (getCurrentEpoch p + offset.toUInt64) = .ok candidates ∧
      computeAttestingSet config q (getCurrentEpoch p + offset.toUInt64) core candidates =
        .ok set := by
  unfold upgradeAttestingSets at ok
  obtain ⟨middle, middleOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨core, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨next, nextOk, ok⟩ := bind_ok_iff.mp ok
  have nextNat := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).2
  have nextFits := (Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp nextOk)).1
  simp only [UInt64.toNat_one] at nextNat nextFits
  simp only [List.foldlM_cons, List.foldlM_nil, bind_ok_iff, pure, Except.pure] at ok
  obtain ⟨s, sOk, q', qOk, qEq'⟩ := ok
  obtain rfl := Except.ok.inj qEq'
  -- The writes keep the registry, which the candidates read.
  have middleFrame : middle.validators = p.validators ∧ middle.slot = p.slot := by
    unfold writeUpgradePreviousSet at middleOk
    dsimp only at middleOk
    split at middleOk
    · obtain ⟨_, -, middleOk⟩ := bind_ok_iff.mp middleOk
      cases middleOk
      exact ⟨rfl, rfl⟩
    · cases middleOk
      exact ⟨rfl, rfl⟩
  have sFrame := writeUpgradeAttestingSetWith_frame sOk
  have qFrame := writeUpgradeAttestingSetWith_frame qOk
  unfold writeUpgradeAttestingSetWith computeUpgradeAttestingSetWith at sOk qOk
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at sOk qOk
  obtain ⟨set1, ⟨cands1, cands1Ok, set1Ok⟩, ring1, ring1Ok, sEq⟩ := sOk
  obtain ⟨set2, ⟨cands2, cands2Ok, set2Ok⟩, ring2, ring2Ok, qEq⟩ := qOk
  have candidatesEq : ∀ e, getAttestingCandidates middle e = getAttestingCandidates p e := by
    intro e
    unfold getAttestingCandidates
    rw [middleFrame.1]
  have candidatesS : ∀ e, getAttestingCandidates s e = getAttestingCandidates p e := by
    intro e
    rw [← candidatesEq, sFrame]
    rfl
  have distinct1 := (getAttestingCandidates_spec cands1Ok).1
  have distinct2 := (getAttestingCandidates_spec cands2Ok).1
  have tag1 := (computeAttestingSet_members_length set1Ok distinct1).1
  have tag2 := (computeAttestingSet_members_length set2Ok distinct2).1
  -- The two epochs fall in different slots of a ring of three.
  have differ : getCurrentEpoch p % preset.ATTESTING_SET_EPOCHS ≠
      next % preset.ATTESTING_SET_EPOCHS := by
    intro same
    have := congrArg UInt64.toNat same
    rw [UInt64.toNat_mod, UInt64.toNat_mod, three, nextNat] at this
    simp only [show (3 : UInt64).toNat = 3 from rfl] at this
    omega
  have computedS : computeAttestingSet config s = computeAttestingSet config q' := by
    rw [← qEq]
    rfl
  -- The epoch of the write is the epoch of `middle`, which keeps the slot.
  have epochMiddle : getCurrentEpoch middle = getCurrentEpoch p := by
    simp only [getCurrentEpoch, middleFrame.2]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp within with rfl | rfl
  · -- The upgrade epoch: the second write leaves its slot.
    have epochEq : getCurrentEpoch p + (0 : Nat).toUInt64 = getCurrentEpoch p := by
      simp
    rw [epochEq]
    refine ⟨set1, core, cands1, ?_, by rw [← candidatesEq]; exact cands1Ok, ?_⟩
    · rw [← qEq]
      unfold getAttestingSet
      dsimp only
      have other : next % preset.ATTESTING_SET_EPOCHS ≠
          getCurrentEpoch p % preset.ATTESTING_SET_EPOCHS := fun same => differ same.symm
      rw [readCircular_writeCircular_of_ne ring2Ok other, ← sEq]
      dsimp only
      rw [readCircular_writeCircular ring1Ok]
      simp [tag1, bind, Except.bind, pure, Except.pure]
    · rw [← computedS, sFrame]
      exact set1Ok
  · -- The next epoch: the second write holds it.
    have epochEq : getCurrentEpoch p + (1 : Nat).toUInt64 = next := by
      apply UInt64.toNat_inj.mp
      rw [Base.Uint64.toNat_add_of_lt (by simpa using nextFits)]
      simpa using nextNat.symm
    rw [epochEq]
    refine ⟨set2, core, cands2, ?_, by rw [← candidatesS]; exact cands2Ok, ?_⟩
    · rw [← qEq]
      unfold getAttestingSet
      dsimp only
      rw [readCircular_writeCircular ring2Ok]
      simp [tag2, bind, Except.bind, pure, Except.pure]
    · rw [← qEq]
      exact set2Ok

/-- A position of an active, unslashed validator is a candidate of the epoch. -/
private theorem mem_toNat_getAttestingCandidates {state : BeaconState preset .pq} {epoch : Epoch}
    {candidates : List ValidatorIndex}
    (computed : getAttestingCandidates state epoch = .ok candidates) {i : Nat}
    {validator : Validator} (read : state.validators.data[i]? = some validator)
    (active : isActiveValidator validator epoch = true) (unslashed : validator.slashed = false) :
    i ∈ candidates.map UInt64.toNat := by
  unfold getAttestingCandidates at computed
  obtain ⟨fits, rfl⟩ := Uint64.mapM_ofNatChecked_eq_ok_iff.mp (mapError_ok_iff.mp computed)
  have position : i ∈ (state.validators.data.toList.zipIdx.filterMap fun (validator, index) =>
      if isActiveValidator validator epoch && !validator.slashed then some index else none) :=
    List.mem_filterMap.mpr ⟨(validator, i), List.mem_zipIdx_iff_getElem?.mpr (by simpa using read),
      by simp [active, unslashed]⟩
  rw [List.map_map]
  exact List.mem_map.mpr ⟨i, position, by
    simp [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' (fits i position)]⟩
private theorem size_beaconCommitteeOf {slot : Slot} {index : CommitteeIndex} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64} {committee : Array ValidatorIndex}
    (cut : beaconCommitteeOf preset slot index perSlot active shuffled = .ok committee) :
    committee.size = active.size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat +
        index.toNat + 1) / (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) -
      active.size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + index.toNat) /
        (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
  simp only [beaconCommitteeOf, bind_ok_iff, liftArith, mapError_ok_iff,
    Base.Uint64.mulChecked_ok_iff, Base.Uint64.addChecked_ok_iff] at cut
  obtain ⟨position, ⟨product, ⟨_, productEq⟩, _, positionEq⟩,
    count, ⟨_, countEq⟩, committeeOk⟩ := cut
  rw [(size_of_shuffledCommittee committeeOk).2, positionEq, productEq, countEq]

/-- The committees of a slot, one after the other, cut the range of their positions. -/
private theorem size_foldlM_committees {slot : Slot} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64} (m : Nat)
    (le : m ≤ perSlot.toNat) {members : Array ValidatorIndex}
    (folded : (List.range m).foldlM (fun members index => do
      return members ++ (← beaconCommitteeOf preset slot index.toUInt64 perSlot active shuffled))
      #[] = .ok members) :
    members.size = active.size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + m) /
        (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) -
      active.size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat) /
        (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
  induction m generalizing members with
  | zero =>
    rw [List.range_zero, List.foldlM_nil] at folded
    obtain rfl := Except.ok.inj folded
    simp
  | succ m ih =>
    rw [List.range_succ, List.foldlM_append] at folded
    simp only [List.foldlM_cons, List.foldlM_nil, bind_ok_iff, pure, Except.pure] at folded
    obtain ⟨before, beforeOk, committee, ⟨cut, cutOk, joined⟩, same⟩ := folded
    obtain rfl := Except.ok.inj joined
    obtain rfl := Except.ok.inj same
    have lt : m < 2 ^ 64 := Nat.lt_trans (Nat.lt_of_succ_le le) perSlot.toNat_lt
    have mNat : (m.toUInt64).toNat = m := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' lt]
    have firstSize := ih (Nat.le_of_succ_le le) beforeOk
    have cutSize := size_beaconCommitteeOf cutOk
    rw [mNat] at cutSize
    rw [Array.size_append, firstSize, cutSize, ← Nat.add_assoc]
    have mono1 : active.size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat) /
        (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) ≤ active.size *
        ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + m) /
        (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    have mono2 : active.size * ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + m) /
        (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) ≤ active.size *
        ((slot % preset.SLOTS_PER_EPOCH).toNat * perSlot.toNat + m + 1) /
        (perSlot.toNat * preset.SLOTS_PER_EPOCH.toNat) :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
    omega
private theorem foldlM_committees_ok {slot : Slot} {perSlot : UInt64}
    {active : Array ValidatorIndex} {shuffled : Array UInt64} (m : Nat)
    (each : ∀ i < m, ∃ committee,
      beaconCommitteeOf preset slot i.toUInt64 perSlot active shuffled = .ok committee) :
    ∃ members, (List.range m).foldlM (fun members index => do
      return members ++ (← beaconCommitteeOf preset slot index.toUInt64 perSlot active shuffled))
      #[] = .ok members := by
  induction m with
  | zero => exact ⟨#[], rfl⟩
  | succ m ih =>
    obtain ⟨before, beforeOk⟩ := ih fun i lt => each i (Nat.lt_succ_of_lt lt)
    obtain ⟨committee, cutOk⟩ := each m (Nat.lt_succ_self m)
    refine ⟨before ++ committee, ?_⟩
    rw [List.range_succ, List.foldlM_append, beforeOk]
    simp only [List.foldlM_cons, List.foldlM_nil, bind, Except.bind, cutOk, pure, Except.pure]
private theorem size_slotCommitteeMembers_pos {state : BeaconState preset fork} {slot : Slot}
    {members : Array ValidatorIndex} (perEpoch : preset.SLOTS_PER_EPOCH ≠ 0)
    (enough : preset.SLOTS_PER_EPOCH.toNat ≤
      (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length)
    (found : slotCommitteeMembers state slot = .ok members) : 0 < members.size := by
  have perSlotPos := UInt64.le_iff_toNat_le.mp
    (one_le_getCommitteeCountPerSlot state (computeEpochAtSlot preset slot))
  have epochPos : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    refine Nat.pos_of_ne_zero fun zero => perEpoch ?_
    exact UInt64.toNat_inj.mp zero
  have one : (1 : UInt64).toNat = 1 := rfl
  unfold slotCommitteeMembers at found
  simp only [bind_ok_iff] at found
  obtain ⟨⟨active, shuffled⟩, shuffleOk, folded⟩ := found
  obtain ⟨_, _, _, rfl⟩ := attesterShuffle_ok shuffleOk
  obtain ⟨perSlot, perSlotOk, folded⟩ := folded
  obtain rfl := getCommitteeCountPerSlotChecked_ok perSlotOk
  unfold slotCommitteeMembersOf at folded
  have total := size_foldlM_committees _ (Nat.le_refl _) folded
  simp only [List.size_toArray] at total
  rw [UInt64.toNat_mod] at total
  -- With `n >= P` attesters and `p` committees a slot, slot `k` has `n (k + 1) / P - n k / P > 0`.
  generalize (getCommitteeCountPerSlot state (computeEpochAtSlot preset slot)).toNat = p at *
  generalize (getActiveValidatorIndices state (computeEpochAtSlot preset slot)).length = n at *
  generalize UInt64.toNat slot % UInt64.toNat preset.SLOTS_PER_EPOCH = k at *
  generalize UInt64.toNat preset.SLOTS_PER_EPOCH = e at *
  have pPos : 0 < p := by omega
  have first : n * (k * p + p) = p * (n * (k + 1)) := by grind
  have second : n * (k * p) = p * (n * k) := by grind
  rw [first, second, Nat.mul_div_mul_left _ _ pPos, Nat.mul_div_mul_left _ _ pPos] at total
  have split : n * k / e + n / e ≤ n * (k + 1) / e := by
    refine (Nat.le_div_iff_mul_le epochPos).mpr ?_
    have h1 := Nat.div_mul_le_self (n * k) e
    have h2 := Nat.div_mul_le_self n e
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]
    omega
  have atLeast : 0 < n / e := Nat.div_pos enough epochPos
  omega

private theorem members (preset : Preset) (config : Config) :
  ∀ s t : BeaconState preset .pq, upgradeAttestingSets config s = .ok t →
    (s.attestingSets = fun _ => Vector.replicate _ default) →
    Izar1880PresetFacts preset config → Ready t → t.validators.data.size ≤ 2 ^ 40 →
    t.validators.data.size * (preset.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64 →
    (getCurrentEpoch t).toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 →
    ∀ l, ∀ i ≤ preset.MIN_SEED_LOOKAHEAD.toNat, ∀ slot,
      computeEpochAtSlot preset slot = getCurrentEpoch t + i.toUInt64 →
      ∃ xs, slotCommitteeMembers { t with proposerLookahead := fun _ => l } slot = .ok xs ∧
        xs.size ≠ 0 := by
  intro s t sets empty p ready few room seed l i hi slot epoch
  have form := upgradeAttestingSets_attestingSetsWellFormed sets (fun _ => by rw [empty])
  have eq := upgradeAttestingSets_frame sets
  have clock : getCurrentEpoch t = getCurrentEpoch s := by rw [eq]; rfl
  have registry : t.validators = s.validators := by rw [eq]
  have one : i ≤ 1 := by rw [p.one] at hi; exact hi
  obtain ⟨set, core, candidates, read, listed, drawn⟩ :=
    getAttestingSet_upgradeAttestingSets p.three sets one
  rw [← clock, ← epoch] at read listed
  have bound := (computeAttestingSet_members_length drawn (getAttestingCandidates_spec listed).1).2
  obtain ⟨indices, distinct, enough, each⟩ := ready i hi
  have inside : ∀ j ∈ indices, j ∈ candidates.map UInt64.toNat := by
    intro j hj
    obtain ⟨v, found, clean, active⟩ := each j hj
    rw [registry] at found
    rw [← epoch] at active
    exact mem_toNat_getAttestingCandidates listed found active clean
  have counted : indices.length ≤ candidates.length := by
    simpa using (distinct.subperm inside).length_le
  have big : preset.SLOTS_PER_EPOCH.toNat ≤
      (getActiveValidatorIndices t (computeEpochAtSlot preset slot)).length := by
    unfold getActiveValidatorIndices
    rw [dite_eq_left (show Fork.pq ≤ Fork.pq by decide), read]
    dsimp only
    have := p.orbit
    omega
  have fits : (computeEpochAtSlot preset slot).toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 := by
    rw [epoch, toNat_add_of_lt (by rw [toNat_toUInt64 (by omega)]; omega),
      toNat_toUInt64 (by omega)]
    omega
  have held : AttestingSetHeld t (computeEpochAtSlot preset slot) := fun _ => ⟨set, read⟩
  obtain ⟨countFits, activeFits⟩ := committeeCount_fits (state := t)
    (computeEpochAtSlot preset slot) form.nodup form.inRange room
  obtain ⟨shuffled, shuffleOk⟩ := attesterShuffle_ok_of_le fits p.lookahead few p.rounds
    form.nodup form.inRange held
  obtain ⟨members, membersOk⟩ : ∃ members, slotCommitteeMembersOf preset slot
      (getCommitteeCountPerSlot t (computeEpochAtSlot preset slot))
      (getActiveValidatorIndices t (computeEpochAtSlot preset slot)).toArray shuffled =
        .ok members := by
    unfold slotCommitteeMembersOf
    refine foldlM_committees_ok _ fun j lt => beaconCommitteeOf_ok_of_lt
      (Nat.lt_of_lt_of_le (by decide) p.slots) countFits
      (by rw [List.size_toArray]; exact activeFits) (toUInt64_lt_of_lt lt)
      (inBounds_of_attesterShuffle shuffleOk)
  have found : slotCommitteeMembers t slot = .ok members := by
    unfold slotCommitteeMembers
    simp only [shuffleOk, getCommitteeCountPerSlotChecked_of_attesterShuffle shuffleOk, bind,
      Except.bind]
    exact membersOk
  have nz : preset.SLOTS_PER_EPOCH ≠ 0 := fun h => by have := p.slots; simp [h] at this
  exact ⟨members, found, Nat.ne_of_gt (size_slotCommitteeMembers_pos nz big found)⟩

private theorem window_ok
    -- The run facts of `pre` and the facts of the preset and configuration hold.
    (facts : Izar1880RunFacts config pre) (p : Izar1880PresetFacts preset config)
    -- The random selections of the upgrade finish.
    (draws : IzarPqUpgradeDrawsEnd config pre) {s t : BeaconState preset .pq}
    -- The state `t` is the one before the draws, and drawing the attesting sets of `s` gives it.
    (made : beforeDraws config pre = .ok t) (sets : upgradeAttestingSets config s = .ok t)
    -- The attesting sets of `s` are empty.
    (empty : s.attestingSets = fun _ => Vector.replicate _ default)
    -- The state `t` is in the epoch of `pre`.
    (epoch : getCurrentEpoch t = getCurrentEpoch pre)
    -- The registry of `t` is at most the old one plus the pending deposits, and `t` is ready.
    (size : t.validators.data.size ≤
      pre.validators.data.size + (pre.pendingDeposits (by decide)).data.size) (ready : Ready t)
    -- Initializing the proposer lookahead of `t` gives `l`.
    {l} (look : initializeProposerLookahead t = .ok l) :
    -- Initializing the window of the payload timeliness committee then succeeds.
    ∃ window, initializePtcWindow { t with proposerLookahead := fun _ => l } = .ok window := by
  let u := { t with proposerLookahead := fun _ => l }
  have current : getCurrentEpoch u = getCurrentEpoch pre := epoch
  change ∃ window, initializePtcWindow u = .ok window
  unfold initializePtcWindow
  dsimp only
  rw [current]
  simp only [map_ok_iff]
  rw [exists_comm]
  simp only [exists_and_left, exists_eq', and_true]
  apply range_ok
  intro q hq
  split
  · exact ⟨_, rfl⟩
  rename_i later
  let n := preset.SLOTS_PER_EPOCH.toNat
  let k := q - n
  let i := k / n
  have pos : 0 < n := Nat.lt_of_lt_of_le (by decide) p.slots
  have inside : i < preset.MIN_SEED_LOOKAHEAD.toNat + 1 := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.add_mul, Nat.one_mul]
    rw [Nat.add_mul, Nat.two_mul] at hq
    unfold k n
    omega
  have hi := Nat.le_of_lt_succ inside
  obtain ⟨add, -, room⟩ := epoch_ok facts p hi
  obtain ⟨start, slot, mul, sum, atEpoch⟩ := slot_ok facts p hi (Nat.mod_lt k pos)
  have slotRead : ptcWindowSlot preset (getCurrentEpoch pre) k = .ok slot := by
    unfold ptcWindowSlot
    exact mapError_ok_iff.mpr (bind_ok_iff.mpr ⟨_, add, bind_ok_iff.mpr ⟨_, mul, sum⟩⟩)
  obtain ⟨seed, seeded⟩ := seed_ok p u DOMAIN_PTC_ATTESTER room
  obtain ⟨xs, read, ne⟩ := members preset config s t sets empty p ready
    (Nat.le_trans size facts.few) (Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ size)) facts.committees)
    (by rw [epoch]; exact facts.seed) l i hi slot (by rw [epoch]; exact atEpoch)
  obtain ⟨c, selected⟩ := (draws t made i hi).2 l look seed seeded slot atEpoch xs read ne
  change slotCommitteeMembers u slot = .ok xs at read
  unfold slotCommitteeMembers at read
  rw [atEpoch] at read
  obtain ⟨⟨active, shuffled⟩, shuffle, rest⟩ := bind_ok_iff.mp read
  obtain ⟨perSlot, count, cut⟩ := bind_ok_iff.mp rest
  refine ⟨c, bind_ok_iff.mpr ⟨slot, slotRead, ?_⟩⟩
  have idx : (Array.range (preset.MIN_SEED_LOOKAHEAD.toNat + 1))[i]? = some i := by
    simp [inside]
  rw [Array.getElem?_map, idx]
  simp only [Option.map_some, seeded, count, shuffle, bind, Except.bind,
    pure, Except.pure, computePtcOf, cut]
  exact selected

end IzarUpgrade

/-- The direct upgrade succeeds with enough registered validators when the weighted draws end. -/
theorem upgradeToIzar1880_ok
    (facts : Izar1880RunFacts config pre) (p : Izar1880PresetFacts preset config)
    (enough : EnoughRegistered config pre) (draws : IzarPqUpgradeDrawsEnd config pre) :
    ∃ post, upgradeToIzar1880 config pre = .ok post := by
  obtain ⟨s, t, made, written, empty, slot, size, ready⟩ := beforeDraws_ok facts p enough
  have epoch : getCurrentEpoch t = getCurrentEpoch pre := by simp [getCurrentEpoch, slot]
  obtain ⟨l, look⟩ := proposers_ok facts p draws made epoch (Nat.le_trans size facts.few) ready
  obtain ⟨window, drawn⟩ := window_ok facts p draws made written empty epoch size ready look
  have eq : upgradeToIzar1880 config pre = (do
      let a ← beforeDraws config pre
      let lookahead ← liftAccessor (initializeProposerLookahead a)
      let b := { a with proposerLookahead := fun _ => lookahead }
      let w ← liftAccessor (redrawUpgradePtcWindow b (by decide))
      return { b with ptcWindow := fun _ => w }) := by
    simp only [upgradeToIzar1880, beforeDraws, bind_assoc]
  rw [eq]
  simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, redrawUpgradePtcWindow]
  exact ⟨_, t, made, l, look, _, ⟨window, drawn, rfl⟩, rfl⟩

end EthLib.Consensus
