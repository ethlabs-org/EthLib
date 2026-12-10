module

public import EthLib.Consensus.Proofs.Transition.Committees
public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Totality.Upgrades
public import EthLib.Consensus.Proofs.Transition.UpgradePqTotality
public import EthLib.Consensus.Proofs.Transition.UpgradeMergeTotal
public import EthLib.Consensus.Proofs.Transition.UpgradePqRestart
import Std.Data.TreeSet.Lemmas

/-!
# Proofs: each upgrade to the next fork succeeds under its conditions

The upgrade from each fork to the next has a totality theorem under its own conditions.

The upgrades due at a slot then succeed when a property of states holds at the start.

Before Altair, a run of slots that ends two epochs later clears the pending attestations.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Each index that a fold of insertions holds is in the start or is the key of an item. -/
private theorem mem_foldl_insert {α : Type} (key : α → Nat) :
    ∀ (items : List α) (start : Std.TreeSet Nat) (k : Nat),
      k ∈ items.foldl (fun (s : Std.TreeSet Nat) x => s.insert (key x)) start →
        k ∈ start ∨ ∃ x ∈ items, key x = k
  | [], _, _, member => .inl member
  | x :: rest, start, k, member => by
    rcases mem_foldl_insert key rest (start.insert (key x)) k member with old | ⟨y, inRest, rfl⟩
    · rcases Std.TreeSet.mem_insert.mp old with same | old
      · exact .inr ⟨x, List.mem_cons_self, Std.LawfulEqCmp.eq_of_compare same⟩
      · exact .inl old
    · exact .inr ⟨y, List.mem_cons_of_mem _ inRest, rfl⟩

/-- A loop that yields at every element of a list ends with no error. -/
private theorem forIn_yield_ok {ε : Type} {xs : List Nat} {p : Nat → Prop} [DecidablePred p]
    {e : Nat → ε} (all : ∀ x ∈ xs, p x) :
    (forIn xs PUnit.unit fun x _ =>
      if p x then (pure (ForInStep.yield PUnit.unit) : Except ε _)
      else do throw (e x); pure (ForInStep.yield PUnit.unit)) = .ok PUnit.unit := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.forIn_cons, all x List.mem_cons_self, ↓reduceIte]
    exact ih fun y member => all y (List.mem_cons_of_mem _ member)

/-- The attester records of the PQ upgrade are computed when each registration names a validator.
-/
theorem computeAttesterRecords_exists_ok {maxActive : UInt64} {pre : BeaconState preset .hegota}
    (registered : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat < pre.validators.data.size) :
    ∃ records, computeAttesterRecords maxActive pre = .ok records := by
  have inside : ∀ index ∈ (pqRegisteredIndices pre).toList, index < pre.validators.data.size := by
    intro index member
    have held := Std.TreeSet.mem_toList.mp member
    unfold pqRegisteredIndices at held
    rw [← Array.foldl_toList] at held
    rcases mem_foldl_insert (fun r : ValidatorPQRegistration => r.validatorIndex.toNat) _ ∅ index
      held with empty | ⟨r, listed, rfl⟩
    · simp at empty
    · exact registered r (Array.mem_toList_iff.mp listed)
  unfold computeAttesterRecords
  simp only [Std.TreeSet.forIn_eq_forIn_toList]
  rw [forIn_yield_ok inside]
  exact ⟨_, rfl⟩

/-- The upgrade from Heze to PQ succeeds under its conditions.

The forced exits add the unregistered delay to the current epoch.

Every registration names a validator of the registry.

The PQ payload committee is at most the one before.

The proposers of the upgrade epoch and of the lookahead are drawable on the upgraded registry. -/
theorem upgradeToPqMerged_exists_ok {pre : BeaconState preset .hegota}
    (delayRoom : (getCurrentEpoch pre).toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    (registered : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat < pre.validators.data.size)
    (ptc : preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat)
    (seedRoom : (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slotRoom : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (drawable : ∀ delay out, computeValidators delay pre = .ok out →
      ∀ post : BeaconState preset .pq, post.validators.data = out →
        post.randaoMixes.elements = pre.randaoMixes.elements →
        (post.validatorPqRegistrations (by decide)).data =
          (pre.validatorPqRegistrations (by decide)).data →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64)) :
    ∃ post, upgradeToPqMerged config pre = .ok post := by
  obtain ⟨out, outOk⟩ := computeValidators_exists_ok_of_lt (delay :=
    config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) delayRoom
  obtain ⟨records, recordsOk⟩ :=
    computeAttesterRecords_exists_ok (maxActive := config.MAX_ACTIVE_VALIDATORS) registered
  unfold upgradeToPqMerged
  simp only [outOk, recordsOk, bind, Except.bind, ptc, ↓reduceDIte, pure, Except.pure]
  -- The lookahead is drawn on the upgraded state.
  --
  -- That state keeps the slot, the mixes and the registrations.
  have drawn : ∀ post : BeaconState preset .pq, post.slot = pre.slot →
      post.validators.data = out → post.randaoMixes.elements = pre.randaoMixes.elements →
      (post.validatorPqRegistrations (by decide)).data =
        (pre.validatorPqRegistrations (by decide)).data →
      ∃ next, (do
        let l ← liftAccessor (initializeProposerLookahead post)
        return { post with proposerLookahead := fun _ => l } :
        Except TransitionError (BeaconState preset .pq)) = .ok next := by
    intro post slot validators mixes registrations
    have epoch : getCurrentEpoch post = getCurrentEpoch pre := by
      simp only [getCurrentEpoch, slot]
    obtain ⟨l, ok⟩ := initializeProposerLookahead_ok (state := post)
      (by rw [epoch]; exact seedRoom) lookahead (by rw [epoch]; exact slotRoom)
      (by rw [epoch]; exact drawable _ out outOk post validators mixes registrations)
    refine ⟨{ post with proposerLookahead := fun _ => l }, ?_⟩
    simp only [liftAccessor, Except.mapError, ok, bind, Except.bind, pure, Except.pure]
  exact drawn _ rfl rfl rfl rfl

/-- The upgrade to PQ succeeds where the specification does.

The merge succeeds (`mergeConsolidationRegistrations_exists_ok`). The merged upgrade succeeds as
`upgradeToPqMerged_exists_ok` says, with its registry premises read on the merged state; the merge
keeps the slot, so the epoch premises read on `pre`. The restart of the departure queues is
assumed to succeed; on mainnet it cannot fail (PQ-FORK, "The upgrade merges consolidation entries
first and restarts the departure queues"). -/
theorem upgradeToPq_exists_ok {pre : BeaconState preset .hegota}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16)
    (matched : BalancesMatch pre) (room : pre.validators.data.size ≤ 2 ^ 64)
    (inRegistry : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat < pre.validators.data.size)
    (supply : 2 * balanceSum pre < 2 ^ 64)
    (delayRoom : (getCurrentEpoch pre).toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    (ptc : preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat)
    (seedRoom : (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slotRoom : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (drawable : ∀ m, mergeConsolidationRegistrations pre = .ok m →
      ∀ delay out, computeValidators delay m = .ok out →
        ∀ post : BeaconState preset .pq, post.validators.data = out →
          post.randaoMixes.elements = m.randaoMixes.elements →
          (post.validatorPqRegistrations (by decide)).data =
            (m.validatorPqRegistrations (by decide)).data →
          ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
            ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64))
    (restart : ∀ m mid, mergeConsolidationRegistrations pre = .ok m →
      upgradeToPqMerged config m = .ok mid → ∃ post, restartDepartureQueues config mid = .ok post) :
    ∃ post, upgradeToPq config pre = .ok post := by
  obtain ⟨m, mergeOk⟩ := mergeConsolidationRegistrations_exists_ok slots increment stored matched
    room inRegistry supply
  have epoch := mergeConsolidationRegistrations_epoch mergeOk
  -- The merge keeps the registry's size and keeps a subset of the registrations.
  obtain ⟨size, kept, -⟩ := mergeConsolidationRegistrations_keeps mergeOk
  have registered : ∀ r ∈ (m.validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat < m.validators.data.size := by
    intro r member
    rw [kept] at member
    rw [size]
    exact inRegistry r (Array.mem_filter.mp member).1
  obtain ⟨mid, upgraded⟩ := upgradeToPqMerged_exists_ok (pre := m) (by rw [epoch]; exact delayRoom)
    registered ptc (by rw [epoch]; exact seedRoom) lookahead (by rw [epoch]; exact slotRoom)
    (by rw [epoch]; exact drawable m mergeOk)
  obtain ⟨post, restarted⟩ := restart m mid mergeOk upgraded
  refine ⟨post, ?_⟩
  unfold upgradeToPq
  simp only [mergeOk, liftAccessor, Except.mapError, bind, Except.bind, upgraded, restarted]

/-- The upgrade to PQ succeeds without a premise on the restart, for capped effective balances.

The restart needs room for the first exit epoch after the upgrade epoch, a nonzero exit churn
quotient and a total active balance (`restartDepartureQueues_exists_ok`). With every effective balance of
`pre` at most `MAX_EFFECTIVE_BALANCE_PQ`, the merge keeps that bound
(`mergeConsolidationRegistrations_keeps`) and the upgrade keeps each effective balance, so the total
is at most `MAX_ACTIVE_VALIDATORS` records of that bound. On mainnet that product is `2^14`
records of 8,192 ETH, or 8,192 · 10^9 Gwei each: 134,217,728,000,000,000 Gwei, below `2^57`. -/
theorem upgradeToPq_exists_ok_of_capped {pre : BeaconState preset .hegota}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16)
    (matched : BalancesMatch pre) (room : pre.validators.data.size ≤ 2 ^ 64)
    (inRegistry : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat < pre.validators.data.size)
    (supply : 2 * balanceSum pre < 2 ^ 64)
    (delayRoom : (getCurrentEpoch pre).toNat +
      config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < 2 ^ 64)
    (ptc : preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat)
    (seedRoom : (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (slotRoom : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    (drawable : ∀ m, mergeConsolidationRegistrations pre = .ok m →
      ∀ delay out, computeValidators delay m = .ok out →
        ∀ post : BeaconState preset .pq, post.validators.data = out →
          post.randaoMixes.elements = m.randaoMixes.elements →
          (post.validatorPqRegistrations (by decide)).data =
            (m.validatorPqRegistrations (by decide)).data →
          ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
            ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64))
    (capped : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    (totalRoom : config.MAX_ACTIVE_VALIDATORS.toNat * preset.MAX_EFFECTIVE_BALANCE_PQ.toNat <
      2 ^ 64)
    (exitRoom : (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 64)
    (exitQuotient : config.CHURN_LIMIT_QUOTIENT_GLOAS ≠ 0) :
    ∃ post, upgradeToPq config pre = .ok post := by
  refine upgradeToPq_exists_ok slots increment stored matched room inRegistry supply delayRoom ptc
    seedRoom lookahead slotRoom drawable fun m mid mergeOk upgraded => ?_
  obtain ⟨-, -, keepsCap⟩ := mergeConsolidationRegistrations_keeps mergeOk
  have epoch : getCurrentEpoch mid = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, (upgradeToPqMerged_builderFields upgraded).1,
      (mergeConsolidationRegistrations_frame mergeOk).1]
  obtain ⟨midSize, each⟩ := computeValidators_spec (upgradeToPqMerged_validators upgraded)
  apply restartDepartureQueues_exists_ok (by rw [epoch]; exact exitRoom) exitQuotient
  apply getTotalActiveBalance_exists_of_records (cap := preset.MAX_EFFECTIVE_BALANCE_PQ.toNat)
  -- Each validator after the upgrade keeps the effective balance of the merged one.
  · intro w member
    obtain ⟨i, inside, rfl⟩ := Array.getElem_of_mem member
    have before : i < m.validators.data.size := midSize ▸ inside
    rw [(upgradePqValidator_bounds (each i before inside)).2.1]
    exact UInt64.le_iff_toNat_le.mp (keepsCap capped _ (Array.getElem_mem before))
  -- There are at most `MAX_ACTIVE_VALIDATORS` records.
  · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _
      (computeAttesterRecords_spec (upgradeToPqMerged_attesterRecords upgraded)).1) totalRoom

/-- The conditions of `upgradeToPq_exists_ok` on a Heze state.

They are a sufficient route to the success of the upgrade to PQ.

`upgradeNext_exists_ok` takes that success as an open premise (r885). -/
def PqUpgradeTotal (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  preset.SLOTS_PER_EPOCH ≠ 0 ∧ preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0 ∧
    preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16 ∧
    BalancesMatch pre ∧ pre.validators.data.size ≤ 2 ^ 64 ∧
    (∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat < pre.validators.data.size) ∧
    2 * balanceSum pre < 2 ^ 64 ∧
    (getCurrentEpoch pre).toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
      2 ^ 64 ∧
    preset.PTC_SIZE_PQ.toNat ≤ preset.PTC_SIZE.toNat ∧
    (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
      preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
    preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
    ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 ∧
    (∀ m, mergeConsolidationRegistrations pre = .ok m →
      ∀ delay out, computeValidators delay m = .ok out →
        ∀ post : BeaconState preset .pq, post.validators.data = out →
          post.randaoMixes.elements = m.randaoMixes.elements →
          (post.validatorPqRegistrations (by decide)).data =
            (m.validatorPqRegistrations (by decide)).data →
          ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
            ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64)) ∧
    ∀ m mid, mergeConsolidationRegistrations pre = .ok m →
      upgradeToPqMerged config m = .ok mid → ∃ post, restartDepartureQueues config mid = .ok post

/-- Under `PqUpgradeTotal` the upgrade to PQ succeeds. -/
theorem PqUpgradeTotal.upgradeToPq_ok {pre : BeaconState preset .hegota}
    (total : PqUpgradeTotal config pre) : ∃ post, upgradeToPq config pre = .ok post := by
  obtain ⟨slots, increment, stored, matched, room, inRegistry, supply, delayRoom, ptc, seedRoom,
    lookahead, slotRoom, drawable, restart⟩ := total
  exact upgradeToPq_exists_ok slots increment stored matched room inRegistry supply delayRoom ptc
    seedRoom lookahead slotRoom drawable restart

/-- A registered index of a Heze state is the index of one of its registrations. -/
theorem mem_pqRegisteredIndices {pre : BeaconState preset .hegota} {index : Nat}
    (registered : (pqRegisteredIndices pre).contains index = true) :
    ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data, r.validatorIndex.toNat = index := by
  have held := Std.TreeSet.contains_iff_mem.mp registered
  unfold pqRegisteredIndices at held
  rw [← Array.foldl_toList] at held
  rcases mem_foldl_insert (fun r : ValidatorPQRegistration => r.validatorIndex.toNat) _ ∅ index
    held with empty | ⟨r, listed, rfl⟩
  · simp at empty
  · exact ⟨r, Array.mem_toList_iff.mp listed, rfl⟩

/-- The registered branch of PQ `compute_validators`, at spec 488ade24c.

It is a registered validator as the upgrade leaves it.

It is active from the upgrade if its eligibility epoch is finalized (fork.md:112-117).

Otherwise it keeps its epochs.

The lookahead of the upgrade draws from these validators (fork.md:248-253).

`computeValidators` applies it through `upgradePqValidator`.

`computeValidators_registered` shows that the two agree.
-/
def computeRegisteredValidator (pre : BeaconState preset .hegota) (v : Validator) : Validator :=
  if v.activationEligibilityEpoch ≤ pre.finalizedCheckpoint.epoch then
    { v with activationEpoch := min v.activationEpoch (getCurrentEpoch pre) }
  else v

/-- The upgrade to PQ leaves a registered validator as `computeRegisteredValidator` gives it. -/
theorem computeValidators_registered {delay : Epoch} {pre : BeaconState preset .hegota}
    {out : Array Validator} (ok : computeValidators delay pre = .ok out) {i : Nat} {v : Validator}
    (found : pre.validators.data[i]? = some v)
    (registered : (pqRegisteredIndices pre).contains i = true) :
    out[i]? = some (computeRegisteredValidator pre v) := by
  obtain ⟨size, each⟩ := computeValidators_spec ok
  obtain ⟨hi, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  have ho : i < out.size := size ▸ hi
  have same := upgradePqValidator_eq (each i hi ho)
  simp only [registered, ↓reduceIte] at same
  rw [Array.getElem?_eq_getElem ho, same]
  rfl

/-- PQ liveness at the upgrade: a registered, unslashed validator is active after the upgrade.

It is active, as the upgrade leaves it, in each epoch that the upgrade draws proposers for.

The upgrade draws the epochs from its own to `MIN_SEED_LOOKAHEAD` after it.

PQ fork.md:79 at spec 488ade24c requires it.

"The upgrade needs at least one registered validator, as every later epoch does." -/
def PqUpgradeReady (pre : BeaconState preset .hegota) : Prop :=
  ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat, ∃ (i : Nat) (v : Validator),
    pre.validators.data[i]? = some v ∧ (pqRegisteredIndices pre).contains i = true ∧
      v.slashed = false ∧
      isActiveValidator (computeRegisteredValidator pre v)
        (getCurrentEpoch pre + offset.toUInt64) = true

/-- The conditions under which the upgrade from the fork of a state to the next fork succeeds.

They are those of the totality theorem of that upgrade.

A fork with no next fork, such as PQ, is never ready. -/
def UpgradeReady (forked : ForkedBeaconState preset) : Prop :=
  match forked with
  | ⟨.phase0, pre⟩ =>
    (getCurrentEpoch pre).toNat + 1 + preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
      preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
      preset.SYNC_COMMITTEE_SIZE ≠ 0 ∧ SyncDrawable pre ∧
      ∀ attestation ∈ (pre.previousEpochAttestations (by decide)).data.toList,
        (∃ flags, getAttestationParticipationFlagIndices pre attestation.data
            attestation.inclusionDelay pre.latestBlockHeader.slot = .ok flags) ∧
          ∃ attesters, getPendingAttestingIndices pre attestation = .ok attesters
  | ⟨.altair, _⟩ => True
  | ⟨.bellatrix, _⟩ => True
  | ⟨.shapella, _⟩ => True
  | ⟨.dencun, pre⟩ =>
    BalancesMatch pre ∧ effectiveBalanceSum pre < 2 ^ 64 ∧
      (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat + 1 < 2 ^ 64 ∧
      2 * pre.validators.data.size ≤ preset.PENDING_DEPOSITS_LIMIT.toNat
  | ⟨.pectra, pre⟩ =>
    (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
      preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
      ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 ∧
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        ProposersDrawable pre (getCurrentEpoch pre + offset.toUInt64)
  | ⟨.fusaka, pre⟩ =>
    (getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat +
        preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat < 2 ^ 64 ∧
      preset.MIN_SEED_LOOKAHEAD.toNat < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat ∧
      ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
        preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64 ∧
      preset.SLOTS_PER_EPOCH ≠ 0 ∧
      (∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        PtcDrawable pre (getCurrentEpoch pre + offset.toUInt64)) ∧
      pendingAmount (pre.pendingDeposits (by decide)).data.toList < 2 ^ 64
  | ⟨.glamsterdam, _⟩ => True
  -- The upgrade to PQ is taken as a premise of `upgradeNext_exists_ok`, open on runs (r885).
  --
  -- `PqUpgradeTotal` is a sufficient route to it.
  | ⟨.hegota, _⟩ => True
  | _ => False

/-- The upgrade to the next fork succeeds under the conditions of that upgrade. -/
theorem upgradeNext_exists_ok {forked : ForkedBeaconState preset}
    -- The upgrade to Electra divides by the churn quotient.
    (quotient : forked.fork = .dencun → config.CHURN_LIMIT_QUOTIENT ≠ 0)
    -- The upgrade to PQ succeeds, an open premise (r885); `PqUpgradeTotal` is a sufficient route.
    (pqOk : ∀ pre : BeaconState preset .hegota, forked = ⟨.hegota, pre⟩ →
      ∃ post, upgradeToPq config pre = .ok post)
    (ready : UpgradeReady forked) : ∃ next, upgradeNext config checks forked = .ok next := by
  obtain ⟨fork, pre⟩ := forked
  cases fork with
  | phase0 =>
    obtain ⟨room, look, members, drawable, translated⟩ := ready
    obtain ⟨post, ok⟩ := upgradeToAltair_exists_ok (config := config) room look members
      drawable translated
    exact ⟨⟨⟨.altair, post⟩, (by decide : Fork.phase0 < .altair)⟩, by simp [upgradeNext, ok]⟩
  -- The upgrades to Bellatrix, Capella and Deneb only carry fields, so they never fail.
  | altair => exact ⟨_, rfl⟩
  | bellatrix => exact ⟨_, rfl⟩
  | shapella => exact ⟨_, rfl⟩
  | dencun =>
    obtain ⟨matched, summed, room, queue⟩ := ready
    obtain ⟨post, ok⟩ := upgradeToElectra_exists_ok (config := config) (quotient rfl) matched summed
      room queue
    exact ⟨⟨⟨.pectra, post⟩, (by decide : Fork.dencun < .pectra)⟩, by simp [upgradeNext, ok]⟩
  | pectra =>
    obtain ⟨seedRoom, look, slotRoom, drawable⟩ := ready
    obtain ⟨post, ok⟩ := upgradeToFulu_ok (config := config) seedRoom look slotRoom drawable
    exact ⟨⟨⟨.fusaka, post⟩, (by decide : Fork.pectra < .fusaka)⟩, by simp [upgradeNext, ok]⟩
  | fusaka =>
    obtain ⟨seedRoom, look, slotRoom, perEpoch, drawable, funded⟩ := ready
    obtain ⟨post, ok⟩ := upgradeToGloas_ok (config := config) (checks := checks) seedRoom
      look slotRoom perEpoch drawable funded
    exact ⟨⟨⟨.glamsterdam, post⟩, (by decide : Fork.fusaka < .glamsterdam)⟩,
      by simp [upgradeNext, ok]⟩
  -- The upgrade to Heze always succeeds.
  | glamsterdam =>
    have ok : upgradeToHeze config pre = .ok (upgradeHezeFields config pre) :=
      upgradeToHeze_ok_iff.mpr rfl
    exact ⟨⟨⟨.hegota, upgradeHezeFields config pre⟩, (by decide : Fork.glamsterdam < .hegota)⟩,
      by simp [upgradeNext, ok]⟩
  | hegota =>
    obtain ⟨post, ok⟩ := pqOk pre rfl
    exact ⟨⟨⟨.pq, post⟩, (by decide : Fork.hegota < .pq)⟩, by simp [upgradeNext, ok]⟩
  | _ => exact ready.elim

/-- The upgrades due at a slot succeed, and keep a property, when each due upgrade does.

The property must hold at the start.

From each state with the property at which an upgrade is due, that upgrade must succeed.

The state it returns must have the property too. -/
theorem processUpgrades_exists_ok {property : ForkedBeaconState preset → Prop}
    {forked : ForkedBeaconState preset} (holds : property forked)
    (step : ∀ reached, property reached → upgradeDue config reached = true →
      ∃ next, upgradeNext config checks reached = .ok next ∧ property next.val) :
    ∃ after, processUpgrades config checks forked = .ok after ∧ property after := by
  fun_induction processUpgrades config checks forked with
  | case1 forked due more =>
    obtain ⟨next, nextOk, nextHolds⟩ := step forked holds due
    obtain ⟨after, afterOk, afterHolds⟩ := more next nextHolds
    refine ⟨after, ?_, afterHolds⟩
    rw [nextOk]
    exact afterOk
  | case2 forked notDue =>
    exact ⟨forked, rfl, holds⟩

/-- Before Altair, one slot keeps or rotates the two lists of pending attestations.

Inside an epoch it keeps both lists.

At an epoch boundary the current list becomes the previous one, and the current list is emptied. -/
theorem advanceSlot_pending {fork : Fork} {state after : BeaconState preset fork}
    (before : fork < .altair) (computed : advanceSlot config checks state = .ok after) :
    ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat ∧
      after.previousEpochAttestations before = state.previousEpochAttestations before ∧
      after.currentEpochAttestations before = state.currentEpochAttestations before) ∨
    ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1 ∧
      after.previousEpochAttestations before = state.currentEpochAttestations before ∧
      (after.currentEpochAttestations before).data = #[]) := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have stateEpoch := getCurrentEpoch_toNat state
  have afterEpoch := getCurrentEpoch_toNat run.result
  dsimp only at afterEpoch
  obtain ⟨boundary, epochedOk⟩ | ⟨inside, kept⟩ := epochIfLast_cases run.epochedOk
  · obtain ⟨rotated, emptied⟩ := processEpoch_pendingRotation before epochedOk
    refine Or.inr ⟨?_, ?_, emptied⟩
    · rw [afterEpoch, stateEpoch]
      exact nextSlot_epoch_of_boundary run.next_toNat boundary
    · show run.epoched.previousEpochAttestations before = _
      rw [rotated, cachedEq]
  · refine Or.inl ⟨?_, ?_, ?_⟩
    · rw [afterEpoch, stateEpoch]
      exact nextSlot_epoch_of_inside run.next_toNat inside
    · show run.epoched.previousEpochAttestations before = _
      rw [kept, cachedEq]
    · show run.epoched.currentEpochAttestations before = _
      rw [kept, cachedEq]

/-- Before Altair, a run of slots acts on the two lists of pending attestations by its epoch gap.

Within one epoch it keeps both lists.

One epoch later it has rotated them once.

Two or more epochs later both lists are empty. -/
private theorem advanceSlots_pending {fork : Fork} (before : fork < .altair) :
    ∀ (count : Nat) {state after : BeaconState preset fork},
      advanceSlots config checks count state = .ok after →
      ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat →
        after.previousEpochAttestations before = state.previousEpochAttestations before ∧
        after.currentEpochAttestations before = state.currentEpochAttestations before) ∧
      ((getCurrentEpoch after).toNat = (getCurrentEpoch state).toNat + 1 →
        after.previousEpochAttestations before = state.currentEpochAttestations before ∧
        (after.currentEpochAttestations before).data = #[]) ∧
      ((getCurrentEpoch state).toNat + 2 ≤ (getCurrentEpoch after).toNat →
        (after.previousEpochAttestations before).data = #[] ∧
        (after.currentEpochAttestations before).data = #[])
  | 0, state, after, computed => by
    simp only [advanceSlots, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => by omega, fun h => by omega⟩
  | count + 1, state, after, computed => by
    simp only [advanceSlots, bind_ok_iff] at computed
    obtain ⟨mid, midOk, rest⟩ := computed
    obtain ⟨zero, one, two⟩ := advanceSlots_pending before count rest
    have mono : (getCurrentEpoch mid).toNat ≤ (getCurrentEpoch after).toNat := by
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, advanceSlots_slot count rest]
      exact Nat.div_le_div_right (by omega)
    rcases advanceSlot_pending before midOk with ⟨same, prev, cur⟩ | ⟨step, prev, cur⟩
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b⟩ := zero (by omega)
        exact ⟨a.trans prev, b.trans cur⟩
      · obtain ⟨a, b⟩ := one (by omega)
        exact ⟨a.trans cur, b⟩
      · exact two (by omega)
    · refine ⟨fun h => by omega, fun h => ?_, fun h => ?_⟩
      · obtain ⟨a, b⟩ := zero (by omega)
        exact ⟨a.trans prev, by rw [b]; exact cur⟩
      · by_cases h1 : (getCurrentEpoch after).toNat = (getCurrentEpoch mid).toNat + 1
        · obtain ⟨a, b⟩ := one h1
          exact ⟨by rw [a, cur], b⟩
        · exact two (by omega)

/-- Before Altair, a run of slots clears the pending attestations two epochs later.

The epoch at the end must be at least two more than the epoch at the start.

Both the list of the previous epoch and the list of the current epoch are then empty.

The upgrade to Altair then has none to translate. -/
theorem advanceSlots_pendingAttestations_empty {fork : Fork} {state after : BeaconState preset fork}
    (before : fork < .altair) {count : Nat}
    (computed : advanceSlots config checks count state = .ok after)
    (later : (getCurrentEpoch state).toNat + 2 ≤ (getCurrentEpoch after).toNat) :
    (after.previousEpochAttestations before).data = #[] ∧
      (after.currentEpochAttestations before).data = #[] :=
  -- One epoch moves the list of the current epoch to the previous one, and starts an empty list.
  --
  -- So two epochs later both lists are empty.
  (advanceSlots_pending before count computed).2.2 later

end EthLib.Consensus
