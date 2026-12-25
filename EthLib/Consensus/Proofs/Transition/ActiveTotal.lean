module

public import EthLib.Consensus.Proofs.Transition.AttestingKept
public import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.PendingDepositActivity
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.EpochUpdates

/-!
# Proofs: from PQ, the stages before the effective-balance updates keep the total active balance

From PQ the total active balance sums the effective balances of the attesting set.

That set is the current epoch's, read with `getAttestingSet`.

No stage before the effective-balance updates writes an attesting set.

The attesting set update comes later (`setsKept_epochStage`).

Each such stage keeps the slot and the effective balance of every validator already in the registry.

Across these stages the registry only grows.

The pending deposits may append validators.

The pending consolidations move ordinary balances and consume queue entries.

They keep effective balances (ring mirror, spec 0272625d3).

So the total is kept.

Before the pending deposits the registry keeps its size, so both totals fail or succeed alike.

A trace that reaches the deposits passed the slashings, whose checked read of the total succeeded.

So every member of the current set is in the registry before any deposit.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- Take the total balance of a list of indices, in the registry of the first state.

It is the same in a second state that keeps the registry and each of their effective balances. -/
private theorem getTotalBalance_eq_of_kept {s t : BeaconState preset fork}
    {indices : List ValidatorIndex}
    (inRange : ∀ i ∈ indices, i.toNat < s.validators.data.size)
    (grows : s.validators.data.size ≤ t.validators.data.size)
    (effective : ∀ i ∈ indices, balanceAt t i.toNat = balanceAt s i.toNat) :
    getTotalBalance t indices = getTotalBalance s indices := by
  classical
  have noneT : indices.find? (t.validators.data.size ≤ ·.toNat) = none := by
    apply List.find?_eq_none.mpr
    intro i member
    have := inRange i member
    simp only [decide_eq_true_eq]
    omega
  have noneS : indices.find? (s.validators.data.size ≤ ·.toNat) = none := by
    apply List.find?_eq_none.mpr
    intro i member
    have := inRange i member
    simp only [decide_eq_true_eq]
    omega
  have sum : stake (fun i => balanceAt t i.toNat) indices.toFinset =
      stake (fun i => balanceAt s i.toNat) indices.toFinset :=
    Finset.sum_congr rfl fun i member => effective i (List.mem_toFinset.mp member)
  simp only [getTotalBalance, noneT, noneS, sumMarked_markIndices_eq_stake, sum]

/-- Take two states at the same slot with the same read of the current attesting set.

Suppose each member is in the registry of the first state, and the registry grows.

Suppose also that each member keeps its effective balance.

Then, from PQ, the two states have the same total. -/
theorem getTotalActiveBalance_eq_of_attesting (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (slot : t.slot = s.slot)
    (sets : getAttestingSet t pq (getCurrentEpoch s) = getAttestingSet s pq (getCurrentEpoch s))
    (inRange : ∀ attestingSet, getAttestingSet s pq (getCurrentEpoch s) = .ok attestingSet →
      ∀ i ∈ attestingSet.members, i.toNat < s.validators.data.size)
    (grows : s.validators.data.size ≤ t.validators.data.size)
    (effective : ∀ attestingSet, getAttestingSet s pq (getCurrentEpoch s) = .ok attestingSet →
      ∀ i ∈ attestingSet.members, balanceAt t i.toNat = balanceAt s i.toNat) :
    getTotalActiveBalance t = getTotalActiveBalance s := by
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  unfold getTotalActiveBalance getActiveValidatorIndicesChecked
  simp only [pq, dite_true, epoch, sets]
  cases read : getAttestingSet s pq (getCurrentEpoch s) with
  | error => simp only [bind, Except.bind]
  | ok attestingSet =>
    simp only [bind, Except.bind, pure, Except.pure]
    exact getTotalBalance_eq_of_kept (inRange _ read) grows (effective _ read)

/-- From PQ, two states that keep the attesting sets agree on who attests at every epoch. -/
theorem isAttestingValidator_eq_of_setsKept (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (kept : SetsKept s t) (index : ValidatorIndex) (epoch : Epoch) :
    isAttestingValidator t index epoch = isAttestingValidator s index epoch := by
  unfold isAttestingValidator getActiveValidatorIndicesChecked
  simp only [pq, dite_true, kept.getAttestingSet_eq pq epoch]

/-- Each validator of the first state is in the second, with the same effective balance. -/
private def EffectiveKept (s t : BeaconState preset fork) : Prop :=
  ∀ (p : Nat) w, s.validators.data[p]? = some w →
    ∃ v, t.validators.data[p]? = some v ∧ v.effectiveBalance = w.effectiveBalance

private theorem EffectiveKept.trans {s m t : BeaconState preset fork}
    (one : EffectiveKept s m) (two : EffectiveKept m t) : EffectiveKept s t := by
  intro p w found
  obtain ⟨u, read, same⟩ := one p w found
  obtain ⟨v, read', same'⟩ := two p u read
  exact ⟨v, read', same'.trans same⟩

private theorem EffectiveKept.of_eq {s t : BeaconState preset fork}
    (validators : t.validators = s.validators) : EffectiveKept s t :=
  fun _ w found => ⟨w, by rw [validators]; exact found, rfl⟩

/-- A state that keeps each validator grows the registry. -/
private theorem EffectiveKept.grows {s t : BeaconState preset fork} (kept : EffectiveKept s t) :
    s.validators.data.size ≤ t.validators.data.size := by
  by_contra short
  have inside : t.validators.data.size < s.validators.data.size := Nat.lt_of_not_le short
  obtain ⟨v, read, -⟩ := kept _ _ (Array.getElem?_eq_getElem inside)
  rw [Array.getElem?_eq_none (Nat.le_refl _)] at read
  cases read

/-- A state that keeps each validator keeps the effective balance at each position in its registry.
-/
private theorem EffectiveKept.balanceAt_eq {s t : BeaconState preset fork}
    (kept : EffectiveKept s t) {p : Nat} (inside : p < s.validators.data.size) :
    balanceAt t p = balanceAt s p := by
  obtain ⟨v, read, same⟩ := kept p _ (Array.getElem?_eq_getElem inside)
  simp only [balanceAt, read, Array.getElem?_eq_getElem inside, Option.map_some,
    Option.getD_some, same]

/-- What a stage before the effective-balance updates keeps.

It keeps the slot, the attesting sets, and each validator with its effective balance.

It also keeps who is active at the current epoch. -/
private def Kept (s t : BeaconState preset fork) : Prop :=
  t.slot = s.slot ∧ SetsKept s t ∧ EffectiveKept s t ∧
    ∀ p, isActiveAt t (getCurrentEpoch s) p = isActiveAt s (getCurrentEpoch s) p

private theorem Kept.refl (s : BeaconState preset fork) : Kept s s :=
  ⟨rfl, SetsKept.refl s, fun _ w found => ⟨w, found, rfl⟩, fun _ => rfl⟩

private theorem Kept.trans {s m t : BeaconState preset fork}
    (one : Kept s m) (two : Kept m t) : Kept s t := by
  obtain ⟨slot1, sets1, eff1, act1⟩ := one
  obtain ⟨slot2, sets2, eff2, act2⟩ := two
  have epoch : getCurrentEpoch m = getCurrentEpoch s := by simp only [getCurrentEpoch, slot1]
  rw [epoch] at act2
  exact ⟨slot2.trans slot1, sets1.trans sets2, eff1.trans eff2,
    fun p => (act2 p).trans (act1 p)⟩

/-- A stage that keeps the validators keeps who is active and each effective balance. -/
private theorem Kept.of_validators {s t : BeaconState preset fork} (slot : t.slot = s.slot)
    (sets : SetsKept s t) (validators : t.validators = s.validators) : Kept s t :=
  ⟨slot, sets, .of_eq validators, fun p => by simp only [isActiveAt, validators]⟩

/-- From PQ, the pending consolidations move balances only. -/
private theorem pendingConsolidations_validators {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork} (edge : processPendingConsolidations s electra = .ok t) :
    t.validators = s.validators := by
  let R (a b : BeaconState preset fork) : Prop := b.validators = a.validators
  have pass : ∀ {next : Epoch} {list : List PendingConsolidation} {a : BeaconState preset fork}
      {result}, passPendingConsolidations next a list = .ok result → R a result.1 :=
    fun ok => (passPendingConsolidations_of R (fun _ => rfl) (fun one two => two.trans one)
      (fun _ => True)
      (fun _ _ _ lowered raised => by
        obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
        obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
        rfl)
      (fun _ _ => trivial) ok).2
  unfold processPendingConsolidations at edge
  simp only [bind, Except.bind, pure, Except.pure] at edge
  repeat' (split at edge <;> try cases edge)
  exact pass ‹_›

/-- Take any epoch stage before the effective-balance updates but the pending deposits.

From PQ every such stage keeps the size of the registry. -/
private theorem edge_size (pq : .pq ≤ fork) {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (member : stage ∈ EpochStage.stagesBefore .effectiveBalances)
    (deposits : stage ≠ .pendingDeposits) :
    t.validators.data.size = s.validators.data.size := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  have notUpdates : stage ≠ .effectiveBalances := by
    rintro rfl
    exact absurd member (by decide)
  by_cases registry : stage = .registry
  · subst registry
    exact (sameSizes_processRegistryUpdates (show processRegistryUpdates config s = .ok t from
      edge)).1
  by_cases consolidations : stage = .pendingConsolidations
  · subst consolidations
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    rw [pendingConsolidations_validators edge]
  rw [edge.validators_eq ⟨registry, deposits, notUpdates, fun _ => consolidations⟩]

/-- Take two states with registries of one size and the same effective balance at each position.

The total balance of any indices is the same in both. -/
theorem getTotalBalance_eq_of_size {s t : BeaconState preset fork}
    {indices : List ValidatorIndex}
    (size : t.validators.data.size = s.validators.data.size)
    (effective : ∀ p, balanceAt t p = balanceAt s p) :
    getTotalBalance t indices = getTotalBalance s indices := by
  classical
  have sum : stake (fun i => balanceAt t i.toNat) indices.toFinset =
      stake (fun i => balanceAt s i.toNat) indices.toFinset :=
    Finset.sum_congr rfl fun i _ => effective i.toNat
  have marked : sumMarked t.validators.data (markIndices s.validators.data.size indices) =
      stake (fun i => balanceAt t i.toNat) indices.toFinset :=
    size ▸ sumMarked_markIndices_eq_stake t indices
  simp only [getTotalBalance, size, marked, sumMarked_markIndices_eq_stake s, sum]

/-- From PQ, every epoch stage before the effective-balance updates keeps what `Kept` keeps. -/
private theorem edge_kept (pq : .pq ≤ fork) {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (member : stage ∈ EpochStage.stagesBefore .effectiveBalances) : Kept s t := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  have notUpdates : stage ≠ .effectiveBalances := by
    rintro rfl
    exact absurd member (by decide)
  have notSets : stage ≠ .attestingSetUpdate := by
    rintro rfl
    exact absurd member (by decide)
  have sets := setsKept_epochStage notSets (EpochStage.action_cases.mpr edge)
  have slot := edge.slot_eq
  by_cases registry : stage = .registry
  · subst registry
    have computed : processRegistryUpdates config s = .ok t := edge
    have active := (stepKeeps_processRegistryUpdates computed).2.2 (getCurrentEpoch s)
      (getCurrentEpoch_le_activityFixedEpoch s)
    refine ⟨slot, sets, fun p w found => ?_, active⟩
    obtain ⟨v, read, same⟩ := (processRegistryUpdates_kept computed).1 p w found
    exact ⟨v, read, same.2.1⟩
  by_cases deposits : stage = .pendingDeposits
  · subst deposits
    have computed : processPendingDepositsAtFork config checks s electra = .ok t := by
      simpa only [EpochStage.Edge, electra, ↓reduceDIte] using edge
    rw [processPendingDepositsAtFork_of_pq _ _ _ _ pq] at computed
    -- The deposits keep activity at the current epoch, at every position.
    have active : t.slot = s.slot ∧ ∀ p, isActiveAt t (getCurrentEpoch s) p =
        isActiveAt s (getCurrentEpoch s) p := by
      refine processPendingDepositsIzar_of
        (fun a b : BeaconState preset fork => b.slot = a.slot ∧
          ∀ p, isActiveAt b (getCurrentEpoch a) p = isActiveAt a (getCurrentEpoch a) p)
        (fun _ => ⟨rfl, fun _ => rfl⟩) (fun {a b _} one two => ?_)
        (fun {a _ d} added => ?_) (fun _ _ _ => ⟨rfl, fun _ => rfl⟩) computed
      · have epoch : getCurrentEpoch b = getCurrentEpoch a := by
          simp only [getCurrentEpoch, one.1]
        exact ⟨two.1.trans one.1, fun p => by rw [← epoch, two.2 p, epoch, one.2 p]⟩
      · refine ⟨addValidatorToRegistry_slot added, fun p => ?_⟩
        unfold isActiveAt
        rw [addValidatorToRegistry_validators_eq_push added, Array.getElem?_push]
        by_cases atEnd : p = a.validators.data.size
        · -- The new validator has no activation epoch.
          have inactive : isActiveValidator (pendingValidator preset fork d)
              (getCurrentEpoch a) = false := active_false_of_far (fork := fork) rfl
          unfold pendingValidator at inactive
          simp [atEnd, inactive]
        · simp [atEnd]
    -- The deposits keep the effective balance at each position of the registry.
    have effective : EffectiveKept s t :=
      fun _ w found => ⟨w, ((processPendingDepositsIzar_frame computed).getElem?
        (Array.getElem?_eq_some_iff.mp found).1).trans found, rfl⟩
    exact ⟨slot, sets, effective, active.2⟩
  by_cases consolidations : stage = .pendingConsolidations
  · subst consolidations
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    exact .of_validators slot sets (pendingConsolidations_validators edge)
  -- Every other stage keeps the validators.
  exact .of_validators slot sets
    (edge.validators_eq ⟨registry, deposits, notUpdates, fun _ => consolidations⟩)

/-- From PQ, the stages before the effective-balance updates keep the slot.

From PQ they also keep who attests at the current epoch, and who is active at it. -/
theorem EpochTrace.attesting_eq_of_pq {pq : .pq ≤ fork} {stages : List EpochStage}
    {s t : BeaconState preset fork}
    (before : stages <+: EpochStage.stagesBefore .effectiveBalances)
    (trace : EpochTrace (EpochStage.action config checks) stages s t) :
    t.slot = s.slot ∧
      (∀ i, isAttestingValidator t i (getCurrentEpoch s) =
        isAttestingValidator s i (getCurrentEpoch s)) ∧
      ∀ p, isActiveAt t (getCurrentEpoch s) p = isActiveAt s (getCurrentEpoch s) p := by
  obtain ⟨slot, sets, -, active⟩ := trace.transport Kept Kept.refl (fun one two => one.trans two)
    fun k member _ _ computed =>
      edge_kept pq (EpochStage.action_cases.mp computed) (before.subset member)
  exact ⟨slot, fun i => isAttestingValidator_eq_of_setsKept pq sets i _, active⟩

/-- Take a state that keeps each validator, with a registry of the same size.

It keeps the effective balance at every position. -/
private theorem EffectiveKept.balanceAt_eq_of_size {s t : BeaconState preset fork}
    (kept : EffectiveKept s t) (size : t.validators.data.size = s.validators.data.size) (p : Nat) :
    balanceAt t p = balanceAt s p := by
  by_cases inside : p < s.validators.data.size
  · exact kept.balanceAt_eq inside
  · have outside : t.validators.data.size ≤ p := by omega
    simp only [balanceAt, Array.getElem?_eq_none outside,
      Array.getElem?_eq_none (Nat.le_of_not_lt inside), Option.map_none, Option.getD_none]

/-- A successful total of the current epoch names only validators of the registry. -/
private theorem inRange_of_getTotalActiveBalance (pq : .pq ≤ fork) {s : BeaconState preset fork}
    {total : Gwei} (read : getTotalActiveBalance s = .ok total) :
    ∀ attestingSet, getAttestingSet s pq (getCurrentEpoch s) = .ok attestingSet →
      ∀ i ∈ attestingSet.members, i.toNat < s.validators.data.size := by
  intro attestingSet setOk
  unfold getTotalActiveBalance getActiveValidatorIndicesChecked at read
  simp only [pq, dite_true, setOk, bind, Except.bind, pure, Except.pure] at read
  exact (getTotalBalance_ok_iff_stake.mp read).1

/-- From PQ, a successful total of the current epoch reads a held attesting set. -/
private theorem held_of_getTotalActiveBalance (pq : .pq ≤ fork) {s : BeaconState preset fork}
    {total : Gwei} (read : getTotalActiveBalance s = .ok total) :
    ∃ attestingSet, getAttestingSet s pq (getCurrentEpoch s) = .ok attestingSet := by
  unfold getTotalActiveBalance getActiveValidatorIndicesChecked at read
  cases setOk : getAttestingSet s pq (getCurrentEpoch s) with
  | error _ => simp [pq, setOk, bind, Except.bind] at read
  | ok attestingSet => exact ⟨attestingSet, rfl⟩

/-- A successful epoch holds the attesting set of its current epoch.

The slashings read the total active balance, which reads that set.

The stages before them keep the slot and the sets. -/
theorem AttestingSetHeld.of_processEpoch {state after : BeaconState preset fork}
    (computed : processEpoch config checks state = .ok after) :
    AttestingSetHeld state (getCurrentEpoch state) := by
  intro pq
  obtain ⟨m, next, head, slashedOk, -⟩ := processEpoch_cut .slashings computed
  obtain ⟨slot, sets, -, -⟩ := head.transport Kept Kept.refl (fun one two => one.trans two)
    fun k member _ _ ok => edge_kept pq (EpochStage.action_cases.mp ok)
      (by revert member; generalize k = k; cases k <;> decide)
  have slashed : processSlashings m = .ok next := EpochStage.action_cases.mp slashedOk
  simp only [processSlashings, bind_ok_iff] at slashed
  obtain ⟨total, totalOk, -⟩ := slashed
  obtain ⟨attestingSet, read⟩ := held_of_getTotalActiveBalance pq (liftAccessor_ok.mp totalOk)
  have epoch : getCurrentEpoch m = getCurrentEpoch state := by simp only [getCurrentEpoch, slot]
  rw [epoch, sets.getAttestingSet_eq pq _] at read
  exact ⟨attestingSet, read⟩

/-- From PQ, the epoch stages before the effective-balance updates keep the total active balance.

Without the pending deposits the registry keeps its size.

With them, the trace passed the slashings.

Their read of the total puts every member of the current set in the registry. -/
theorem EpochTrace.totalActive_eq_of_pq {pq : .pq ≤ fork} {stages : List EpochStage}
    {s t : BeaconState preset fork}
    (before : stages <+: EpochStage.stagesBefore .effectiveBalances)
    (trace : EpochTrace (EpochStage.action config checks) stages s t) :
    getTotalActiveBalance t = getTotalActiveBalance s := by
  obtain ⟨slot, sets, effective, -⟩ := trace.transport Kept Kept.refl
    (fun one two => one.trans two) fun k member _ _ computed =>
      edge_kept pq (EpochStage.action_cases.mp computed) (before.subset member)
  have totalEq : getAttestingSet t pq (getCurrentEpoch s) =
      getAttestingSet s pq (getCurrentEpoch s) := sets.getAttestingSet_eq pq _
  by_cases deposits : EpochStage.pendingDeposits ∈ stages
  · -- The trace starts with the five stages through the slashings.
    have taken := List.prefix_iff_eq_take.mp before
    have long : 5 ≤ stages.length := by
      by_contra short
      rw [taken] at deposits
      exact absurd (List.take_subset_take_left _ (Nat.le_of_lt (Nat.lt_of_not_le short)) deposits)
        (by decide)
    have head : stages.take 5 = [.justification, .inactivity, .rewards, .registry, .slashings] := by
      rw [taken, List.take_take, Nat.min_eq_left long]
      decide
    rw [← List.take_append_drop 5 stages, head] at trace
    -- The slashings read the total of a state with the registry and the sets of the start.
    have uncons : ∀ {k : EpochStage} {ks : List EpochStage} {a b : BeaconState preset fork},
        EpochTrace (EpochStage.action config checks) (k :: ks) a b →
          ∃ u, EpochStage.action config checks k a = .ok u ∧
            EpochTrace (EpochStage.action config checks) ks u b := by
      intro k ks a b trace
      cases trace with
      | cons e rest => exact ⟨_, e, rest⟩
    obtain ⟨m₁, e₁, trace⟩ := uncons trace
    obtain ⟨m₂, e₂, trace⟩ := uncons trace
    obtain ⟨m₃, e₃, trace⟩ := uncons trace
    obtain ⟨m₄, e₄, trace⟩ := uncons trace
    obtain ⟨m₅, e₅, -⟩ := uncons trace
    have step : ∀ {k : EpochStage} {a b : BeaconState preset fork}, k ≠ .pendingDeposits →
        k ∈ EpochStage.stagesBefore .effectiveBalances →
        EpochStage.action config checks k a = .ok b →
        Kept a b ∧ b.validators.data.size = a.validators.data.size := fun other member computed =>
      ⟨edge_kept pq (EpochStage.action_cases.mp computed) member,
        edge_size pq (EpochStage.action_cases.mp computed) member other⟩
    obtain ⟨k₁, z₁⟩ := step (by decide) (by decide) e₁
    obtain ⟨k₂, z₂⟩ := step (by decide) (by decide) e₂
    obtain ⟨k₃, z₃⟩ := step (by decide) (by decide) e₃
    obtain ⟨k₄, z₄⟩ := step (by decide) (by decide) e₄
    obtain ⟨mSlot, mSets, -, -⟩ := ((k₁.trans k₂).trans k₃).trans k₄
    have slashed : processSlashings m₄ = .ok m₅ := EpochStage.action_cases.mp e₅
    simp only [processSlashings, bind_ok_iff] at slashed
    obtain ⟨total, totalOk, -⟩ := slashed
    have mEpoch : getCurrentEpoch m₄ = getCurrentEpoch s := by
      simp only [getCurrentEpoch, mSlot]
    have inside := inRange_of_getTotalActiveBalance pq (liftAccessor_ok.mp totalOk)
    rw [mEpoch, mSets.getAttestingSet_eq pq _, z₄, z₃, z₂, z₁] at inside
    refine getTotalActiveBalance_eq_of_attesting pq slot totalEq inside effective.grows
      fun set read i member => effective.balanceAt_eq (inside set read i member)
  · -- Without the deposits the registry keeps its size.
    have size : t.validators.data.size = s.validators.data.size :=
      trace.transport (fun a b : BeaconState preset fork =>
          b.validators.data.size = a.validators.data.size) (fun _ => rfl)
        (fun one two => two.trans one) fun k member _ _ computed =>
          edge_size pq (EpochStage.action_cases.mp computed) (before.subset member)
            fun same => deposits (same ▸ member)
    have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
    unfold getTotalActiveBalance getActiveValidatorIndicesChecked
    simp only [pq, dite_true, epoch, totalEq]
    cases getAttestingSet s pq (getCurrentEpoch s) with
    | error => simp only [bind, Except.bind]
    | ok attestingSet =>
      simp only [bind, Except.bind, pure, Except.pure]
      exact getTotalBalance_eq_of_size size (effective.balanceAt_eq_of_size size)

/-- From PQ, an epoch reaches its effective-balance updates with the total of its start. -/
theorem processEpoch_totalActive_before_updates {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    (computed : processEpoch config checks s = .ok t) :
    ∃ before, EpochTrace (EpochStage.action config checks)
        (EpochStage.stagesBefore .effectiveBalances) s before ∧
      getTotalActiveBalance before = getTotalActiveBalance s := by
  obtain ⟨before, -, head, -, -⟩ := processEpoch_cut .effectiveBalances computed
  exact ⟨before, head, head.totalActive_eq_of_pq (pq := pq) (List.prefix_refl _)⟩

end EthLib.Consensus
