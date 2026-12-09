module

public import EthLib.Consensus.Proofs.Transition.AttestingKept
public import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.PendingDepositActivity
import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.Requests
import EthLib.Consensus.Proofs.Transition.Totality.PqDepositCreditFrame

/-!
# Proofs: from PQ, the stages before the effective-balance updates keep the total active balance

From PQ the total active balance sums the effective balances of the attesting set of the current
epoch, read with `getAttestingSet`.

No stage before the effective-balance updates writes an attesting set: the attesting set update
comes later (`setsKept_epochStage`). Each such stage keeps the slot and the effective balance of
every validator already in the registry, and the registry only grows: the pending deposits append
validators, and the pending consolidations move balances only (ring mirror, spec 0272625d3).

So the total is kept when every member of the current set is in the registry at the start. Without
that, the start's total fails at a member past the registry, which a pending deposit may then add.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The total balance of a list of indices, in the registry of the first state, is the same in a
second state that keeps the registry and each of their effective balances. -/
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

/-- From PQ, two states at the same slot with the same read of the current attesting set have the
same total, when each member is in the registry of the first state, the registry grows, and each
member keeps its effective balance. -/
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

/-- A state that keeps each validator keeps the effective balance at each position in its
registry. -/
private theorem EffectiveKept.balanceAt_eq {s t : BeaconState preset fork}
    (kept : EffectiveKept s t) {p : Nat} (inside : p < s.validators.data.size) :
    balanceAt t p = balanceAt s p := by
  obtain ⟨v, read, same⟩ := kept p _ (Array.getElem?_eq_getElem inside)
  simp only [balanceAt, read, Array.getElem?_eq_getElem inside, Option.map_some,
    Option.getD_some, same]

/-- What a stage before the effective-balance updates keeps: the slot, the attesting sets, each
validator with its effective balance, and who is active at the current epoch. -/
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
    have unfolded := computed
    unfold processPendingDepositsAtFork at unfolded
    -- The deposits keep activity at the current epoch, at every position.
    have active : t.slot = s.slot ∧ ∀ p, isActiveAt t (getCurrentEpoch s) p =
        isActiveAt s (getCurrentEpoch s) p := by
      refine processPendingDeposits_of
        (fun a b : BeaconState preset fork => b.slot = a.slot ∧
          ∀ p, isActiveAt b (getCurrentEpoch a) p = isActiveAt a (getCurrentEpoch a) p)
        (fun _ => ⟨rfl, fun _ => rfl⟩) (fun {a b _} one two => ?_) (fun step => ?_)
        (fun _ _ _ => ⟨rfl, fun _ => rfl⟩) unfolded
      · have epoch : getCurrentEpoch b = getCurrentEpoch a := by
          simp only [getCurrentEpoch, one.1]
        exact ⟨two.1.trans one.1, fun p => by rw [← epoch, two.2 p, epoch, one.2 p]⟩
      · obtain ⟨slot', same⟩ := applyPendingDeposit_forkActiveAt step
        refine ⟨slot', fun p => ?_⟩
        have := same p
        simpa only [isActiveAtFork, isActiveAt, isActiveValidatorAtFork] using this
    -- The deposits keep the effective balance at each position of the registry.
    have effective : EffectiveKept s t :=
      processPendingDeposits_of (fun a b : BeaconState preset fork => EffectiveKept a b)
        (fun _ _ w found => ⟨w, found, rfl⟩) (fun one two => one.trans two)
        (fun step => applyPendingDeposit_effectiveBalance_at step)
        (fun _ _ _ _ w found => ⟨w, found, rfl⟩) unfolded
    exact ⟨slot, sets, effective, active.2⟩
  by_cases consolidations : stage = .pendingConsolidations
  · subst consolidations
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    -- The pass moves balances only.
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
    have validators : t.validators = s.validators := by
      unfold processPendingConsolidations at edge
      simp only [bind, Except.bind, pure, Except.pure] at edge
      repeat' (split at edge <;> try cases edge)
      exact pass ‹_›
    exact .of_validators slot sets validators
  -- Every other stage keeps the validators.
  exact .of_validators slot sets
    (edge.validators_eq ⟨registry, deposits, notUpdates, fun _ => consolidations⟩)

/-- From PQ, the stages before the effective-balance updates keep the slot, who attests at the
current epoch, and who is active at it. -/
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

/-- From PQ, the epoch stages before the effective-balance updates keep the total active balance,
when every member of an attesting set is in the registry. -/
theorem EpochTrace.totalActive_eq_of_pq {pq : .pq ≤ fork} {stages : List EpochStage}
    {s t : BeaconState preset fork} (inRange : AttestingSetsInRange s)
    (before : stages <+: EpochStage.stagesBefore .effectiveBalances)
    (trace : EpochTrace (EpochStage.action config checks) stages s t) :
    getTotalActiveBalance t = getTotalActiveBalance s := by
  obtain ⟨slot, sets, effective, -⟩ := trace.transport Kept Kept.refl
    (fun one two => one.trans two) fun k member _ _ computed =>
      edge_kept pq (EpochStage.action_cases.mp computed) (before.subset member)
  refine getTotalActiveBalance_eq_of_attesting pq slot (sets.getAttestingSet_eq pq _)
    (inRange pq _) effective.grows fun set read i member => ?_
  exact effective.balanceAt_eq (inRange pq _ set read i member)

/-- From PQ, an epoch reaches its effective-balance updates with the total of its start, when
every member of an attesting set is in the registry. -/
theorem processEpoch_totalActive_before_updates {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    (inRange : AttestingSetsInRange s) (computed : processEpoch config checks s = .ok t) :
    ∃ before, EpochTrace (EpochStage.action config checks)
        (EpochStage.stagesBefore .effectiveBalances) s before ∧
      getTotalActiveBalance before = getTotalActiveBalance s := by
  obtain ⟨before, -, head, -, -⟩ := processEpoch_cut .effectiveBalances computed
  exact ⟨before, head, head.totalActive_eq_of_pq (pq := pq) inRange (List.prefix_refl _)⟩

end EthLib.Consensus
