module

public import EthLib.Consensus.Proofs.Transition.AttestingKept
public import EthLib.Consensus.Proofs.Transition.AttesterRecordsEpoch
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

From PQ the total active balance sums the effective balances of the validators that attest now.

Each stage before the effective-balance updates keeps the slot and who attests at the current epoch.

It also keeps the effective balance of each validator that attests.

The registry updates and the pending deposits write records, but none that changes who attests.

A record they append starts after the current epoch.

A record they end covered the current epoch and still does.

The pending consolidations raise only a validator of the reserve, which does not attest.

That is spec dd4341ea7.

The records must name each validator at most once and follow activation, as `RecordsKept` says.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models AttestingKept

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- From PQ, two states with the same attesters at the same epoch have the same total.

Each attester must keep its effective balance. -/
theorem getTotalActiveBalance_eq_of_attesting (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (slot : t.slot = s.slot)
    (attesting : ∀ i, isAttestingValidator t pq i (getCurrentEpoch s) =
      isAttestingValidator s pq i (getCurrentEpoch s))
    (effective : ∀ i, isAttestingValidator s pq i (getCurrentEpoch s) = true →
      balanceAt t i.toNat = balanceAt s i.toNat) :
    getTotalActiveBalance t = getTotalActiveBalance s := by
  classical
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp only [getCurrentEpoch, slot]
  unfold getTotalActiveBalance
  rw [getActiveValidatorIndicesChecked_eq_ok_iff.mpr (.inl pq),
    getActiveValidatorIndicesChecked_eq_ok_iff.mpr (.inl pq), epoch]
  simp only [bind, Except.bind]
  have members : ∀ i, i ∈ getActiveValidatorIndices t (getCurrentEpoch s) ↔
      i ∈ getActiveValidatorIndices s (getCurrentEpoch s) := fun i => by
    rw [mem_getActiveValidatorIndices_pq pq, mem_getActiveValidatorIndices_pq pq, attesting]
  have sets : (getActiveValidatorIndices t (getCurrentEpoch s)).toFinset =
      (getActiveValidatorIndices s (getCurrentEpoch s)).toFinset := by
    ext i
    simp only [List.mem_toFinset, members]
  have sum : stake (fun i => balanceAt t i.toNat)
        (getActiveValidatorIndices t (getCurrentEpoch s)).toFinset =
      stake (fun i => balanceAt s i.toNat)
        (getActiveValidatorIndices s (getCurrentEpoch s)).toFinset := by
    rw [sets]
    apply Finset.sum_congr rfl
    intro i member
    exact effective i ((mem_getActiveValidatorIndices_pq pq).mp (List.mem_toFinset.mp member))
  have noneT : (getActiveValidatorIndices t (getCurrentEpoch s)).find?
      (t.validators.data.size ≤ ·.toNat) = none := by
    apply List.find?_eq_none.mpr
    intro i member
    have := lt_size_of_mem_getActiveValidatorIndices member
    simp only [decide_eq_true_eq]
    omega
  have noneS : (getActiveValidatorIndices s (getCurrentEpoch s)).find?
      (s.validators.data.size ≤ ·.toNat) = none := by
    apply List.find?_eq_none.mpr
    intro i member
    have := lt_size_of_mem_getActiveValidatorIndices member
    simp only [decide_eq_true_eq]
    omega
  simp only [getTotalBalance, noneT, noneS, sumMarked_markIndices_eq_stake, sum]

/-- Two states agree on who attests at every epoch when they have the same records.

Their validators must agree on every field but the effective balance. -/
theorem isAttestingValidator_eq_of_view {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    (records' : t.attesterRecords = s.attesterRecords)
    (view : ∀ p : Nat, (t.validators.data[p]?).map withoutEffective =
      (s.validators.data[p]?).map withoutEffective) (index : ValidatorIndex) (epoch : Epoch) :
    isAttestingValidator t pq index epoch = isAttestingValidator s pq index epoch := by
  have active : isActiveAt t epoch index.toNat = isActiveAt s epoch index.toNat := by
    have erased := congrArg (fun read => (read.map (isActiveValidator · epoch)).getD false)
      (view index.toNat)
    simpa [isActiveAt, isActiveValidator, Option.map_map, Function.comp_def] using erased
  have same : records t pq = records s pq := by simp [records, records']
  apply Bool.eq_iff_iff.mpr
  rw [isAttestingValidator_iff, isAttestingValidator_iff, active]
  simp only [RecordAt, same]

/-- What a step keeps from PQ: the slot, who attests and is active now, and each attester's balance.

The state it starts from must have kept records, 64-bit positions and an epoch before the end.

It also keeps those three facts. -/
private def Kept (pq : .pq ≤ fork) (s t : BeaconState preset fork) : Prop :=
  RecordsKept s pq → s.RegistryIndexable → getCurrentEpoch s < FAR_FUTURE_EPOCH →
    t.slot = s.slot ∧
      (∀ i, isAttestingValidator t pq i (getCurrentEpoch s) =
        isAttestingValidator s pq i (getCurrentEpoch s)) ∧
      (∀ i, isAttestingValidator s pq i (getCurrentEpoch s) = true →
        balanceAt t i.toNat = balanceAt s i.toNat) ∧
      (∀ p, isActiveAt t (getCurrentEpoch s) p = isActiveAt s (getCurrentEpoch s) p) ∧
      RecordsKept t pq ∧ t.RegistryIndexable

private theorem Kept.refl {pq : .pq ≤ fork} (s : BeaconState preset fork) : Kept pq s s :=
  fun holds indexable _ => ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, holds, indexable⟩

private theorem Kept.trans {pq : .pq ≤ fork} {s m t : BeaconState preset fork}
    (one : Kept pq s m) (two : Kept pq m t) : Kept pq s t := by
  intro holds indexable live
  obtain ⟨slot1, att1, eff1, act1, holds1, indexable1⟩ := one holds indexable live
  have epoch : getCurrentEpoch m = getCurrentEpoch s := by simp only [getCurrentEpoch, slot1]
  obtain ⟨slot2, att2, eff2, act2, holds2, indexable2⟩ := two holds1 indexable1 (epoch ▸ live)
  rw [epoch] at att2 eff2 act2
  refine ⟨slot2.trans slot1, fun i => (att2 i).trans (att1 i), fun i attesting => ?_,
    fun p => (act2 p).trans (act1 p), holds2, indexable2⟩
  exact (eff2 i ((att1 i).trans attesting)).trans (eff1 i attesting)

/-- A step that keeps the records, the validators and the slot keeps everything. -/
private theorem Kept.of_same {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    (records' : t.attesterRecords = s.attesterRecords) (validators : t.validators = s.validators)
    (slot : t.slot = s.slot) : Kept pq s t := by
  intro holds indexable _
  refine ⟨slot, fun i => isAttestingValidator_eq_of_view records' (fun p => by rw [validators]) i _,
    fun i _ => by simp only [balanceAt, validators], fun p => by simp only [isActiveAt, validators],
    ?_, ?_⟩
  · exact holds.of_same records' (.of_data (congrArg (·.data) validators))
  · unfold BeaconState.RegistryIndexable at indexable ⊢
    rw [validators]
    exact indexable

/-- `Kept` without the 64-bit positions, which no stage before the seat pass reads. -/
private def KeptCore (pq : .pq ≤ fork) (s t : BeaconState preset fork) : Prop :=
  RecordsKept s pq → getCurrentEpoch s < FAR_FUTURE_EPOCH →
    t.slot = s.slot ∧
      (∀ i, isAttestingValidator t pq i (getCurrentEpoch s) =
        isAttestingValidator s pq i (getCurrentEpoch s)) ∧
      (∀ i, isAttestingValidator s pq i (getCurrentEpoch s) = true →
        balanceAt t i.toNat = balanceAt s i.toNat) ∧
      (∀ p, isActiveAt t (getCurrentEpoch s) p = isActiveAt s (getCurrentEpoch s) p) ∧
      RecordsKept t pq

private theorem KeptCore.refl {pq : .pq ≤ fork} (s : BeaconState preset fork) :
    KeptCore pq s s :=
  fun holds _ => ⟨rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, holds⟩

private theorem KeptCore.trans {pq : .pq ≤ fork} {s m t : BeaconState preset fork}
    (one : KeptCore pq s m) (two : KeptCore pq m t) : KeptCore pq s t := by
  intro holds live
  obtain ⟨slot1, att1, eff1, act1, holds1⟩ := one holds live
  have epoch : getCurrentEpoch m = getCurrentEpoch s := by simp only [getCurrentEpoch, slot1]
  obtain ⟨slot2, att2, eff2, act2, holds2⟩ := two holds1 (epoch ▸ live)
  rw [epoch] at att2 eff2 act2
  refine ⟨slot2.trans slot1, fun i => (att2 i).trans (att1 i), fun i attesting => ?_,
    fun p => (act2 p).trans (act1 p), holds2⟩
  exact (eff2 i ((att1 i).trans attesting)).trans (eff1 i attesting)

/-- The frozen raise writes only a validator of the reserve, so no validator that attests. -/
private theorem frozen_kept {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    {index : ValidatorIndex} {amount : Gwei}
    (computed : increaseFrozenEffectiveBalance s pq index amount = .ok t) :
    t.attesterRecords = s.attesterRecords ∧ t.slot = s.slot ∧
      (∀ p : Nat, (t.validators.data[p]?).map withoutEffective =
        (s.validators.data[p]?).map withoutEffective) ∧
      ∀ i, isAttestingValidator s pq i (getCurrentEpoch s) = true →
        balanceAt t i.toNat = balanceAt s i.toNat := by
  unfold increaseFrozenEffectiveBalance at computed
  obtain ⟨v, found, computed⟩ := bind_ok_iff.mp computed
  split at computed
  · cases computed
    exact ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  rename_i reserve
  split at computed
  · cases computed
    exact ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨_, -, set⟩ := bind_ok_iff.mp computed
  have read := getValidator_eq_ok_iff.mp found
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  -- The target is in the reserve, so it does not attest.
  have notAttesting : isAttestingValidator s pq index (getCurrentEpoch s) = false := by
    simp only [Bool.not_eq_true', Bool.not_eq_false] at reserve
    unfold isReserveValidator at reserve
    rw [read] at reserve
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at reserve
    exact reserve.2
  refine ⟨rfl, rfl, fun p => ?_, fun i attesting => ?_⟩
  · by_cases at_ : p = index.toNat
    · subst at_
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set_self inside, read, Option.map_some]
    · simp [BeaconState.putValidator, Ne.symm at_]
  · have other : i.toNat ≠ index.toNat := by
      intro same
      have : i = index := UInt64.toNat_inj.mp same
      subst this
      rw [notAttesting] at attesting
      cases attesting
    simp [balanceAt, BeaconState.putValidator, Ne.symm other]

/-- From PQ, the pending consolidations keep who attests and the effective balance of each. -/
private theorem pendingConsolidations_kept {pq : .pq ≤ fork} {electra : .pectra ≤ fork}
    {s t : BeaconState preset fork}
    (computed : processPendingConsolidations s electra = .ok t) :
    t.attesterRecords = s.attesterRecords ∧ t.slot = s.slot ∧
      (∀ p : Nat, (t.validators.data[p]?).map withoutEffective =
        (s.validators.data[p]?).map withoutEffective) ∧
      ∀ i, isAttestingValidator s pq i (getCurrentEpoch s) = true →
        balanceAt t i.toNat = balanceAt s i.toNat := by
  let R (a b : BeaconState preset fork) : Prop :=
    b.attesterRecords = a.attesterRecords ∧ b.slot = a.slot ∧
      (∀ p : Nat, (b.validators.data[p]?).map withoutEffective =
        (a.validators.data[p]?).map withoutEffective) ∧
      ∀ i, isAttestingValidator a pq i (getCurrentEpoch a) = true →
        balanceAt b i.toNat = balanceAt a i.toNat
  have refl : ∀ a, R a a := fun _ => ⟨rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  have trans : ∀ {a b c}, R a b → R b c → R a c := by
    intro a b c one two
    refine ⟨two.1.trans one.1, two.2.1.trans one.2.1,
      fun p => (two.2.2.1 p).trans (one.2.2.1 p), fun i attesting => ?_⟩
    have epoch : getCurrentEpoch b = getCurrentEpoch a := by
      simp only [getCurrentEpoch, one.2.1]
    have attestingB : isAttestingValidator b pq i (getCurrentEpoch b) = true := by
      rw [epoch, isAttestingValidator_eq_of_view one.1 one.2.2.1]
      exact attesting
    exact (two.2.2.2 i attestingB).trans (one.2.2.2 i attesting)
  have pass : ∀ {next : Epoch} {list : List PendingConsolidation} {a : BeaconState preset fork}
      {result}, passPendingConsolidations next a list = .ok result → R a result.1 :=
    fun ok => (passPendingConsolidations_of R refl trans (fun _ => True)
      (fun _ _ _ lowered raised => by
        obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
        obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
        exact refl _)
      (fun _ _ frozen => frozen_kept (pq := pq) frozen)
      (fun _ _ => trivial) ok).2
  unfold processPendingConsolidations at computed
  simp only [bind, Except.bind, pure, Except.pure] at computed
  repeat' (split at computed <;> try cases computed)
  exact pass ‹_›

/-- This covers the epoch stages before the effective-balance updates, except the seat pass.

From PQ, each of them keeps what `KeptCore` keeps. -/
private theorem edge_core (pq : .pq ≤ fork) {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (member : stage ∈ EpochStage.stagesBefore .effectiveBalances) (seats : stage ≠ .seats) :
    KeptCore pq s t := by
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  have notUpdates : stage ≠ .effectiveBalances := by
    rintro rfl
    exact absurd member (by decide)
  by_cases registry : stage = .registry
  · subst registry
    have computed : processRegistryUpdates config s = .ok t := edge
    intro holds _
    -- From PQ the registry stage is the pass alone, which writes no record and no activation.
    have passStep : ActivityStep s t :=
      foldlM_ok_rel ActivityStep ActivityStep.refl (fun one two => one.trans two)
        (fun _ _ _ ok => .of_updateRegistryEntryElectra pq ok)
        (processRegistryUpdates_ok_of_pq pq computed)
    obtain ⟨unique, follow⟩ := passStep.follow (holds.1 pq) holds.2
    have slot := passStep.slot
    have active := (stepKeeps_processRegistryUpdates computed).2.2 (getCurrentEpoch s)
      (getCurrentEpoch_le_activityFixedEpoch s)
    refine ⟨slot, fun i => ?_, fun i attesting => ?_, active, ⟨fun _ => unique, follow⟩⟩
    · apply Bool.eq_iff_iff.mpr
      rw [isAttestingValidator_iff, isAttestingValidator_iff, active,
        (registry_marks pq computed).recordAt]
    · obtain ⟨-, active'⟩ := (isAttestingValidator_iff.mp attesting)
      obtain ⟨v, read, -⟩ := isActiveAt_eq_true_iff.mp active'
      obtain ⟨w, read', -, same, -⟩ := (processRegistryUpdates_kept computed).1 i.toNat v read
      simp only [balanceAt, read, read', Option.map_some, Option.getD_some, same]
  by_cases deposits : stage = .pendingDeposits
  · subst deposits
    have computed : processPendingDepositsAtFork config checks s electra = .ok t := by
      simpa only [EpochStage.Edge, electra, ↓reduceDIte] using edge
    have unfolded := computed
    unfold processPendingDepositsAtFork at unfolded
    intro holds live
    obtain ⟨slot, agreeAt⟩ := pendingDeposits_agree pq (epoch := getCurrentEpoch s) live computed
    have agree := agreeAt (Nat.le_add_right _ _)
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
    have effective : ∀ (p : Nat) w, s.validators.data[p]? = some w →
        ∃ v, t.validators.data[p]? = some v ∧ v.effectiveBalance = w.effectiveBalance := by
      refine processPendingDeposits_of
        (fun a b : BeaconState preset fork => ∀ (p : Nat) w, a.validators.data[p]? = some w →
          ∃ v, b.validators.data[p]? = some v ∧ v.effectiveBalance = w.effectiveBalance)
        (fun _ _ w found => ⟨w, found, rfl⟩) (fun one two p w found => ?_)
        (fun step => applyPendingDeposit_effectiveBalance_at step)
        (fun _ _ _ _ w found => ⟨w, found, rfl⟩) unfolded
      obtain ⟨u, read, same⟩ := one p w found
      obtain ⟨v, read', same'⟩ := two p u read
      exact ⟨v, read', same'.trans same⟩
    -- The deposits keep the records unique and following activation.
    have follows : AttesterRecords.Unique (records t pq) ∧ RecordsFollowActivation t pq := by
      refine (processPendingDeposits_of
        (fun a b : BeaconState preset fork => AttesterRecords.Unique (records a pq) →
          RecordsFollowActivation a pq →
            AttesterRecords.Unique (records b pq) ∧ RecordsFollowActivation b pq)
        (fun _ unique follow => ⟨unique, follow⟩)
        (fun one two unique follow => two (one unique follow).1 (one unique follow).2)
        (fun step unique follow => by
          obtain ⟨u, f, -, -⟩ := applyPendingDeposit_follow unique follow step
          exact ⟨u, f⟩)
        (fun _ _ _ unique follow => ⟨unique, follow⟩) unfolded) (holds.1 pq) holds.2
    refine ⟨slot, fun i => ?_, fun i attesting => ?_, active.2, ⟨fun _ => follows.1, follows.2⟩⟩
    · apply Bool.eq_iff_iff.mpr
      rw [isAttestingValidator_iff, isAttestingValidator_iff, active.2]
      simp only [RecordAt]
      rw [← agree.covers_iff i]
    · obtain ⟨-, active'⟩ := (isAttestingValidator_iff.mp attesting)
      obtain ⟨w, read, -⟩ := isActiveAt_eq_true_iff.mp active'
      obtain ⟨v, read', same⟩ := effective i.toNat w read
      simp only [balanceAt, read, read', Option.map_some, Option.getD_some, same]
  by_cases consolidations : stage = .pendingConsolidations
  · subst consolidations
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    obtain ⟨records', slot, view, effective⟩ := pendingConsolidations_kept (pq := pq) edge
    intro holds _
    refine ⟨slot, fun i => isAttestingValidator_eq_of_view records' view i _, effective,
      (processPendingConsolidations_kept edge).1.isActiveAt_eq _, ?_⟩
    refine holds.of_same records' fun p v found => ?_
    have erased := view p
    rw [found] at erased
    cases read : t.validators.data[p]? with
    | none => simp [read] at erased
    | some w =>
      simp only [read, Option.map_some, Option.some.injEq] at erased
      exact ⟨w, rfl, fun far => by
        simpa [withoutEffective, far] using (congrArg Validator.activationEpoch erased).symm⟩
  -- Every other stage keeps the records, the validators and the slot.
  obtain ⟨records', slot⟩ := AttestingKept.EpochStage.Edge.attesterRecords edge
    ⟨registry, deposits⟩ seats
  have validators := edge.validators_eq ⟨registry, deposits, notUpdates,
    fun _ => consolidations⟩ fun _ => seats
  intro holds _
  exact ⟨slot, fun i => isAttestingValidator_eq_of_view records' (fun p => by rw [validators]) i _,
    fun i _ => by simp only [balanceAt, validators], fun p => by simp only [isActiveAt, validators],
    holds.of_same records' (.of_data (congrArg (·.data) validators))⟩

/-- From PQ, every epoch stage before the effective-balance updates keeps what `Kept` keeps. -/
private theorem edge_kept (pq : .pq ≤ fork) {stage : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks stage s t)
    (member : stage ∈ EpochStage.stagesBefore .effectiveBalances) : Kept pq s t := by
  -- From PQ the seat pass prunes the records, then books seats and exits unseated entrants.
  by_cases seats : stage = .seats
  · subst seats
    have frame := edge.frame nofun
    simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
    obtain ⟨pruned, seated, prunedOk, seatedOk, exitedOk⟩ := edge
    intro holds indexable live
    obtain ⟨unique, follow, -, slot⟩ := seatPass_follow pq (holds.1 pq) holds.2 indexable live
      prunedOk seatedOk exitedOk
    have active := (stepKeeps_seatPass pq prunedOk seatedOk exitedOk).2.2 (getCurrentEpoch s)
      (getCurrentEpoch_le_activityFixedEpoch s)
    have kept := seatPass_kept prunedOk seatedOk exitedOk
    refine ⟨slot, fun i => ?_, fun i attesting => ?_, active, ⟨fun _ => unique, follow⟩, ?_⟩
    · apply Bool.eq_iff_iff.mpr
      rw [isAttestingValidator_iff, isAttestingValidator_iff, active]
      by_cases act : isActiveAt s (getCurrentEpoch s) i.toNat = true
      case neg => simp [act]
      simp only [act, and_true]
      obtain ⟨v, read, activeV⟩ := isActiveAt_eq_true_iff.mp act
      have exits : getCurrentEpoch s < v.exitEpoch := by
        simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeV
        exact activeV.2
      -- The seat pass keeps the first records of the prune, which keeps those of `i`.
      obtain ⟨-, covers⟩ := seatPass_recordAt holds.2 (Nat.le_add_right _ _) live prunedOk
        seatedOk exitedOk
      exact (covers i).trans (prune_recordAt holds.1 prunedOk (getPreviousEpoch_le s) read exits)
    · obtain ⟨-, active'⟩ := (isAttestingValidator_iff.mp attesting)
      obtain ⟨v, read, -⟩ := isActiveAt_eq_true_iff.mp active'
      obtain ⟨w, read', -, same, -⟩ := kept.1 i.toNat v read
      simp only [balanceAt, read, read', Option.map_some, Option.getD_some, same]
    · exact frame.registryIndexable indexable
  intro holds indexable live
  obtain ⟨slot, attesting, effective, active, held⟩ := edge_core pq edge member seats holds live
  refine ⟨slot, attesting, effective, active, held, ?_⟩
  -- Every stage but the justification frames the registry; the justification keeps it.
  by_cases justification : stage = .justification
  · subst justification
    unfold BeaconState.RegistryIndexable at indexable ⊢
    rw [edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩]
    exact indexable
  · exact (edge.frame justification).registryIndexable indexable

/-- From PQ, the stages before the effective-balance updates keep the slot and the attesting set.

They also keep who is active at the current epoch.

The records must be kept, every position must fit 64 bits, and the epoch must be live. -/
theorem EpochTrace.attesting_eq_of_pq {pq : .pq ≤ fork} {stages : List EpochStage}
    {s t : BeaconState preset fork}
    (holds : RecordsKept s pq) (indexable : s.RegistryIndexable)
    (live : getCurrentEpoch s < FAR_FUTURE_EPOCH)
    (before : stages <+: EpochStage.stagesBefore .effectiveBalances)
    (trace : EpochTrace (EpochStage.action config checks) stages s t) :
    t.slot = s.slot ∧
      (∀ i, isAttestingValidator t pq i (getCurrentEpoch s) =
        isAttestingValidator s pq i (getCurrentEpoch s)) ∧
      ∀ p, isActiveAt t (getCurrentEpoch s) p = isActiveAt s (getCurrentEpoch s) p := by
  have kept := trace.transport (Kept pq) Kept.refl (fun one two => one.trans two)
    fun k member _ _ computed =>
      edge_kept pq (EpochStage.action_cases.mp computed) (before.subset member)
  obtain ⟨slot, attesting, -, active, -, -⟩ := kept holds indexable live
  exact ⟨slot, attesting, active⟩

/-- At the far-future epoch no validator attests, since none is active then. -/
private theorem not_attesting_far {pq : .pq ≤ fork} {s : BeaconState preset fork} {epoch : Epoch}
    (far : ¬ epoch < FAR_FUTURE_EPOCH) (i : ValidatorIndex) :
    isAttestingValidator s pq i epoch = false := by
  apply Bool.eq_false_iff.mpr
  intro attesting
  obtain ⟨-, active⟩ := isAttestingValidator_iff.mp attesting
  simp only [isActiveAt] at active
  cases found : s.validators.data[i.toNat]? with
  | none => simp [found] at active
  | some v =>
    simp only [found, Option.map_some, Option.getD_some, isActiveValidator, Bool.and_eq_true,
      decide_eq_true_eq] at active
    apply far
    refine UInt64.lt_of_lt_of_le active.2 (UInt64.le_iff_toNat_le.mpr ?_)
    have := v.exitEpoch.toNat_lt_size
    simp only [UInt64.size] at this
    change _ ≤ 2 ^ 64 - 1
    omega

/-- From PQ, the epoch stages before the effective-balance updates keep the total active balance.

The attesting set at the current epoch and the effective balance of each of its validators stay.

The records must be kept, and every position must fit 64 bits.

At the far-future epoch no validator attests, and both totals are the floor. -/
theorem EpochTrace.totalActive_eq_of_pq {pq : .pq ≤ fork} {stages : List EpochStage}
    {s t : BeaconState preset fork}
    (holds : RecordsKept s pq) (indexable : s.RegistryIndexable)
    (before : stages <+: EpochStage.stagesBefore .effectiveBalances)
    (trace : EpochTrace (EpochStage.action config checks) stages s t) :
    getTotalActiveBalance t = getTotalActiveBalance s := by
  by_cases live : getCurrentEpoch s < FAR_FUTURE_EPOCH
  · have kept := trace.transport (Kept pq) Kept.refl (fun one two => one.trans two)
      fun k member _ _ computed =>
        edge_kept pq (EpochStage.action_cases.mp computed) (before.subset member)
    obtain ⟨slot, attesting, effective, -, -, -⟩ := kept holds indexable live
    exact getTotalActiveBalance_eq_of_attesting pq slot attesting effective
  · -- Every stage keeps the slot, so the epoch stays the far future.
    have slot : t.slot = s.slot := EpochTrace.transport
      (R := fun a b : BeaconState preset fork => b.slot = a.slot) (fun _ => rfl)
      (fun one two => two.trans one)
      (fun _ _ _ _ computed => (EpochStage.action_cases.mp computed).slot_eq) trace
    refine getTotalActiveBalance_eq_of_attesting pq slot (fun i => ?_) (fun i attesting => ?_)
    · rw [not_attesting_far live, not_attesting_far live]
    · exact absurd attesting (by rw [not_attesting_far live]; decide)

/-- From PQ, the prune that opens the seat pass keeps what `KeptCore` keeps.

It drops only the records of validators that exited before the previous epoch. -/
private theorem prune_kept (pq : .pq ≤ fork) {s t : BeaconState preset fork}
    (prunedOk : pruneAttesterRecords s pq = .ok t) : KeptCore pq s t := by
  intro holds _
  obtain ⟨sub, -, -, slot, validators⟩ := pruneAttesterRecords_records prunedOk
  have active : ∀ p, isActiveAt t (getCurrentEpoch s) p = isActiveAt s (getCurrentEpoch s) p := by
    intro p
    simp only [isActiveAt, validators]
  have unique : AttesterRecords.Unique (records t pq) :=
    (show AttesterRecords.Unique (records s pq) from holds.1 pq).sublist sub
  refine ⟨slot, fun i => ?_, fun i _ => by simp only [balanceAt, validators], active,
    ⟨fun _ => unique, holds.2.of_kept (.of_data (congrArg (·.data) validators))
      fun r member => sub.subset member⟩⟩
  apply Bool.eq_iff_iff.mpr
  rw [isAttestingValidator_iff, isAttestingValidator_iff, active]
  by_cases act : isActiveAt s (getCurrentEpoch s) i.toNat = true
  case neg => simp [act]
  simp only [act, and_true]
  obtain ⟨v, read, activeV⟩ := isActiveAt_eq_true_iff.mp act
  have exits : getCurrentEpoch s < v.exitEpoch := by
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at activeV
    exact activeV.2
  exact prune_recordAt holds.1 prunedOk (getPreviousEpoch_le s) read exits

/-- From PQ, the prune that opens the seat pass has the total active balance of the epoch start.

The stages before the seat pass keep it, and so does the prune. Neither reads 64-bit positions.

The records must be kept. -/
theorem EpochTrace.prune_totalActive_of_pq {pq : .pq ≤ fork}
    {s seatIn pruned : BeaconState preset fork}
    (holds : RecordsKept s pq)
    (head : EpochTrace (EpochStage.action config checks) (EpochStage.stagesBefore .seats) s
      seatIn)
    (prunedOk : pruneAttesterRecords seatIn pq = .ok pruned) :
    getTotalActiveBalance pruned = getTotalActiveBalance s := by
  obtain ⟨-, -, -, prunedSlot, -⟩ := pruneAttesterRecords_records prunedOk
  have before : EpochStage.stagesBefore .seats <+: EpochStage.stagesBefore .effectiveBalances :=
    ⟨[.seats, .payments], rfl⟩
  by_cases live : getCurrentEpoch s < FAR_FUTURE_EPOCH
  · have kept := (head.transport (KeptCore pq) KeptCore.refl (fun one two => one.trans two)
      fun k member _ _ computed =>
        edge_core pq (EpochStage.action_cases.mp computed) (before.subset member)
          (by rintro rfl; exact absurd member (by decide))).trans
      (prune_kept pq prunedOk)
    obtain ⟨slot, attesting, effective, -, -⟩ := kept holds live
    exact getTotalActiveBalance_eq_of_attesting pq slot attesting effective
  · -- Every stage and the prune keep the slot, so the epoch stays the far future.
    have slot : pruned.slot = s.slot := prunedSlot.trans (EpochTrace.transport
      (R := fun a b : BeaconState preset fork => b.slot = a.slot) (fun _ => rfl)
      (fun one two => two.trans one)
      (fun _ _ _ _ computed => (EpochStage.action_cases.mp computed).slot_eq) head)
    refine getTotalActiveBalance_eq_of_attesting pq slot (fun i => ?_) (fun i attesting => ?_)
    · rw [not_attesting_far live, not_attesting_far live]
    · exact absurd attesting (by rw [not_attesting_far live]; decide)

/-- From PQ, an epoch reaches its effective-balance updates with the total of its start. -/
theorem processEpoch_totalActive_before_updates {pq : .pq ≤ fork} {s t : BeaconState preset fork}
    (holds : RecordsKept s pq) (indexable : s.RegistryIndexable)
    (computed : processEpoch config checks s = .ok t) :
    ∃ before, EpochTrace (EpochStage.action config checks)
        (EpochStage.stagesBefore .effectiveBalances) s before ∧
      getTotalActiveBalance before = getTotalActiveBalance s := by
  obtain ⟨before, -, head, -, -⟩ := processEpoch_cut .effectiveBalances computed
  exact ⟨before, head, head.totalActive_eq_of_pq holds indexable (List.prefix_refl _)⟩

end EthLib.Consensus
