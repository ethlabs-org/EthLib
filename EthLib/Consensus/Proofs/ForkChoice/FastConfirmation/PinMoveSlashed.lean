module

public import EthLib.Consensus.Proofs.HonestBlockAttestationCap
public import EthLib.Consensus.Proofs.Transition.BlockLedger
public import EthLib.Consensus.Proofs.Transition.SlashedExit
import EthLib.Consensus.Proofs.Transition.SlashedFlags
import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.BlockCredits
-- The private laws that keep every slashed flag outside the slashings.
import all EthLib.Consensus.Proofs.Transition.SlashedExit
import all EthLib.Consensus.Proofs.Transition.BlockLedger

/-!
# Which validators one block can slash

From PQ a block slashes at most one validator for each proposer slashing.

An attester slashing needs two signatures of each validator that it slashes.

So the signature limit of a block bounds the attesters that it slashes.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base Uint64 BlockLedger

variable {preset : Preset} {config : Config} {checks : SignatureChecks} {fork : Fork}

/-- A step that newly slashes only validators that its start shows as slashable. -/
private def Fresh (s t : BeaconState preset fork) : Prop :=
  Lives s t ∧ RegistryLifecycle s t ∧ SlashedPersistence s t ∧ t.slot = s.slot ∧
    ∀ i, (slashedFlagAt t i).getD false = true → (slashedFlagAt s i).getD false = false →
      ∃ old, s.validators.data[i]? = some old ∧ Eligible (getCurrentEpoch s) old

private theorem Fresh.refl (s : BeaconState preset fork) : Fresh s s :=
  ⟨.refl s, .refl s, .refl s, rfl, fun i flag clean => by rw [flag] at clean; cases clean⟩

private theorem Fresh.trans {s t u : BeaconState preset fork} (one : Fresh s t)
    (two : Fresh t u) : Fresh s u := by
  refine ⟨one.1.trans two.1 one.2.1 two.2.2.1, one.2.1.trans two.2.1,
    one.2.2.1.trans two.2.2.1, two.2.2.2.1.trans one.2.2.2.1, fun i flag clean => ?_⟩
  cases middle : (slashedFlagAt t i).getD false with
  | true => exact one.2.2.2.2 i middle clean
  | false =>
    obtain ⟨old, found, eligible⟩ := two.2.2.2.2 i flag middle
    have epoch : getCurrentEpoch t = getCurrentEpoch s := by
      simp only [getCurrentEpoch, one.2.2.2.1]
    rw [epoch] at eligible
    exact one.1.back one.2.1 one.2.2.1 found eligible

private theorem Fresh.slash {s t : BeaconState preset fork} {index : ValidatorIndex}
    {v : Validator} {whistleblower : Option ValidatorIndex}
    (found : getValidator s index = .ok v)
    (slashable : isSlashableValidator v (getCurrentEpoch s) = true)
    (ok : slashValidator config s index whistleblower = .ok t) : Fresh s t := by
  have frame := frame_slashValidator ok
  refine ⟨lives_slashValidator ok, registryLifecycle_slashValidator ok, .of_frame frame.toFrame,
    frame.toFrame.slot, fun i flag clean => ?_⟩
  by_cases same : i = index.toNat
  · subst same
    exact ⟨v, getValidator_eq_ok_iff.mp found, eligible_of_slashable slashable⟩
  · rw [(slashValidator_slashedFlag ok).2 i same, clean] at flag
    cases flag

/-- **A validator that a block newly slashes was slashable at the block's start.** -/
theorem block_newly_slashed {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (gloas : .glamsterdam ≤ fork)
    (ok : processBlock config checks engine s block = .ok t) {i : ℕ}
    (flag : (slashedFlagAt t i).getD false = true)
    (clean : (slashedFlagAt s i).getD false = false) :
    (∃ old, s.validators.data[i]? = some old ∧ Eligible (getCurrentEpoch s) old) ∧
      ∃ v ∈ block.body.proposerSlashings.data.toList.map
          (·.signedHeader1.message.proposerIndex) ++
        block.body.attesterSlashings.data.toList.flatMap slashingIndices, v.toNat = i := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput ok
  have head := FlagsKept.operationsInput started
  obtain ⟨proposed, slashedState, attested, proposersOk, attestersOk, attestationsOk, rest⟩ :=
    processOperations_folds_of (fun a b => FlagsKept a b) (fun _ _ => rfl)
      (fun one two => one.trans two)
      (fun deposited => flagsLaws.processDeposit FlagsKept.keep deposited)
      (fun exited => flagsLaws.processVoluntaryExit exited)
      (fun changed => flagsLaws.processBlsToExecutionChange changed)
      (fun requested => flagsLaws.processExecutionRequests FlagsKept.keep requested)
      operated
  -- The steps after the slashings keep every flag.
  have tail : t.validators.data = last.validators.data := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      rfl
    · cases synced
      rfl
  have attestedSame : attested.validators.data = slashedState.validators.data :=
    foldlM_ok_rel (fun a b => b.validators.data = a.validators.data) (fun _ => rfl)
      (fun one two => by rw [two, one])
      (fun _ _ _ ok => congrArg (·.data) (processAttestation_registry ok).1) attestationsOk
  have marked : (slashedFlagAt slashedState i).getD false = true := by
    have kept := rest i
    simp only [slashedFlagAt, tail, attestedSame] at flag kept ⊢
    rw [← kept]
    exact flag
  have cleanInput : (slashedFlagAt input i).getD false = false := by rw [head i]; exact clean
  constructor
  · -- The steps before the slashings keep each slashable validator from the block's start.
    have proposedNew : Fresh input proposed :=
      foldlM_ok_rel Fresh Fresh.refl (fun one two => one.trans two)
        (fun _ _ _ ok => by
          obtain ⟨run, -⟩ := processProposerSlashing_steps ok
          exact Fresh.slash run.proposerOk run.slashable
            (slashValidator_of_processProposerSlashing ok)) proposersOk
    have slashingsNew : Fresh proposed slashedState :=
      foldlM_ok_rel Fresh Fresh.refl (fun one two => one.trans two)
        (fun _ _ _ ok => foldlM_slashIfSlashable_rel Fresh Fresh.refl
          (fun one two => one.trans two)
          (fun found slashable slashed => Fresh.slash found slashable slashed)
          (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) attestersOk
    obtain ⟨old, found, eligible⟩ :=
      (proposedNew.trans slashingsNew).2.2.2.2 i marked cleanInput
    have frame := (frame_operationsInput started).toFrame
    have epoch : getCurrentEpoch input = getCurrentEpoch s := by
      simp only [getCurrentEpoch, frame.slot]
    rw [epoch] at eligible
    obtain ⟨run, rfl⟩ := started.exists_run
    obtain ⟨livesParent, lifeParent⟩ :=
      livesLifecycle_processParentExecutionPayload (run.parentedOk gloas)
    -- After the parent's payload the registry stays until the operations.
    have afterParent : run.result.validators.data = run.parented.validators.data := by
      have h1 : run.headed.validators = run.parented.validators := by
        obtain ⟨_, _, same⟩ := processBlockHeader_eq run.headedOk
        rw [same]
      have h2 : run.executed.validators = run.headed.validators :=
        processBlockExecution_validators
          (run.executedOk (Nat.le_trans (by decide) gloas))
      have h3 : run.revealed.validators = run.executed.validators := by
        obtain ⟨_, same⟩ := processRandao_eq run.revealedOk
        rw [same]
      have h4 : run.result.validators.data = run.revealed.validators.data := by
        by_cases early : fork < .hegota
        · obtain ⟨_, _, rest⟩ := processEth1Data_eq (run.votedOk early)
          rw [← rest]
        · rw [StateBeforeOperationsRun.result, run.votedSkipped (Nat.le_of_not_lt early)]
      rw [h4, h3, h2, h1]
    exact (livesParent.of_data_right afterParent).back
      (lifeParent.trans (.of_data afterParent)) (.of_frame frame) found eligible
  · -- A validator that no slashing names keeps its flag.
    by_contra outside
    have away : ∀ v ∈ block.body.proposerSlashings.data.toList.map
          (·.signedHeader1.message.proposerIndex) ++
        block.body.attesterSlashings.data.toList.flatMap slashingIndices, v.toNat ≠ i :=
      fun v member same => outside ⟨v, member, same⟩
    have first : ∀ (slashings : List (ProposerSlashing fork)) (a b : BeaconState preset fork),
        (∀ sl ∈ slashings, sl.signedHeader1.message.proposerIndex.toNat ≠ i) →
        slashings.foldlM (processProposerSlashing config checks) a = .ok b →
        slashedFlagAt b i = slashedFlagAt a i := by
      intro slashings
      induction slashings with
      | nil => intro a b _ ok; cases ok; rfl
      | cons sl rest ih =>
        intro a b off ok
        rw [List.foldlM_cons] at ok
        obtain ⟨m, one, more⟩ := bind_ok_iff.mp ok
        rw [ih m b (fun x member => off x (.tail _ member)) more,
          slashedFlagAt_processProposerSlashing one i (off sl (.head _))]
    have second : ∀ (slashings : List (AttesterSlashing preset fork))
        (a b : BeaconState preset fork),
        (∀ sl ∈ slashings, ∀ v ∈ slashingIndices sl, v.toNat ≠ i) →
        slashings.foldlM (processAttesterSlashing config checks) a = .ok b →
        slashedFlagAt b i = slashedFlagAt a i := by
      intro slashings
      induction slashings with
      | nil => intro a b _ ok; cases ok; rfl
      | cons sl rest ih =>
        intro a b off ok
        rw [List.foldlM_cons] at ok
        obtain ⟨m, one, more⟩ := bind_ok_iff.mp ok
        rw [ih m b (fun x member => off x (.tail _ member)) more,
          slashedFlagAt_processAttesterSlashing one i (off sl (.head _))]
    rw [second _ _ _ (fun sl member v inside => away v (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨sl, member, inside⟩))) attestersOk,
      first _ _ _ (fun sl member => away _ (List.mem_append_left _
        (List.mem_map.mpr ⟨sl, member, rfl⟩))) proposersOk, cleanInput] at marked
    cases marked

/-- An attester slashing has at least two signatures for each validator that it slashes. -/
theorem slashingIndices_length (slashing : AttesterSlashing preset fork) :
    2 * (slashingIndices slashing).length ≤ slashing.attestation1.attestingIndices.data.size +
      slashing.attestation2.attestingIndices.data.size := by
  have sorted : (slashingIndices slashing).Nodup :=
    (sortedSet_sorted _).imp fun less => UInt64.ne_of_lt less
  have inside : ∀ v ∈ slashingIndices slashing,
      v ∈ slashing.attestation1.attestingIndices.data.toList ∧
        v ∈ slashing.attestation2.attestingIndices.data.toList := fun v member => by
    have := mem_sortedSet.mp member
    simpa using this
  have one := (sorted.subperm fun v member => (inside v member).1).length_le
  have two := (sorted.subperm fun v member => (inside v member).2).length_le
  simp only [Array.length_toList] at one two
  omega

/-- **From PQ, a block names few validators for a slashing.** -/
theorem block_slashed_length {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork} (pq : .pq ≤ fork)
    (ok : processBlock config checks engine s block = .ok t) :
    (block.body.proposerSlashings.data.toList.map (·.signedHeader1.message.proposerIndex) ++
        block.body.attesterSlashings.data.toList.flatMap slashingIndices).length ≤
      preset.MAX_PROPOSER_SLASHINGS.toNat +
        preset.MAX_ATTESTER_SLASHING_SIGNATURES_PER_BLOCK.toNat / 2 := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have signed := (slashingSignatureCount_le_of_processBlock pq ok).1
  obtain ⟨_, _, operated⟩ := processBlock_operations gloas ok
  obtain ⟨run, -⟩ := processOperations_steps_of_gloas gloas operated
  have proposers := block.body.proposerSlashings.size_le_limit
  have attesters : ∀ slashings : List (AttesterSlashing preset fork),
      2 * (slashings.flatMap slashingIndices).length ≤ slashingSignatureCount slashings := by
    intro slashings
    induction slashings with
    | nil => simp
    | cons sl rest ih =>
      have one := slashingIndices_length sl
      simp only [slashingSignatureCount, List.flatMap_cons, List.length_append, List.map_cons,
        List.sum_cons] at ih ⊢
      omega
  have := attesters block.body.attesterSlashings.data.toList
  simp only [List.length_append, List.length_map, Array.length_toList]
  omega

end EthLib.Consensus.PinMove
