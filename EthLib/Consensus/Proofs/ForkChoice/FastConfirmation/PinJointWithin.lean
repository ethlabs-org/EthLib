module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointRun
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBranchDrift
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.Network
import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# The PQ pin's drift and ledger bridge, jointly, for the honest calls

`PinJointWithin` takes the calls and branches of `BridgeFits`.

It takes the voters of `PinBranchDriftWithin`.

Within depth 4 the drift and the bridge together are at most the branches' kept ends.

The ends are at the joint weights, and the cohort's uplift at `pinCohortCoeff`.

`pinJointWithin_of_run` proves it from PQ.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

section Execution

variable {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- The drift and the ledger bridge of a call, jointly, at most its branches' weighted kept ends.

Take the calls and the branches of `BridgeFits` and the voters of `PinBranchDriftWithin`.

Some runs from the split to the call and to the counted state bound the drift and the bridge.

The bound is the call's turnover and the branches' kept rises and falls at the joint weights.

The cohort's uplift adds `pinCohortCoeff` times itself.

Drops to lowered maxima add twelve times the finalized state's excess and the bridge's bound. -/
def PinJointWithin (g : ForkedBeaconState preset) (last : ℕ) : Prop :=
  ∀ (pq : .pq ≤ fork), ∀ u ∈ J, ∀ n (node : ForkChoiceNode)
    (pulled anc fin : BeaconState preset fork)
    (target : Checkpoint),
    (e.world n).time ≤ last →
    ((e.world n).state u).getHead config = .ok node →
    ((e.world n).state u).getPulledUpHeadState config node.root = .ok pulled →
    ((e.world n).state u).getCurrentTarget config node.root = .ok target →
    ((e.world n).state u).blockStates[target.root]? = some anc →
    (getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch →
      ((e.world n).state u).blockStates[anc.finalizedCheckpoint.root]? = some fin) →
    (anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch anchorState → fin = anchorState) →
    ∀ w ∈ J, ∀ k (root : Root) (base counted split : BeaconState preset fork),
    (e.world k).time ≤ last →
    ((e.world k).state w).blockStates[root]? = some base →
    (counted = base ∨ ∃ slot, processSlots config checks base slot = .ok counted) →
    Nonempty (Run config checks g ⟨fork, fin⟩) →
    Nonempty (Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) →
    anc.finalizedCheckpoint.epoch ≤ getCurrentEpoch split →
    getCurrentEpoch pulled ≤ getCurrentEpoch counted →
    (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1 →
    pinDepth pulled fin ≤ 4 →
    (∀ v ∈ heldCoreSets split pq ∪ heldCoreSets pulled pq,
      (slashedFlagAt pulled v.toNat).getD false = false) →
    (∀ v ∈ heldCoreSets split pq ∪ heldCoreSets counted pq,
      (slashedFlagAt counted v.toNat).getD false = false) →
    ∀ voters : Finset ValidatorIndex,
    (∀ v ∈ voters, v ∈ J ∧ v ∈ coreSetAt pulled pq (getCurrentEpoch pulled) ∧
      (slashedFlagAt counted v.toNat).getD false = false) →
    ∀ (updatesA updatesB : List (BeaconState preset fork))
      (departedA slashedA departedB slashedB : Finset ValidatorIndex),
    PinBranchUpdates config checks pq split pulled updatesA →
    PinBranchUpdates config checks pq split counted updatesB →
    PinCreditsClassified pq split pulled updatesA departedA slashedA →
    PinCreditsClassified pq split counted updatesB departedB slashedB →
    ∃ (runA : Run config checks ⟨fork, split⟩ ⟨fork, pulled⟩)
      (runB : Run config checks ⟨fork, split⟩ ⟨fork, counted⟩),
      ((3 * stake (fun v => balanceAt counted v.toNat) (quorumVoters counted \ voters) +
          3 * stake (fun v => balanceAt pulled v.toNat) voters +
          2 * stake (pinPrice split pulled fin) (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (pinPrice split pulled fin) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          coreTurnoverAt (pinPrice split pulled fin) pulled pq : ℕ) : ℤ) +
        pinLedgerBridge config pq (pinPrice split pulled fin) updatesA updatesB
          (departedA ∪ slashedA) (departedB ∪ slashedB) ≤
      ((2 * stake (fun v => balanceAt counted v.toNat)
            (coreSetAt counted pq (getCurrentEpoch counted)) +
          stake (fun v => balanceAt pulled v.toNat) (coreSetAt pulled pq (getCurrentEpoch pulled)) +
          3 * stake (pinPrice split pulled fin) (quorumVoters counted \ voters) +
          3 * stake (pinPrice split pulled fin) voters + pinTurnover pulled pq : ℕ) : ℤ) +
        ((PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.keptRise)
            PinJointRun.jointRiseA runA +
          PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.falls)
            (PinJointRun.jointFallA
              ((getCurrentEpoch pulled).toNat - (getCurrentEpoch split).toNat)) runA +
          PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.keptRise)
            (PinJointRun.jointRiseB
              ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat)) runB +
          PinBranchDrift.runEndPartWeighted config fin (getCurrentEpoch pulled + 1) (·.falls)
            (PinJointRun.jointFallB
              ((getCurrentEpoch counted).toNat - (getCurrentEpoch split).toNat)) runB +
          pinCohortCoeff (pinDepth pulled fin) * pinUplift split pulled fin : ℕ) : ℤ) +
        ((12 * StakeFall.registrySweepExcess ⟨fork, fin⟩ + pinBridgeBound pulled fin : ℕ) : ℤ)

/-- **From PQ, the joint drift and bridge of each honest call within depth 4.**

The split's epoch starts at a boundary state.

Every state of a branch up to the call's epoch has its registry within the limit.

So `PinJointRun.jointDrift_le_keptEnds` applies to the call.

Every input is one of the PQ headline's. -/
theorem pinJointWithin_of_run {anchor : Store preset fork} {g : ForkedBeaconState preset}
    {horizon : Epoch} {last : ℕ} (pq : .pq ≤ fork) (genesis : Genesis config checks g)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (initial : ∀ x ∈ J, e.start x = anchor)
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
    (room : AnchorRegistryRoom preset anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    (long : 1 < preset.SLOTS_PER_EPOCH) (exitWindow : preset.SeedLookaheadAtLeastThree)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 3 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (ringWindow : RingWindow preset) (delays : config.UpgradeDelayFits)
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (quarter : 4 * preset.downwardBand ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (aligned : MaxEffectiveBalancesAligned preset) (params : IzarAlignment preset .pq) :
    PinJointWithin (e := e) g last := by
  obtain rfl : fork = .pq := PinBranchDrift.eq_pq_of_le pq
  intro pq' u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk finHeld
    finAnchor w receiver k root base counted split timeK held reach ⟨toFin⟩ ⟨fromFin⟩
    finalized laterE near shallow cleanA cleanB voters voting updatesA updatesB departedA
    slashedA departedB slashedB branchA branchB creditsA creditsB
  have twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp long
    simp only [UInt64.toNat_one] at this
    omega
  -- The caller's store reaches the anchor, and its epoch bounds the call's.
  have forward := e.forwardReachableWith (anchorState := anchorState) (anchorBlock := anchorBlock)
    (fun a member => (initial a member) ▸ Store.ForwardReachableWith.anchor anchored) n u caller
  have pulledInside : getCurrentEpoch pulled ≤ horizon := by
    have parsed := pulledOk
    simp only [Store.getPulledUpHeadState, bind_ok_iff] at parsed
    obtain ⟨_, _, storeEpoch, epochOk, _⟩ := parsed
    rw [forward.forwardReachable.pulledUpHeadState_epoch (by omega) epochOk pulledOk]
    exact bounded u caller n storeEpoch time epochOk
  -- The anchor runs to the finalized state, so to the split.
  have toFinA : Nonempty (Run config checks ⟨.pq, anchorState⟩ ⟨.pq, fin⟩) := by
    by_cases later : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch
    · exact forward.reachable.nonempty_run_of_blockState forward.blockStatesFromParents
        (fun next member => by simp [Config.nextFork] at member) (finHeld later)
    · rw [finAnchor (UInt64.not_lt.mp later)]
      exact ⟨.nil⟩
  obtain ⟨anchorToFin⟩ := toFinA
  have anchorSplit : getCurrentEpoch anchorState ≤ getCurrentEpoch split :=
    currentEpoch_le_of_chainSteps (anchorToFin.append fromFin).chainSteps
  -- The split's epoch starts at a boundary state, right after its transition.
  obtain ⟨b, slotB, epochB, banded, ⟨toB⟩, ⟨toSplit⟩⟩ :=
    PinBranchDrift.boundary_of_run genesis bands caps activation (toFin.append fromFin)
      (Nat.le_refl _) (UInt64.lt_of_lt_of_le upgraded anchorSplit)
  have startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat := by
    have zero : b.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      rw [← UInt64.toNat_mod, slotB, UInt64.toNat_zero]
    rw [getCurrentEpoch_toNat, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero zero)]
  -- The epochs of the call, as numbers.
  have finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  obtain ⟨toPulled, -⟩ := PinJointRun.branch_witness pq' branchA
  have splitPulled : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch pulled).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toPulled.chainSteps)
  have pulledCounted : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch counted).toNat :=
    UInt64.le_iff_toNat_le.mp laterE
  have smallP := PinBranchDrift.epoch_twice_lt twoSlots pulled
  have epochBNat : (getCurrentEpoch b).toNat = (getCurrentEpoch split).toNat :=
    congrArg UInt64.toNat epochB
  have depth : (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat ≤ 4 := shallow
  have three : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := exitWindow
  have WNat : (getCurrentEpoch pulled + 1).toNat = (getCurrentEpoch pulled).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    omega
  have fixedB : (getCurrentEpoch pulled + 1) ≤ activityFixedEpoch b := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, WNat]
    omega
  have fixedS : (getCurrentEpoch pulled + 1) ≤ activityFixedEpoch split := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, WNat]
    omega
  have fixedFin : (getCurrentEpoch pulled + 1) ≤ activityFixedEpoch fin := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, WNat]
    omega
  -- Each state from the finalized one up to the call's epoch has its registry within the limit.
  have within : ∀ z : ForkedBeaconState preset, Nonempty (Run config checks ⟨.pq, fin⟩ z) →
      (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch pulled).toNat →
        z.state.RegistryWithinLimit :=
    fun ⟨f, z⟩ ⟨run⟩ le => by
      -- The run from the finalized state stays at PQ, the anchor's fork.
      obtain rfl : f = .pq :=
        PinBranchDrift.eq_pq_of_le (fork_le_of_chainSteps run.chainSteps)
      exact Run.registryWithinLimit_of_room (anchorState := anchorState) (anchorToFin.append run)
        (UInt64.le_trans (UInt64.le_iff_toNat_le.mpr le) pulledInside) fun _ => room
  exact PinJointRun.jointDrift_le_keptEnds genesis bands (by omega) caps activation ringWindow
    delays order quarter aligned params twoSlots toB toSplit banded startSlot epochB.symm fixedB
    fixedS fixedFin toFin fromFin (by unfold pinDepth; omega) finSplit pulledCounted near (by omega)
    within pq' voters (fun v member => (voting v member).2.1) cleanA cleanB branchA branchB creditsA
    creditsB

end Execution

end EthLib.Consensus.Models.Network
