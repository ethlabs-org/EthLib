import EthLib.Consensus.Proofs.Transition.PqRegistrations
import EthLib.Consensus.Transition.UpgradeMerge

/-!
# The PQ merge can retarget a pending consolidation onto a target that cannot activate

This is the control for pq-orbit-swarm task 350.

It checks the case behind the retargeted-consolidation term of `pinDeepAllowance`.

The merge is `merge_consolidation_registrations` (PQ fork.md :222–247 at 196f71028).

Its targets come from `get_consolidation_targets` (:91–122), which does not check activity.

The state `heze` is a constructed minimal Heze state at slot 80, not a run from genesis.

Its three validators have compounding credentials that name one address:

- validator 0, `queuedSource`, is the source of the pending consolidation `(0, 1)`.
  It is active and has an exit (epoch 20).
- validator 1, `mergedSource`, is the target of that consolidation.
  It is active with 20 ETH and has no exit.
  Its registration is a consolidation entry that names the key of validator 2.
- validator 2, `pendingHolder`, is pending: its activation and eligibility epochs are unassigned.
  It has 1 ETH and a key registration.

The merge consolidates 1 into 2, and moves the consolidation `(0, 1)` to `(0, 2)`.

- `registers_pending`: the Heze registration accepts a key for validator 2 while it is pending.
- `eligible`: `heze` satisfies `RegisteredValidatorsEligible`.
  So the registration facts of a run do not exclude a pending key holder.
- `retarget_pending`: the merged queue is `[(0, 2)]`.
  Validator 2 then has 21 ETH, its activation epoch is unassigned, and it cannot join the queue.

Validator 2 joins the activation queue only once its effective balance reaches 32 ETH.

That takes a top-up deposit, or the landing of `(0, 2)` at validator 0's withdrawable epoch.

Until then the consolidation `(0, 2)` stays in the queue with a target that is not active.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.PendingTargetControl

open Base Uint64 Serialization.Ssz

/-- Compounding credentials that name the address `10…10`. -/
def credentials : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => if i.val = 0 then 2 else if i.val < 12 then 0 else 10

/-- The address that the credentials name. -/
def address : ExecutionAddress := Vector.replicate 20 10

/-- The source of the pending consolidation: active, with an exit at epoch 20. -/
def queuedSource : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, credentials, 32000000000, false, 0, 0, 20, 276,
    Validator.zeroKey, Validator.zeroKey⟩

/-- The target of the pending consolidation: active with 20 ETH, with no exit. -/
def mergedSource : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, credentials, 20000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey⟩

/-- A key holder with 1 ETH that has not joined the activation queue. -/
def pendingHolder : Validator :=
  ⟨⟨Vector.replicate 48 7⟩, credentials, 1000000000, false, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey⟩

/-- The key registration of validator 2: its first byte is not zero, so it is no consolidation. -/
def keyData : Vector UInt8 72 := Vector.replicate 72 3

/-- Consolidation PQ data: the zero prefix of 24 bytes, then the BLS key of validator 2. -/
def consolidationData : Vector UInt8 72 :=
  Vector.ofFn fun i : Fin 72 => if i.val < 24 then 0 else 7

/-- A bid with no value, to fill the bid field of the state. -/
def anyBid : ExecutionPayloadBid Preset.minimal .hegota where
  parentBlockHash := Vector.replicate 32 9
  parentBlockRoot := Vector.replicate 32 4
  blockHash := Vector.replicate 32 1
  prevRandao := Vector.replicate 32 5
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 79
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], Nat.zero_le _⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A sync committee with one repeated key. -/
def committee : SyncCommittee Preset.minimal :=
  ⟨Vector.replicate _ ⟨Vector.replicate 48 3⟩, ⟨Vector.replicate 48 3⟩⟩

/-- A closed Heze state at slot 80 with the pending consolidation `(0, 1)`.

It holds the given registrations. -/
def stateWith (registrations : Array ValidatorPQRegistration) :
    BeaconState Preset.minimal .hegota where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨70, 1, Vector.replicate 32 6, Vector.replicate 32 0,
    Vector.replicate 32 8⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 4))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[queuedSource, mergedSource, pendingHolder] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000, 20000000000, 1000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun _ => .of committee
  nextSyncCommittee := fun _ => .of committee
  latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 9
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], Nat.zero_le _⟩
  depositRequestsStartIndex := fun h => absurd h.2 (by decide)
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 20
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 20
  pendingDeposits := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingConsolidations := fun _ => ⟨#[⟨0, 1⟩], fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => anyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], Nat.zero_le _⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨registrations⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  builderPreregistrations := fun h => absurd h (by decide)
  attestingSets := fun h => absurd h (by decide)
  coreEntryBalance := fun h => absurd h (by decide)

/-- `heze` before validator 2 registers: no registrations. -/
def unregistered : BeaconState Preset.minimal .hegota := stateWith #[]

/-- `heze` with both registrations, written at slot 0, the finalized slot. -/
def heze : BeaconState Preset.minimal .hegota :=
  stateWith #[⟨2, keyData, 0⟩, ⟨1, consolidationData, 0⟩]

/-- Validator 2's request to register its key, from the address of its credentials. -/
def request : ValidatorPQRegistrationRequest := ⟨address, pendingHolder.pubkey, keyData⟩

/-- The Heze registration accepts validator 2's key while validator 2 is pending.

It checks only that the validator has no exit and has execution credentials from the address. -/
theorem registers_pending :
    (processValidatorPqRegistrationRequest unregistered ⟨by decide, by decide⟩ request).map
        (fun s => (s.validatorPqRegistrations ⟨by decide, by decide⟩).data) =
      .ok #[⟨2, keyData, 80⟩] ∧
      pendingHolder.activationEpoch = FAR_FUTURE_EPOCH ∧
      pendingHolder.activationEligibilityEpoch = FAR_FUTURE_EPOCH := by
  refine ⟨?_, rfl, rfl⟩
  have h : (match processValidatorPqRegistrationRequest unregistered ⟨by decide, by decide⟩ request
      with
      | .ok s => decide ((s.validatorPqRegistrations ⟨by decide, by decide⟩).data =
          #[⟨2, keyData, 80⟩])
      | .error _ => false) = true := by
    decide +kernel
  revert h
  cases processValidatorPqRegistrationRequest unregistered ⟨by decide, by decide⟩ request <;>
    simp [Except.map]

#print axioms registers_pending

/-- `heze` satisfies `RegisteredValidatorsEligible`, with validator 2 pending. -/
theorem eligible : RegisteredValidatorsEligible heze ⟨by decide, by decide⟩ := by
  refine ⟨fun r member => ?_, by decide +kernel⟩
  have : r = ⟨2, keyData, 0⟩ ∨ r = ⟨1, consolidationData, 0⟩ := by
    simpa [heze, stateWith] using member
  rcases this with rfl | rfl
  · exact ⟨pendingHolder, rfl, rfl, by decide⟩
  · exact ⟨mergedSource, rfl, rfl, by decide⟩

#print axioms eligible

/-- The state after the merge, or `heze` if the merge fails. -/
def merged : BeaconState Preset.minimal .hegota :=
  match mergeConsolidationRegistrations heze with
  | .ok state => state
  | .error _ => heze

/-- The merge of `heze` succeeds and gives `merged`. -/
theorem merged_ok : mergeConsolidationRegistrations heze = .ok merged := by
  -- `Except` here has no `DecidableEq`, so the kernel decides that the result is `ok`.
  have h : (match mergeConsolidationRegistrations heze with
      | .ok _ => true | .error _ => false) = true := by
    decide +kernel
  unfold merged
  revert h
  cases mergeConsolidationRegistrations heze <;> simp

/-- The merged state's validator 2. -/
def holderAfter : Validator := merged.validators.data[2]?.getD pendingHolder

/-- The merge moves the consolidation `(0, 1)` to `(0, 2)`.

Validator 2 then has 21 ETH and no activation epoch, and it cannot join the activation queue. -/
theorem retarget_pending :
    mergeConsolidationRegistrations heze = .ok merged ∧
      (merged.pendingConsolidations (by decide)).data = #[⟨0, 2⟩] ∧
      holderAfter.effectiveBalance = 21000000000 ∧
      holderAfter.activationEpoch = FAR_FUTURE_EPOCH ∧
      isEligibleForActivationQueue Preset.minimal .pq holderAfter = false := by
  refine ⟨merged_ok, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

#print axioms retarget_pending

end EthLib.Consensus.PendingTargetControl
