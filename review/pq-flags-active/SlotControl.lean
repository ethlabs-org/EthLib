import EthLib.Consensus.Transition.StateTransition

/-!
# A constructed-state control for the flags at an epoch boundary from PQ

One closed PQ state `s0` on the minimal preset is at slot 87, the last slot of epoch 10.

`PQ_FORK_EPOCH` is 9.

It is a constructed state, not a run reached from genesis.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.

Validator 0 is a replaced signer: its activation epoch is 0 and its handover epoch is 5.

The handover epoch is kept in its eligibility epoch.

So it is handed over, yet active by the ordinary test, and it set all three flags in epoch 10.

Validators 1 to 8 are active signers at the largest effective balance.

At the end of epoch 10 the refill gives validator 0 the activation epoch 15.

Its flag becomes a flag of the previous epoch, 10, at a validator not active in it.

So the flags of `s0` sit only at active validators, and those after one slot do not.

`FlagsAt` is the body of `FlagsActive` in `Proofs/Transition/Totality/FlagsActive`.

It is written out because that module does not build on this base yet.

Once it does, `FlagsActive state ↔ FlagsAt state` holds by `Iff.rfl`.
-/

namespace EthLib.Consensus.PqFlagsSlotControl

open Base Uint64

/-- Flags set only at active validators: the body of `FlagsActive`. -/
def FlagsAt {fork : Fork} (state : BeaconState Preset.minimal fork) : Prop :=
  ∀ altair : .altair ≤ fork, ∀ (j : Nat) (flags : ParticipationFlags) (validator : Validator),
    state.validators.data[j]? = some validator → flags ≠ 0 →
      ((state.previousEpochParticipation altair).data[j]? = some flags →
        isActiveValidator validator (getPreviousEpoch state)) ∧
      ((state.currentEpochParticipation altair).data[j]? = some flags →
        isActiveValidator validator (getCurrentEpoch state))

/-- The minimal configuration, with PQ from epoch 9. -/
def controlConfig : Config := { Config.minimal with PQ_FORK_EPOCH := 9 }

/-- A replaced signer of 32 ETH, handed over at epoch 5, with no exit. -/
def handed : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, Vector.replicate 32 2, 32000000000, false, 5, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- An active signer at the largest effective balance, with no exit. -/
def signer (tag : UInt8) : Validator :=
  ⟨⟨Vector.replicate 48 tag⟩, Vector.replicate 32 2, 2048000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- A bid with no value, for the payload fields of the state. -/
def emptyBid : ExecutionPayloadBid Preset.minimal .pq where
  parentBlockHash := Vector.replicate 32 0
  parentBlockRoot := Vector.replicate 32 0
  blockHash := Vector.replicate 32 0
  prevRandao := Vector.replicate 32 0
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 86
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], fun h => absurd h (by decide)⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- The control state at slot 87, the last slot of epoch 10, with the given balances. -/
def controlState (balances : Array Gwei) (sized : balances.size = 9) :
    BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 87
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨86, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData (#[handed] ++ (Array.range 8).map fun i => signer (i.toUInt8 + 2))
    (fun h => absurd h (by decide))
  balances := ⟨balances, fun _ => by rw [sized]; decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨Array.replicate 9 0, fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[7] ++ Array.replicate 8 0, fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨Array.replicate 9 0, fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun h => absurd h.2 (by decide)
  nextSyncCommittee := fun h => absurd h.2 (by decide)
  latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 0
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], Nat.zero_le _⟩
  depositRequestsStartIndex := fun h => absurd h.2 (by decide)
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => emptyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩

/-- The control state: validator 0 and its flag, and eight signers. -/
def s0 : BeaconState Preset.minimal .pq :=
  controlState (#[32000000000] ++ Array.replicate 8 2048000000000) rfl

/-- What the control reads after the slot: the slot, and validator 0's activation and flag.

The flag is that of the previous epoch. -/
def reads (t : BeaconState Preset.minimal .pq) : Slot × Option Epoch × Option ParticipationFlags :=
  (t.slot, t.validators.data[0]?.map (·.activationEpoch),
    (t.previousEpochParticipation (by decide)).data[0]?)

/-- The kernel evaluates the slot, with its epoch transition.

Validator 0 is refilled at epoch 15, and its flag moves to the previous epoch. -/
theorem advanceSlot_reads :
    (advanceSlot controlConfig SignatureChecks.acceptAll s0).toOption.map reads =
      some (88, some 15, some 7) := by
  decide +kernel

/-- Constructed state: the flags of `s0` sit only at active validators. -/
theorem flagsAt_s0 : FlagsAt s0 := by
  intro _ j flags validator found nonzero
  match j, found with
  | 0, found =>
    have first : s0.validators.data[0]? = some handed := by decide +kernel
    obtain rfl : validator = handed := Option.some.inj (found.symm.trans first)
    exact ⟨fun flagged => by cases flagged; exact absurd rfl nonzero, fun _ => by decide⟩
  | j + 1, _ =>
    -- Every other flag is unset.
    refine ⟨fun flagged => absurd ?_ nonzero, fun flagged => absurd ?_ nonzero⟩
    · have read : (Array.replicate 9 (0 : ParticipationFlags))[j + 1]? = some flags := flagged
      simp only [Array.getElem?_replicate] at read
      split at read <;> cases read
      rfl
    · have read : (#[7] ++ Array.replicate 8 (0 : ParticipationFlags))[j + 1]? = some flags :=
        flagged
      rw [Array.getElem?_append_right (by simp)] at read
      simp only [Array.getElem?_replicate] at read
      split at read <;> cases read
      rfl

/-- Constructed state: the slot succeeds and leaves a previous flag at an inactive validator. -/
theorem advanceSlot_breaks_flagsAt :
    FlagsAt s0 ∧ ∃ t, advanceSlot controlConfig SignatureChecks.acceptAll s0 = .ok t ∧
      ¬ FlagsAt t := by
  refine ⟨flagsAt_s0, ?_⟩
  have value := advanceSlot_reads
  cases computed : advanceSlot controlConfig SignatureChecks.acceptAll s0 with
  | error e =>
    rw [computed] at value
    cases value
  | ok t =>
    rw [computed] at value
    simp only [Except.toOption, Option.map_some, Option.some.injEq, reads, Prod.mk.injEq] at value
    obtain ⟨slot, read, flagged⟩ := value
    obtain ⟨validator, found, activation⟩ := Option.map_eq_some_iff.mp read
    refine ⟨t, rfl, fun holds => ?_⟩
    have active := (holds (by decide) 0 7 _ found (by decide)).1 flagged
    have previous : getPreviousEpoch t = 10 := by
      simp only [getPreviousEpoch, getCurrentEpoch, slot]
      rfl
    rw [previous] at active
    simp only [isActiveValidator, activation, Bool.and_eq_true, decide_eq_true_eq] at active
    exact absurd active.1 (by decide)

/-- The validator of the control is handed over and flagged in the epoch that ends.

So the slot is the exception `SlotExcepted` that `FlagsActive.of_advanceSlot_except` names. -/
theorem handed_flagged :
    PqDeposits.replaced handed = true ∧ handed.activationEligibilityEpoch ≤ getCurrentEpoch s0 ∧
      isActiveValidator handed (getCurrentEpoch s0) = true ∧
      (s0.currentEpochParticipation (by decide)).data[0]? = some 7 := by
  decide

end EthLib.Consensus.PqFlagsSlotControl
