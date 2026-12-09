import EthLib.Consensus.Transition.StateTransition

/-!
# From PQ, a state holds the attesting sets of three epochs only

Arbitrary-state control for MarginDrift's `attestingKept_four` (lane E, #13/7569081253), on the
minimal preset. One constructed PQ state `s0` at epoch `c = 10` holds the sets of `c - 1`, `c` and
`c + 1`, each with validator 1 as its core, in the ring of `ATTESTING_SET_EPOCHS = 3` slots. It is
not a run from genesis.

- `held_window`: validator 1 attests at epochs 9, 10 and 11 in `s0`.
- `gap_two_not_held`, `gap_four_not_held`: the slots of `c + 2` and `c + 4` hold the sets of 9
  and 11, so their reads return no set (`attestingSetNotHeld`).
- `gap_two_differs`: so nobody attests at `c + 2` in `s0`. In `s1`, the same registry at epoch
  12 with the set of 12 written (as the update at epoch 10 writes it), validator 1 attests at 12.
  The two reads that `attestingKept_four` equates differ at gap 2.
-/

namespace EthLib.Consensus.AttestingGapControl

open Base Uint64 Serialization.Ssz

/-- An active validator with 32 ETH. -/
def seated : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- The attesting set of an epoch with validator 1 as its core and no orbit. -/
def setOf (epoch : Epoch) : AttestingSet Preset.minimal :=
  ⟨epoch, ⟨#[1], by decide⟩, ⟨#[], Nat.zero_le _⟩, 0⟩

/-- A bid with no value, to fill the bid field of the state. -/
def anyBid : ExecutionPayloadBid Preset.minimal .pq where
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

/-- A PQ state at slot 80, epoch 10. Validator 1 is active and is the core of the held sets of
epochs 9, 10 and 11, at positions `9 % 3 = 0`, `10 % 3 = 1` and `11 % 3 = 2`. -/
def s0 : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[seated, seated] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000, 32000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun h => absurd h.2 (by decide)
  nextSyncCommittee := fun h => absurd h.2 (by decide)
  latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 9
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
  latestExecutionPayloadBid := fun _ => anyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], Nat.zero_le _⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ =>
    ⟨#[⟨0, Vector.replicate 64 1⟩, ⟨1, Vector.replicate 64 2⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attestingSets := fun _ => #v[setOf 9, setOf 10, setOf 11]
  coreEntryBalance := fun _ => 0

/-- `s0` two epochs on, at slot 96, epoch 12, with the set of 12 in the slot `12 % 3 = 0`. -/
def s1 : BeaconState Preset.minimal .pq :=
  { s0 with slot := 96, attestingSets := fun _ => #v[setOf 12, setOf 10, setOf 11] }

/-- Validator 1 attests at each epoch that `s0` holds. -/
theorem held_window :
    getActiveValidatorIndices s0 9 = [1] ∧ getActiveValidatorIndices s0 10 = [1] ∧
      getActiveValidatorIndices s0 11 = [1] := by
  decide +kernel

/-- The slot of `c + 2` holds the set of `c - 1`, so the read of `c + 2` returns no set (it fails
with `attestingSetNotHeld`). -/
theorem gap_two_not_held :
    (readCircular (n := Preset.minimal.ATTESTING_SET_EPOCHS) (s0.attestingSets (by decide))
        12).toOption = some (setOf 9) ∧
      (getAttestingSet s0 (by decide) 12).toOption = none := by
  decide +kernel

/-- The slot of `c + 4` holds the set of `c + 1`, so the read of `c + 4` returns no set. -/
theorem gap_four_not_held :
    (readCircular (n := Preset.minimal.ATTESTING_SET_EPOCHS) (s0.attestingSets (by decide))
        14).toOption = some (setOf 11) ∧
      (getAttestingSet s0 (by decide) 14).toOption = none := by
  decide +kernel

/-- At gap 2 the two reads differ: nobody attests at 12 in `s0`, and validator 1 does in `s1`. -/
theorem gap_two_differs :
    getActiveValidatorIndices s0 12 = [] ∧ getActiveValidatorIndices s1 12 = [1] := by
  decide +kernel

end EthLib.Consensus.AttestingGapControl

