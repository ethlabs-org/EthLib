import EthLib.Consensus.AttestingSets

/-!
# From PQ an orbit redraw drops a source attester with no exit

Arbitrary-state control for the ReceiverExits form (#13/7570172559), on pq-ring 0e16fd056.

Its pin is 48c8fb1c7, which reads every epoch through the ring.

`receiverWindowExitsNear_of_sourceOnParentChain` has a near exit bound.

It charges the source stake that a window epoch omits to the stake whose exit is due.

That stake is `exitReserveWithin`.

`source` is a constructed minimal PQ state at slot 80, epoch 10, not a run from genesis.

It has three active validators of 32 ETH each, none with an exit.

Its ring has `ATTESTING_SET_EPOCHS = 3` slots.

They hold the sets of epochs 10 and 11, and slot 0 holds the set of epoch 12, with no members:

- epoch 10: core `[0]`, orbit `[1]`;
- epoch 11: core `[0]`, orbit `[2]`, as a fresh orbit draw gives.

- `redraw_drops`: validator 1 attests at epoch 10 and not at epoch 11.
  Its exit epoch is `FAR_FUTURE_EPOCH`.
  So the window epoch 11 omits 32 ETH of source stake while no exit is due.
  Then "omitted stake ≤ exits due" fails (obstruction 2).
- `source_cannot_read_ahead`: the source reads epoch 12, two after its own, as `[]`.
  The set of epoch 12 in slot 0 has an empty core and orbit (obstruction 1).

- `draws`: the library's own `computeOrbitIndices` draws `[2]` for epoch 12 and `[1]` for 13.
  It has `ORBIT_SIZE = 1` and the candidates `[1, 2]` on `source`.
  The per-epoch seed alone moves the draw, with every mix equal and nothing else changed.
  So redraws like the one written into the ring above are what the spec's draw produces.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.OrbitRedrawControl

open Base Uint64 Serialization.Ssz

/-- An attesting set of `epoch` with the given core and orbit, drawn from one candidate. -/
def setOf (epoch : Epoch) (core orbit : List ValidatorIndex) : AttestingSet Preset.minimal :=
  ⟨epoch, ⟨core.toArray.extract 0 1, by simp; exact Nat.le_trans (Nat.min_le_left _ _) (by decide)⟩,
    ⟨orbit.toArray.extract 0 1, by simp; exact Nat.le_trans (Nat.min_le_left _ _) (by decide)⟩, 1⟩

/-- An active, non-exiting validator with effective balance `b` Gwei and a fixed key byte. -/
def validatorWith (key : UInt8) (b : Gwei) : Validator :=
  ⟨⟨Vector.replicate 48 key⟩, Vector.replicate 32 2, b, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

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

/-- The source: a PQ state at slot 80, epoch 10, with three active validators and no exit. -/
def source : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[validatorWith 7 32000000000, validatorWith 8 32000000000,
    validatorWith 9 32000000000] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000, 32000000000, 32000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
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
    ⟨#[⟨0, Vector.replicate 64 1⟩, ⟨1, Vector.replicate 64 2⟩, ⟨2, Vector.replicate 64 3⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attestingSets := fun _ => #v[setOf 12 [] [], setOf 10 [0] [1], setOf 11 [0] [2]]
  coreEntryBalance := fun _ => 0

/-- The source holds the sets of epochs 10 and 11. -/
theorem reads :
    getAttestingSet source (by decide) 10 = .ok (setOf 10 [0] [1]) ∧
      getAttestingSet source (by decide) 11 = .ok (setOf 11 [0] [2]) := by
  have one : (getAttestingSet source (by decide) 10).toOption = some (setOf 10 [0] [1]) := by
    decide +kernel
  have two : (getAttestingSet source (by decide) 11).toOption = some (setOf 11 [0] [2]) := by
    decide +kernel
  constructor
  · revert one
    cases getAttestingSet source (by decide) 10 <;> simp [Except.toOption]
  · revert two
    cases getAttestingSet source (by decide) 11 <;> simp [Except.toOption]

/-- Validator 1 attests at the source's epoch 10, not at epoch 11, and has no exit. -/
theorem redraw_drops :
    (1 : ValidatorIndex) ∈ getActiveValidatorIndices source 10 ∧
      (1 : ValidatorIndex) ∉ getActiveValidatorIndices source 11 ∧
      (source.validators.data[1]?.map (·.exitEpoch)) = some FAR_FUTURE_EPOCH := by
  have pq : Fork.pq ≤ Fork.pq := by decide
  refine ⟨?_, ?_, by decide +kernel⟩ <;>
    simp only [getActiveValidatorIndices, pq, ↓reduceDIte, reads.1, reads.2,
      AttestingSet.members, List.mem_mergeSort, setOf] <;> decide

#print axioms redraw_drops

/-- The source reads the epoch two after its own as empty. -/
theorem source_cannot_read_ahead : getActiveValidatorIndices source 12 = [] := by
  decide +kernel

#print axioms source_cannot_read_ahead

/-- The minimal configuration with an orbit of one validator. -/
def orbitOfOne : Config := { Config.minimal with ORBIT_SIZE := 1 }

/-- The orbit draw over the candidates `[1, 2]` takes 2 at epoch 12 and 1 at epoch 13. -/
theorem draws :
    (computeOrbitIndices orbitOfOne source 12 [1, 2]).toOption = some [2] ∧
      (computeOrbitIndices orbitOfOne source 13 [1, 2]).toOption = some [1] := by
  decide +kernel

#print axioms draws

end EthLib.Consensus.OrbitRedrawControl
