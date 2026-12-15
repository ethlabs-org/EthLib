import EthLib.Consensus.Transition.EpochUpdates

/-!
# The source state of the orbit-redraw control, and the draws of its ring

This file holds the constructed state of `OrbitRedrawControl`, for pq-orbit-swarm task 355.

It checks that each set in the source's ring is the set that the orbit draw gives.

It also runs the PQ attesting-set update of epoch 11 on the source.

The configuration is the minimal one with an orbit of one validator, and the minimal core size.

`OrbitRedrawControl` states what the control shows and what it does not.

Each kernel evaluation of a draw needs about 2 GB of memory.

So each draw is a theorem of its own, and the window facts are in a file of their own.
-/

namespace EthLib.Consensus.OrbitRedrawControl

open Base Uint64 Serialization.Ssz

/-- A list of indices, as the indices of an attesting set when it fits the bound. -/
def indicesOf (indices : List ValidatorIndex) : AttestingSetIndices Preset.minimal :=
  if fits : indices.toArray.size ≤ Preset.minimal.ATTESTING_SET_LIMIT.toNat then
    ⟨indices.toArray, fits⟩
  else ⟨#[], Nat.zero_le _⟩

/-- The attesting set of `epoch` with the given core and orbit, drawn from `count` candidates. -/
def setOf (epoch : Epoch) (core orbit : List ValidatorIndex) (count : UInt64) :
    AttestingSet Preset.minimal :=
  ⟨epoch, indicesOf core, indicesOf orbit, count⟩

/-- An active validator of 32 ETH with a fixed key byte, and exit epoch `exit`. -/
def validatorWith (key : UInt8) (exit : Epoch) : Validator :=
  ⟨⟨Vector.replicate 48 key⟩, Vector.replicate 32 2, 32000000000, false, 0, 0, exit,
    if exit = FAR_FUTURE_EPOCH then FAR_FUTURE_EPOCH else exit + 256, Validator.zeroKey,
    Validator.zeroKey, 0⟩

/-- A bid with no value, at PQ. -/
def anyBid : ExecutionPayloadBid Preset.minimal .pq where
  parentBlockHash := Vector.replicate 32 9
  parentBlockRoot := Vector.replicate 32 4
  blockHash := Vector.replicate 32 1
  prevRandao := Vector.replicate 32 5
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 87
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], Nat.zero_le _⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- The source: a minimal PQ state at slot 88, the first slot of epoch 11, with three validators.

Each has 32 ETH and is active from genesis.

Validator 1 has no exit; validators 0 and 2 have exit epoch 1000.

The finalized epoch is 9, so epoch 11 is not in an inactivity leak.

Every RANDAO mix is the same, so the seeds of two epochs differ only by the epoch.

Its ring holds the sets of epochs 10, 11 and 12, each at the position of its epoch modulo 3.

Each has an empty core and the orbit that `drawn_10` to `drawn_12` check. -/
def source : BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 88
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 1, 0⟩
  latestBlockHeader := ⟨70, 1, Vector.replicate 32 6, Vector.replicate 32 0,
    Vector.replicate 32 8⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 4))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[validatorWith 7 1000, validatorWith 8 FAR_FUTURE_EPOCH,
    validatorWith 9 1000] (fun h => absurd h (by decide))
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
  finalizedCheckpoint := ⟨9, Vector.replicate 32 0⟩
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
  validatorPqRegistrations := fun h => absurd h.2 (by decide)
  builderPqRegistrations := fun h => absurd h.2 (by decide)
  validatorPreregistrations := fun _ => ⟨#[]⟩
  builderPreregistrations := fun _ => ⟨#[]⟩
  attestingSets := fun _ => #v[setOf 12 [] [0] 3, setOf 10 [] [2] 3, setOf 11 [] [1] 3]
  coreEntryBalance := fun _ => 0

/-- The minimal configuration with an orbit of one validator.

`CORE_SIZE` stays the minimal 6144.

The core stays empty all the same: validator 1, the only candidate with no exit, is never funded.

Its 32 ETH exceeds the entry budget, which `entrant_unfunded` checks.

From pq-orbit 5f07d0fe8 that budget is the exit churn, at least `MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA`.

The minimal 64 ETH would fund validator 1, so the control lowers that floor to 1 ETH. -/
def small : Config :=
  { Config.minimal with ORBIT_SIZE := 1, MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA := 1000000000 }

/-- The set of epoch 10 in the source's ring is the set the draw gives for that epoch.

It has an empty core and the orbit drawn from the candidates `[0, 1, 2]`. -/
theorem drawn_10 :
    (computeAttestingSet small source 10 [] [0, 1, 2]).toOption = some (setOf 10 [] [2] 3) := by
  decide +kernel

#print axioms drawn_10

/-- The set of epoch 11 in the source's ring is the set the draw gives for that epoch. -/
theorem drawn_11 :
    (computeAttestingSet small source 11 [] [0, 1, 2]).toOption = some (setOf 11 [] [1] 3) := by
  decide +kernel

#print axioms drawn_11

/-- The set of epoch 12 in the source's ring is the set the draw gives for that epoch. -/
theorem drawn_12 :
    (computeAttestingSet small source 12 [] [0, 1, 2]).toOption = some (setOf 12 [] [0] 3) := by
  decide +kernel

#print axioms drawn_12

/-- The source after the PQ attesting-set update of epoch 11, or the source if the update fails.

`redrawn_ok` shows that it does not fail. -/
def redrawn : BeaconState Preset.minimal .pq :=
  match processAttestingSetUpdate small source (by decide) with
  | .ok state => state
  | .error _ => source

/-- The update of epoch 11 succeeds and gives `redrawn`. -/
theorem redrawn_ok : processAttestingSetUpdate small source (by decide) = .ok redrawn := by
  -- `Except` here has no `DecidableEq`, so the kernel decides that the result is `ok`.
  have h : (match processAttestingSetUpdate small source (by decide) with
      | .ok _ => true | .error _ => false) = true := by
    decide +kernel
  unfold redrawn
  revert h
  cases processAttestingSetUpdate small source (by decide) <;> simp

#print axioms redrawn_ok

/-- What the control reads of a state's ring and of validator 1.

It reads the epochs of the three sets the ring holds, and the members of epochs 11, 12 and 13.

It also reads validator 1's exit epoch. -/
def readRing (state : BeaconState Preset.minimal .pq) :
    List Epoch × List ValidatorIndex × List ValidatorIndex × List ValidatorIndex × Option Epoch :=
  ((state.attestingSets (by decide)).toList.map (·.epoch), getActiveValidatorIndices state 11,
    getActiveValidatorIndices state 12, getActiveValidatorIndices state 13,
    state.validators.data[1]?.map (·.exitEpoch))

/-- The core of the set of epoch 13 in a state, and the entry budget the state keeps. -/
def readCore (state : BeaconState Preset.minimal .pq) : Option (List ValidatorIndex) × Gwei :=
  ((getAttestingSet state (by decide) 13).toOption.map (·.core.data.toList),
    state.coreEntryBalance (by decide))

/-- The update writes the set of epoch 13 over the set of epoch 10, at position 13 modulo 3.

That set is the drawn orbit `[0]`, without validator 1.

The sets of epochs 11 and 12 stay, and validator 1 still has no exit. -/
theorem redrawn_ring :
    readRing redrawn = ([12, 13, 11], [1], [0], [0], some FAR_FUTURE_EPOCH) := by
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have h : (match (processAttestingSetUpdate small source (by decide)).map readRing with
      | .ok x => decide (x = ([12, 13, 11], [1], [0], [0], some FAR_FUTURE_EPOCH))
      | .error _ => false) = true := by
    decide +kernel
  unfold redrawn
  revert h
  cases processAttestingSetUpdate small source (by decide) <;> simp [Except.map]

#print axioms redrawn_ring

/-- The core of epoch 13 is empty, and the update keeps the unspent entry budget of 2 ETH. -/
theorem redrawn_core : readCore redrawn = (some [], 2000000000) := by
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have h : (match (processAttestingSetUpdate small source (by decide)).map readCore with
      | .ok x => decide (x = (some [], 2000000000))
      | .error _ => false) = true := by
    decide +kernel
  unfold redrawn
  revert h
  cases processAttestingSetUpdate small source (by decide) <;> simp [Except.map]

#print axioms redrawn_core

/-- The core entry budget of epoch 11 is 2 ETH, below validator 1's 32 ETH.

So the core update admits no entrant, and the core stays empty at the minimal `CORE_SIZE`. -/
theorem entrant_unfunded :
    (getCoreEntryChurnLimit small source).toOption = some 2000000000 ∧
      source.validators.data[1]?.map (·.effectiveBalance) = some 32000000000 := by
  decide +kernel

#print axioms entrant_unfunded

end EthLib.Consensus.OrbitRedrawControl
