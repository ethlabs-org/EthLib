module

public import EthLib.Consensus.Proofs.Transition.Totality.ReservePotential
public import EthLib.Consensus.Transition.Requests

/-!
# Controls for the charge of the reserve potential

Kernel-checked controls for two scenarios raised in review of the charge.

Each is a constructed PQ state at slot 80, epoch 10, on the minimal preset, window through epoch 15.

They are not runs from genesis; their state fields follow `review/pq-unit3-requests`.

`slash_exited_victim` slashes an exited validator that can still be slashed.

The proposer is a live compounding pending source, so the reward raises its stake, lift and share.

The charge still falls, since the victim's slash share leaves.

`chain_pass_drops_headroom` runs the pass on a chain `A → B → C → D` where only A is ready.

The pass removes the last edge into B, which drops B's headroom, and leaves C's rise unchanged.
-/

namespace EthLib.Consensus.ReservePotentialControl

open Base Uint64 Serialization.Ssz

/-- Credentials with a prefix byte. -/
def creds (prefixByte : UInt8) : Vector UInt8 32 := (Vector.replicate 32 0).set 0 prefixByte

/-- A validator with a key byte, a prefix, an effective balance, an exit and a withdrawal. -/
def val (key prefixByte : UInt8) (eb exit withdrawable : UInt64) : Validator :=
  ⟨⟨Vector.replicate 48 key⟩, creds prefixByte, eb, false, 0, 0, exit, withdrawable⟩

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
  blobKzgCommitments := ⟨#[], fun h => absurd h (by decide)⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A closed PQ state at slot 80, epoch 10, with given validators, balances and queue. -/
def mk (vs : Array Validator) (bs : Array UInt64) (queue : Array PendingConsolidation) :
    BeaconState Preset.minimal .pq where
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
  validators := .ofData vs (fun h => absurd h (by decide))
  balances := ⟨bs, fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨Array.replicate bs.size 0, fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨Array.replicate bs.size 0, fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨Array.replicate bs.size 0, fun h => absurd h (by decide)⟩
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
  pendingConsolidations := fun _ => ⟨queue, fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => anyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨#[]⟩


/-- A live compounding source with 100 ETH, pending into a target, and an exited victim.

The victim exited at epoch 5 and may withdraw at epoch 20, so it can still be slashed.

The source is the proposer of every slot. -/
def v0 : BeaconState Preset.minimal .pq :=
  mk #[val 9 2 100000000000 12 20, val 8 1 32000000000 5 20,
      val 7 2 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH]
    #[100000000000, 32000000000, 32000000000] #[⟨0, 2⟩]

/-- Slashing the exited victim pays the pending source as proposer, and the charge falls.

The source gains 7,812,500 Gwei in its stake and about as much in its lift.

The victim's share of 31,250,004 Gwei leaves, so the charge falls by 15,613,562 Gwei. -/
theorem slash_exited_victim :
    ∃ t, slashValidator Config.minimal v0 1 = .ok t ∧
      t.balances.data[0]? = some 100007812500 ∧
      slashShareAt v0 1 = 31250004 ∧ slashShareAt t 1 = 0 ∧
      reserveCharge Config.minimal (2 ^ 57) 15 v0 = 27021829973207364 ∧
      reserveCharge Config.minimal (2 ^ 57) 15 t = 27021829957593802 := by
  refine ⟨_, rfl, by decide, by decide, by decide, by decide, by decide⟩

#print axioms slash_exited_victim

/-- A chain `A → B → C → D` of compounding validators at 32, 64, 64 and 32 ETH.

Only A may withdraw by the next epoch, so the pass reads A only. -/
def w0 : BeaconState Preset.minimal .pq :=
  mk #[val 9 2 32000000000 5 9, val 8 2 64000000000 12 20, val 7 2 64000000000 13 20,
      val 6 2 32000000000 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH]
    #[32000000000, 64000000000, 64000000000, 32000000000] #[⟨0, 1⟩, ⟨1, 2⟩, ⟨2, 3⟩]

/-- The pass moves 32 ETH from A to B and removes the last edge into B.

The headroom of B drops to zero, the rise of C is unchanged, and the charge falls. -/
theorem chain_pass_drops_headroom :
    ∃ t, processPendingConsolidations w0 (by decide) = .ok t ∧
      (t.pendingConsolidations (by decide)).data.size = 2 ∧
      t.balances.data[1]? = some 96000000000 ∧
      chainRiseAt 15 w0 1 = 1984968750004 ∧ chainRiseAt 15 t 1 = 0 ∧
      chainRiseAt 15 t 2 = chainRiseAt 15 w0 2 ∧
      chainRises 15 w0 = 3969937500008 ∧ chainRises 15 t = 1984968750004 ∧
      reserveCharge Config.minimal (2 ^ 57) 15 w0 = 27025887936098008 ∧
      reserveCharge Config.minimal (2 ^ 57) 15 t = 27023934998598000 := by
  refine ⟨_, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

#print axioms chain_pass_drops_headroom

end EthLib.Consensus.ReservePotentialControl
