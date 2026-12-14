import PqRing.Model

/-!
# Control: a full core swaps its smallest validator for a higher-ranked entrant

Kernel-checked control for `enter_core` and the loop of `update_core` (`admitEntrants`).

It checks them against consensus-specs 0ea9ee01d pq/beacon-chain.md (`enter_core`, `update_core`).

It guards the fix in b2679e563.

Before that fix, the full-core branch of `enterCore` returned the shortened core.

That core lacked the entrant.

One constructed PQ state on the minimal preset, not a run from genesis.

The configuration is minimal with `CORE_SIZE = 2`, so a core of two is full.

Validators 0 and 1 hold the core with 32 and 2048 ETH; validator 2 is the entrant with 64 ETH.

- `enterCore_swaps`: entering 2 into the full core `[0, 1]` gives a core with 2 and without 0.
  That core has size 2, and `canEnterCore` admits 2.
- `admitEntrants_swaps`: with a budget of 100 ETH, the loop admits 2 in place of 0.
  It keeps nothing (`none`, so `core_entry_balance` is reset to 0).
- `admitEntrants_freeSeat`: with a core of one and a budget of 64 ETH, 2 takes the free seat.
  Nothing is kept, since a free seat is charged to the budget (b46f3d41e).
- `admitEntrants_freeSeat_waits`: with the same free seat and a budget of 32 ETH, 2 waits.
  The core is unchanged, and the budget is kept for it (b46f3d41e).
- `admitEntrants_waits`: with a budget of 10 ETH, 2 waits, and the core is unchanged.
  The budget is kept for it.
-/

namespace EthLib.Consensus.Ring.EnterCoreControl

open Base Uint64 Serialization.Ssz

/-- An active, non-exiting validator with effective balance `b` Gwei and a fixed key byte. -/
def validatorWith (key : UInt8) (b : Gwei) : Validator :=
  ⟨⟨Vector.replicate 48 key⟩, Vector.replicate 32 2, b, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey, 0⟩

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

/-- A PQ state at slot 80 with three registered validators: 32, 2048 and 64 ETH. -/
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
  validators := .ofData #[validatorWith 7 32000000000, validatorWith 8 2048000000000,
    validatorWith 9 64000000000] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000, 2048000000000, 64000000000], fun h => absurd h (by decide)⟩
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
  -- A PQ state reads no registration list, so the slot of each entry is a placeholder.
  validatorPqRegistrations := fun _ =>
    ⟨#[⟨0, 0, Vector.replicate _ (1 : UInt8), 0, 0⟩, ⟨1, 1, Vector.replicate _ (2 : UInt8), 0, 0⟩,
      ⟨2, 2, Vector.replicate _ (3 : UInt8), 0, 0⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  builderPreregistrations := fun _ => ⟨#[]⟩
  attestingSets := fun _ => Vector.replicate _ default
  coreEntryBalance := fun _ => 0

/-- The ring over `s0`: every set empty, no accumulated budget. -/
def ring : RingState Preset.minimal := initialRingState s0

/-- A ring configuration with a core of two seats. -/
def config : RingConfig := ⟨2, 2 ^ 11⟩

/-- Entering 2 into the full core `[0, 1]`: 2 is in, 0 is out, and the size stays 2.

`canEnterCore` admits 2. -/
theorem enterCore_swaps :
    (do
      let admitted ← canEnterCore config ring [0, 1] 2
      let core ← enterCore config ring [0, 1] 2
      return (admitted, core.contains 2, core.contains 0, core.length)).toOption =
      some (true, true, false, 2) := by
  decide +kernel

/-- The loop with a budget of 100 ETH swaps 2 for 0 and keeps no budget. -/
theorem admitEntrants_swaps :
    (admitEntrants config ring [0, 1] [2] 100000000000).toOption.map
        (fun (core, waiting) => (core.contains 2, core.contains 0, core.length, waiting)) =
      some (true, false, 2, none) := by
  decide +kernel

/-- A free seat: with the core `[0]` and a budget of 64 ETH, 2 enters (spec b46f3d41e).

Nothing is kept. -/
theorem admitEntrants_freeSeat :
    (admitEntrants config ring [0] [2] 64000000000).toOption.map
        (fun (core, waiting) => (core.contains 2, core.contains 0, core.length, waiting)) =
      some (true, true, 2, none) := by
  decide +kernel

/-- A free seat does not fill at no charge (spec b46f3d41e).

With the core `[0]` and a budget of 32 ETH, 2 waits and the budget is kept for it. -/
theorem admitEntrants_freeSeat_waits :
    (admitEntrants config ring [0] [2] 32000000000).toOption =
      some ([0], some 32000000000) := by
  decide +kernel

/-- The loop with a budget of 10 ETH keeps the core and the budget for the waiting entrant. -/
theorem admitEntrants_waits :
    (admitEntrants config ring [0, 1] [2] 10000000000).toOption =
      some ([0, 1], some 10000000000) := by
  decide +kernel

end EthLib.Consensus.Ring.EnterCoreControl
