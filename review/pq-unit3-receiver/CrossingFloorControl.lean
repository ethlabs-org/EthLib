import EthLib.Consensus.Transition.UpgradePq
import EthLib.Consensus.Transition.EpochUpdates

/-!
# Across the PQ upgrade the first update lowers an effective balance to a stored cap below it

Crossing control for the old floor of `Run.effectiveAt_ge_of_balanceFloor` (r604), for the
b002504af pin. Spec 01c5c8943, an older ancestor of b002504af with the reserve-era cap rule,
reads the cap differently. It is a constructed control, not a run counterexample. The states are constructed: a Heze state at slot 80, epoch 10, with epoch 10
finalized, on the minimal preset, and the PQ state that the upgrade's validator and record
computations give. They are not a run from
genesis, and the upgrade is run through `computeValidators` and `computeAttesterRecords`, not
through `processUpgrades`; the template is `CapAboveControl` (work/caspar/pq-d296-cap-controls).

V is registered, compounding, with bytes 1 and 2 of its credentials storing 64 ETH. That credential
pattern is admissible through a new-key deposit: the deposit contract, then a Fulu deposit
request, then Heze `apply_pending_deposit`, which verifies the signature over the full credentials,
then Electra `get_validator_from_deposit`, which stores them verbatim. It is not a top-up rewrite,
and the whole fixture is not shown reachable. V has 100 ETH effective and 102 ETH.

- `heze_cap`: at Heze V's cap is 2048 ETH, so the reference of 100 ETH meets the old premise.
- `upgrade_keeps` and `upgrade_seats`: the upgrade keeps V and gives it a seat.
- `pq_lowers`: after the upgrade V's cap is 64 ETH, and the first PQ update lowers its effective
  balance from 100 ETH to 64 ETH while its balance stays at 102 ETH.
- `capFloor_not_lowered`: with pq-cl's cap-floor candidate 671d9d0e1, a stored cap below 2048 ETH
  read as 2048 ETH, the same update raises the effective balance from 100 ETH to 102 ETH, so it
  stays at least the reference. The candidate is not in the model; `capFloor` writes it
  here, and the update is the model's `updatedEffectiveBalance` with that cap.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.CrossingFloorControl

open Base Uint64 Serialization.Ssz

instance : Inhabited Validator :=
  ⟨⟨⟨Vector.replicate 48 0⟩, Vector.replicate 32 0, 0, false, 0, 0, 0, 0⟩⟩

/-- Compounding credentials with address `0x0a…0a` and `cap` ETH in bytes 1 and 2. -/
def credentials (cap : Nat) : Bytes32 :=
  Vector.ofFn fun i : Fin 32 =>
    if i.val = 0 then 2 else if i.val = 1 then (cap % 256).toUInt8
    else if i.val = 2 then (cap / 256).toUInt8 else if i.val < 12 then 0 else 10

/-- A key registration of `index` with PQ data `7…7`. -/
def keyOf (index : ValidatorIndex) : ValidatorPQRegistration := ⟨index, Vector.replicate 64 7⟩

/-- A bid with no value, at Heze. -/
def hezeBid : ExecutionPayloadBid Preset.minimal .hegota where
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

/-- A bid with no value, at PQ. -/
def pqBid : ExecutionPayloadBid Preset.minimal .pq :=
  { hezeBid with blobKzgCommitments := ⟨#[], Nat.zero_le _⟩ }

/-- A sync committee with one repeated key. -/
def committee : SyncCommittee Preset.minimal :=
  ⟨Vector.replicate _ ⟨Vector.replicate 48 3⟩, ⟨Vector.replicate 48 3⟩⟩

/-- A closed Heze state at slot 80, epoch 10 finalized, with the registry, balances and
registrations given. -/
def hezeWith (vs : Array Validator) (bs : Array Gwei) (regs : Array ValidatorPQRegistration) :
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
  validators := .ofData vs (fun h => absurd h (by decide))
  balances := ⟨bs, fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨bs.map fun _ => 0, fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨bs.map fun _ => 0, fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨bs.map fun _ => 0, fun h => absurd h (by decide)⟩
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
  latestExecutionPayloadBid := fun _ => hezeBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], Nat.zero_le _⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨regs⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  attesterRecords := fun h => absurd h (by decide)

/-- A closed PQ state at slot 80, epoch 10, with the registry, balances, records and
registrations given. -/
def pqWith (vs : Array Validator) (bs : Array Gwei) (records : Array AttesterRecord)
    (regs : Array ValidatorPQRegistration) : BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 10⟩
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
  previousEpochParticipation := fun _ => ⟨bs.map fun _ => 0, fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨bs.map fun _ => 0, fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨bs.map fun _ => 0, fun h => absurd h (by decide)⟩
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
  latestExecutionPayloadBid := fun _ => pqBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], Nat.zero_le _⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨regs⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨records⟩

/-- The one record of a seat for validator 0, as the upgrade writes it. -/
def seat0 : Array AttesterRecord := #[⟨0, GENESIS_EPOCH, FAR_FUTURE_EPOCH⟩]

/-! ## A stored cap of 64 ETH across the upgrade -/

/-- V: registered, compounding, stored cap 64 ETH, 100 ETH effective. -/
def floored : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, credentials 64, 100000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- The Heze state: V with 102 ETH, registered with a key. -/
def pre : BeaconState Preset.minimal .hegota :=
  hezeWith #[floored] #[102000000000] #[keyOf 0]

/-- At Heze V's cap is 2048 ETH, above the 100 ETH reference. -/
theorem heze_cap :
    withdrawalMaxEffectiveBalance Preset.minimal .hegota floored = 2048000000000 := by
  decide +kernel

#print axioms heze_cap

/-- The upgrade keeps V as it is. -/
theorem upgrade_keeps : computeValidators (2 ^ 14) pre = .ok #[floored] := by
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have h : (match computeValidators (2 ^ 14) pre with
      | .ok x => decide (x = #[floored]) | .error _ => false) = true := by
    decide +kernel
  revert h
  cases computeValidators (2 ^ 14) pre <;> simp

#print axioms upgrade_keeps

/-- The upgrade gives V a seat. -/
theorem upgrade_seats : computeAttesterRecords 1 pre = .ok seat0 := by
  -- The kernel does not reduce `mergeSort`; the one candidate is already in order.
  simp only [computeAttesterRecords, pqSignerIndices]
  rw [List.mergeSort_of_pairwise]
  all_goals first | decide +kernel | rfl

#print axioms upgrade_seats

/-- The PQ state after the upgrade, with the registry and records of the upgrade. -/
def post : BeaconState Preset.minimal .pq :=
  pqWith #[floored] #[102000000000] seat0 #[keyOf 0]

/-- After the upgrade V holds a seat and its cap is 64 ETH; the first update lowers its effective
balance from 100 ETH to 64 ETH, and its balance stays at 102 ETH. -/
theorem pq_lowers :
    hasSeat post (by decide) 0 = true ∧
      withdrawalMaxEffectiveBalance Preset.minimal .pq floored = 64000000000 ∧
      (processEffectiveBalanceUpdates post).map
          (fun s => (s.validators.data.map (·.effectiveBalance), s.balances.data)) =
        .ok (#[64000000000], #[102000000000]) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have h : (match (processEffectiveBalanceUpdates post).map
        (fun s => (s.validators.data.map (·.effectiveBalance), s.balances.data)) with
      | .ok x => decide (x = (#[64000000000], #[102000000000]))
      | .error _ => false) = true := by
    decide +kernel
  revert h
  cases (processEffectiveBalanceUpdates post).map
      (fun s => (s.validators.data.map (·.effectiveBalance), s.balances.data)) <;> simp

#print axioms pq_lowers

/-- pq-cl's cap-floor candidate 671d9d0e1: a compounding stored cap below 2048 ETH reads as
2048 ETH. -/
def capFloor (v : Validator) : Gwei :=
  if hasCompoundingWithdrawalCredential v then
    max (withdrawalMaxEffectiveBalance Preset.minimal .pq v)
      Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA
  else withdrawalMaxEffectiveBalance Preset.minimal .pq v

/-- With the cap floor, the same update raises the effective balance from 100 ETH to 102 ETH, so
it is not lowered below the 100 ETH reference. -/
theorem capFloor_not_lowered :
    capFloor floored = 2048000000000 ∧
      updatedEffectiveBalance Preset.minimal (capFloor floored) 102000000000 100000000000 =
        .ok 102000000000 := by
  refine ⟨by decide +kernel, ?_⟩
  have h : (match updatedEffectiveBalance Preset.minimal (capFloor floored) 102000000000
      100000000000 with
      | .ok x => decide (x = 102000000000) | .error _ => false) = true := by
    decide +kernel
  revert h
  cases updatedEffectiveBalance Preset.minimal (capFloor floored) 102000000000 100000000000 <;>
    simp

#print axioms capFloor_not_lowered

end EthLib.Consensus.CrossingFloorControl
