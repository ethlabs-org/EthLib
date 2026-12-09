import EthLib.Consensus.Proofs.Accessors
import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# A PQ cap off the increment grid breaks alignment at the PQ upgrade

Arbitrary-state control for the PQ conjunct of `MaxEffectiveBalancesAligned` (r663, 8a4e).

`halfCap` is minimal (1 ETH increment, Electra cap 2048 ETH) with a PQ cap of 2048.5 ETH.

`CapOrder.pq` and the two-byte bound of `CapOrder.pqStored` still hold; its alignment does not.

The Heze state `pre` is at slot 80, epoch 10. It is not a run from genesis.

- 0 (`source`): `0x01` credentials, 9 ETH. One consolidation entry, naming 1.
- 1 (`target1`): compounding, the same address, 2040 ETH, and a key entry.

The merge gives 1 a balance of 2049 ETH (`setTargetEffectiveBalance`, UpgradeMerge).

Its effective balance becomes min(2049, 2048.5) = 2048.5 ETH: a remainder of 0.5 ETH.

- `old_aligned`: the three conjuncts before r663 hold for `halfCap`.
- `pq_unaligned`: the fourth does not.
- `pre_aligned`: `EffectiveBalancesAligned pre`.
- `merge_result`: the merged effective balances, in the kernel.
- `upgrade_unaligned`: every PQ state that `upgradeToPq` gives from `pre` is not aligned.
  So `UpgradeFrame.aligned` with the old premise is false.
  That the upgrade succeeds here is not checked.
- `standard_aligned`: the new premise holds for mainnet and minimal.
-/

namespace EthLib.Consensus.AlignedCapControl

open Base Uint64 Serialization.Ssz

/-- The minimal preset with a PQ cap of 2048.5 ETH. -/
abbrev halfCap : Preset := { Preset.minimal with MAX_EFFECTIVE_BALANCE_PQ := 2048500000000 }

/-- The three conjuncts before r663 hold. -/
theorem old_aligned :
    halfCap.MAX_EFFECTIVE_BALANCE % halfCap.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
      halfCap.MIN_ACTIVATION_BALANCE % halfCap.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
      halfCap.MAX_EFFECTIVE_BALANCE_ELECTRA % halfCap.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  decide

#print axioms old_aligned

/-- The PQ cap is off the grid, but above the Electra cap and within two bytes of increments. -/
theorem pq_unaligned :
    halfCap.MAX_EFFECTIVE_BALANCE_PQ % halfCap.EFFECTIVE_BALANCE_INCREMENT ≠ 0 ∧
      halfCap.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ halfCap.MAX_EFFECTIVE_BALANCE_PQ ∧
      halfCap.MAX_EFFECTIVE_BALANCE_PQ.toNat / halfCap.EFFECTIVE_BALANCE_INCREMENT.toNat <
        2 ^ 16 := by
  decide

#print axioms pq_unaligned

/-- A bid with no value, at Heze. -/
def hezeBid : ExecutionPayloadBid halfCap .hegota where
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
  blobKzgCommitments := ⟨#[], by decide⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A sync committee with one repeated key. -/
def committee : SyncCommittee halfCap :=
  ⟨Vector.replicate _ ⟨Vector.replicate 48 3⟩, ⟨Vector.replicate 48 3⟩⟩

/-- Execution credentials with type byte `kind`, no stored cap, and address bytes 2. -/
def credentials (kind : UInt8) : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => if i.val = 0 then kind else if i.val < 12 then 0 else 2

/-- The source: `0x01` credentials, 9 ETH. -/
def source : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, credentials 1, 9000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- A compounding target with key `key`, the source's address, 2040 ETH. -/
def target (key : UInt8) : Validator :=
  ⟨⟨Vector.replicate 48 key⟩, credentials 2, 2040000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

def target1 : Validator := target 2

/-- Consolidation data naming the validator with key `key`. -/
def consolidation (key : UInt8) : Vector UInt8 64 :=
  Vector.ofFn fun i : Fin 64 => if i.val < 16 then 0 else key

/-- A key entry for 1, then a consolidation entry of 0 naming 1. -/
def registrations : Array ValidatorPQRegistration :=
  #[⟨1, Vector.replicate 64 7⟩, ⟨0, consolidation 2⟩]

/-- The Heze state before the upgrade. -/
def pre : BeaconState halfCap .hegota where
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
  validators := .ofData #[source, target1]
    (fun h => absurd h (by decide))
  balances := ⟨#[9000000000, 2040000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], by decide⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0], by decide⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0], by decide⟩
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
  pendingDeposits := fun _ => ⟨#[], by decide⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], by decide⟩
  pendingConsolidations := fun _ => ⟨#[], by decide⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => hezeBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], by decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨registrations⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  attesterRecords := fun h => absurd h (by decide)

/-- Each effective balance of `pre` is a whole number of increments. -/
theorem pre_aligned : EffectiveBalancesAligned pre := by
  intro validator member
  simp [pre] at member
  rcases member with rfl | rfl <;> decide

#print axioms pre_aligned

/-- The merge: 1 has 2049 ETH on 2048.5 ETH of effective balance. -/
theorem merge_result :
    (mergeConsolidationRegistrations pre).toOption.map (fun m =>
      (m.balances.data.toList, m.validators.data.toList.map (·.effectiveBalance))) =
      some ([0, 2049000000000], [0, 2048500000000]) := by
  decide +kernel

#print axioms merge_result

/-- Every upgrade of `pre` to PQ leaves 1 with an effective balance off the grid. -/
theorem upgrade_unaligned (config : Config) (post : BeaconState halfCap .pq)
    (ok : upgradeToPq config pre = .ok post) : ¬ EffectiveBalancesAligned post := by
  intro holds
  obtain ⟨m, -, merged, -, -⟩ := upgradeToPq_merged ok
  have facts := merge_result
  rw [merged] at facts
  simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at facts
  obtain ⟨-, effective⟩ := facts
  have assigned := upgradeToPq_validators ok merged
  have size : m.validators.data.size = 2 := by
    simpa using congrArg List.length effective
  obtain ⟨outSize, -⟩ := computeValidators_spec assigned
  have inM : 1 < m.validators.data.size := by omega
  have inOut : 1 < post.validators.data.size := by omega
  obtain ⟨-, -, sameEffective, -⟩ := computeValidators_kept assigned 1 inM inOut
  have mEffective : m.validators.data[1].effectiveBalance = 2048500000000 := by
    have := congrArg (·[1]?) effective
    simpa [List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem inM] using this
  have whole := holds _ (Array.getElem_mem inOut)
  rw [sameEffective, mEffective] at whole
  revert whole
  decide

#print axioms upgrade_unaligned

/-- The new premise holds for both standard presets. -/
theorem standard_aligned :
    MaxEffectiveBalancesAligned Preset.mainnet ∧ MaxEffectiveBalancesAligned Preset.minimal :=
  ⟨maxEffectiveBalancesAligned_mainnet, maxEffectiveBalancesAligned_minimal⟩

#print axioms standard_aligned

end EthLib.Consensus.AlignedCapControl
