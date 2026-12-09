import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# A merged target above the upward band, on a preset with a narrow band

Arbitrary-state control for the `bands` premise of `Hysteresis.upgrade` (#13, L8's form, r645).

`tight` is the minimal preset with an upward multiplier of 1: its upward band is a quarter of an
increment, below `EFFECTIVE_BALANCE_INCREMENT - 1`, so `IncrementWithinUpwardBand` fails.

The Heze state `pre` is at slot 80, epoch 10. It is not a run from genesis.

- 0 (`source`): `0x01` credentials, 32 ETH of effective balance on 32.999999999 ETH.
  One consolidation entry, naming 1.
- 1 (`target1`): compounding, the same address, 1000 ETH, and a key entry.

The merge gives 1 a balance of 1032.999999999 ETH and an effective balance of 1032 ETH, its
balance in whole increments. That is 1 ETH − 1 Gwei above, more than the quarter-ETH band.

- `pre_bands`: `Hysteresis pre`.
- `narrow`: `¬ tight.IncrementWithinUpwardBand`.
- `merge_result`: the merged balances, effective balances and credentials, in the kernel.
- `upgrade_breaks`: every PQ state that `upgradeToPq` gives from `pre` fails `HysteresisUnraised`
  at 1. That the upgrade succeeds here is not checked.
-/

namespace EthLib.Consensus.IncrementBandControl

open Base Uint64 Serialization.Ssz

/-- The minimal preset with an upward band of a quarter of an increment. -/
abbrev tight : Preset := { Preset.minimal with HYSTERESIS_UPWARD_MULTIPLIER := 1 }

/-- The increment is above the upward band. -/
theorem narrow : ¬ tight.IncrementWithinUpwardBand := by decide

#print axioms narrow

/-- A bid with no value, at Heze. -/
def hezeBid : ExecutionPayloadBid tight .hegota where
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
def committee : SyncCommittee tight :=
  ⟨Vector.replicate _ ⟨Vector.replicate 48 3⟩, ⟨Vector.replicate 48 3⟩⟩

/-- Execution credentials with type byte `kind`, no stored cap, and address bytes 2. -/
def credentials (kind : UInt8) : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => if i.val = 0 then kind else if i.val < 12 then 0 else 2

/-- The source: `0x01` credentials, 32 ETH. -/
def source : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, credentials 1, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- A compounding target with key `key`, the source's address, 1000 ETH. -/
def target (key : UInt8) : Validator :=
  ⟨⟨Vector.replicate 48 key⟩, credentials 2, 1000000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

def target1 : Validator := target 2

/-- Consolidation data naming the validator with key `key`. -/
def consolidation (key : UInt8) : Vector UInt8 64 :=
  Vector.ofFn fun i : Fin 64 => if i.val < 16 then 0 else key

/-- A key entry for 1, then a consolidation entry of 0 naming 1. -/
def registrations : Array ValidatorPQRegistration :=
  #[⟨1, Vector.replicate 64 7⟩, ⟨0, consolidation 2⟩]

/-- The Heze state before the upgrade. -/
def pre : BeaconState tight .hegota where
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
  balances := ⟨#[32999999999, 1000000000000], fun h => absurd h (by decide)⟩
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

/-- The bands of `Hysteresis` hold on `pre` at every position. -/
theorem pre_bands : Hysteresis pre := by
  constructor
  all_goals
    intro position validator balance found read
    rcases position with _ | _ | position
    all_goals simp [pre] at found read
    all_goals subst found read
    all_goals decide

#print axioms pre_bands

/-- The merge: 1 has 1032.999999999 ETH on 1032 ETH of effective balance. -/
theorem merge_result :
    (mergeConsolidationRegistrations pre).toOption.map (fun m =>
      (m.balances.data.toList, m.validators.data.toList.map (·.effectiveBalance),
        m.validators.data.toList.map (·.withdrawalCredentials))) =
      some ([0, 1032999999999], [0, 1032000000000], [credentials 1, credentials 2]) := by
  decide +kernel

#print axioms merge_result

/-- From PQ a validator with the targets' credentials is compounding with cap 2048 ETH, so its
cap has not risen. -/
theorem target_cap (v : Validator) (same : v.withdrawalCredentials = credentials 2) :
    withdrawalMaxEffectiveBalance tight .pq v = 2048000000000 ∧
      ¬ capRaised tight v := by
  have compounding : hasCompoundingWithdrawalCredential v = true := by
    unfold hasCompoundingWithdrawalCredential; rw [same]; decide
  have cap : withdrawalMaxEffectiveBalance tight .pq v = 2048000000000 := by
    unfold withdrawalMaxEffectiveBalance
    rw [if_pos (by simp [compounding]), same]
    rfl
  refine ⟨cap, fun ⟨_, above⟩ => ?_⟩
  rw [cap] at above
  revert above
  decide

#print axioms target_cap

/-- Every upgrade of `pre` to PQ breaks the up arm of the band at 1. -/
theorem upgrade_breaks (config : Config) (post : BeaconState tight .pq)
    (ok : upgradeToPq config pre = .ok post) : ¬ HysteresisUnraised post := by
  intro holds
  obtain ⟨m, mid, merged, upgraded, restarted⟩ := upgradeToPq_merged ok
  have facts := merge_result
  rw [merged] at facts
  simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at facts
  obtain ⟨balances, effective, creds⟩ := facts
  have postBalances := upgradeToPq_balances ok merged
  obtain ⟨_, _, _, _, frame⟩ := restartDepartureQueues_frame restarted
  have postValidators : post.validators = mid.validators := by rw [frame]
  have assigned := upgradeToPqMerged_validators upgraded
  have size : m.validators.data.size = 2 := by
    simpa using congrArg List.length effective
  obtain ⟨outSize, -⟩ := computeValidators_spec assigned
  have inM : 1 < m.validators.data.size := by omega
  have inOut : 1 < mid.validators.data.size := by omega
  obtain ⟨-, sameCreds, sameEffective, -⟩ := computeValidators_kept assigned 1 inM inOut
  have mEffective : m.validators.data[1].effectiveBalance = 1032000000000 := by
    have := congrArg (·[1]?) effective
    simpa [List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem inM] using this
  have mCreds : m.validators.data[1].withdrawalCredentials = credentials 2 := by
    have := congrArg (·[1]?) creds
    simpa [List.getElem?_map, Array.getElem?_toList, Array.getElem?_eq_getElem inM] using this
  have read : post.balances.data[1]? = some 1032999999999 := by
    have := congrArg (·[1]?) balances
    rw [postBalances]
    simpa [Array.getElem?_toList] using this
  have found : post.validators.data[1]? = some mid.validators.data[1] := by
    rw [postValidators]; exact Array.getElem?_eq_getElem inOut
  have capped := target_cap mid.validators.data[1] (sameCreds.trans mCreds)
  have up := holds.up 1 mid.validators.data[1] 1032999999999 found read
    (fun _ => capped.2)
    (by rw [capped.1, sameEffective, mEffective]; decide)
  rw [sameEffective, mEffective] at up
  revert up
  decide

#print axioms upgrade_breaks

end EthLib.Consensus.IncrementBandControl
