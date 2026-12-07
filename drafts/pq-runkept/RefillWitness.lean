import EthLib.Consensus.Proofs.Transition.PqDeposits
import EthLib.Consensus.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.Committees

/-! Witness: at PQ, refill gives a replaced signer a future activation epoch.

So the registry updates of a PQ epoch flip ordinary activity at earlier epochs. -/

namespace EthLib.Consensus.RefillWitness

open Base Serialization.Ssz

instance {α : Type} {n : Nat} : Inhabited (SszList α n) := ⟨⟨#[], by simp⟩⟩
instance {α : Type} : Inhabited (ProgressiveList α) := ⟨⟨#[]⟩⟩
instance {n : Nat} : Inhabited (Bitvector n) := ⟨⟨Vector.replicate n false⟩⟩
instance {s f : Fork} {α : Type} {n : Nat} : Inhabited (ForkList s f α n) :=
  ⟨⟨#[], fun _ => by simp⟩⟩
instance {α : Type} [SszType α] [Inhabited α] {n : Nat} : Inhabited (RootedVector α n) :=
  ⟨RootedVector.ofVector (Vector.replicate n default)⟩
instance {α : Type} [SszType α] [Inhabited α] : Inhabited (Rooted α) := ⟨Rooted.of default⟩
deriving instance Inhabited for ForkVersions, BeaconBlockHeader, Checkpoint, Eth1Data, BuilderPendingWithdrawal,
  BuilderPendingPayment, ExecutionPayloadBid

def gwei (eth : Nat) : UInt64 := UInt64.ofNat (eth * 10 ^ 9)

/-- An active signer of 2048 ETH, from genesis. -/
def signer : Validator :=
  { pubkey := default, withdrawalCredentials := default, effectiveBalance := gwei 2048,
    slashed := false, activationEligibilityEpoch := 0, activationEpoch := 0,
    exitEpoch := FAR_FUTURE_EPOCH, withdrawableEpoch := FAR_FUTURE_EPOCH }

/-- A signer active from epoch 1 and replaced at epoch 3: its handover is before epoch 5. -/
def replacedSigner : Validator :=
  { signer with effectiveBalance := gwei 32, activationEpoch := 1, activationEligibilityEpoch := 3 }

def validators : Array Validator := #[replacedSigner] ++ Array.replicate 8 signer

/-- The minimal configuration, with PQ at epoch 2 and a cap of 8 signers. -/
def config : Config := { Config.minimal with PQ_FORK_EPOCH := 2, MAX_ACTIVE_VALIDATORS := 16 }

/-- A PQ state at the first slot of epoch 5, holding those nine validators. -/
def state : BeaconState .minimal .pq where
  genesisTime := default
  genesisValidatorsRoot := default
  slot := 40
  forkVersions := default
  latestBlockHeader := default
  blockRoots := default
  stateRoots := default
  historicalRoots := default
  eth1Data := fun _ => default
  eth1DataVotes := fun _ => default
  eth1DepositIndex := fun _ => default
  validators := RootedForkList.ofData validators (fun h => absurd h (by decide))
  balances := ⟨validators.map (·.effectiveBalance), fun h => absurd h (by decide)⟩
  randaoMixes := default
  slashings := default
  previousEpochAttestations := fun _ => default
  currentEpochAttestations := fun _ => default
  previousEpochParticipation := fun _ => ⟨Array.replicate 9 default, fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨Array.replicate 9 default, fun h => absurd h (by decide)⟩
  justificationBits := default
  previousJustifiedCheckpoint := default
  currentJustifiedCheckpoint := default
  finalizedCheckpoint := default
  inactivityScores := fun _ => ⟨Array.replicate 9 default, fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun h => absurd h.2 (by decide)
  nextSyncCommittee := fun h => absurd h.2 (by decide)
  latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
  latestBlockHash := fun _ => default
  nextWithdrawalIndex := fun _ => default
  nextWithdrawalValidatorIndex := fun _ => default
  historicalSummaries := fun _ => default
  depositRequestsStartIndex := fun h => absurd h.2 (by decide)
  depositBalanceToConsume := fun _ => default
  exitBalanceToConsume := fun _ => default
  earliestExitEpoch := fun _ => default
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => default
  pendingPartialWithdrawals := fun _ => default
  pendingConsolidations := fun _ => default
  proposerLookahead := fun _ => default
  builders := fun _ => default
  nextWithdrawalBuilderIndex := fun _ => default
  executionPayloadAvailability := fun _ => default
  builderPendingPayments := fun _ => default
  builderPendingWithdrawals := fun _ => default
  latestExecutionPayloadBid := fun _ => default
  payloadExpectedWithdrawals := fun _ => default
  ptcWindow := fun _ => default
  validatorPqRegistrations := fun _ => default
  builderPqRegistrations := fun _ => default
  validatorPreregistrations := fun _ => default

/-- The validators that the registry updates write: only the replaced signer changes. -/
def expected : List Validator :=
  { replacedSigner with activationEpoch := 10, activationEligibilityEpoch := 2 } ::
    List.replicate 8 signer

/-- The registry updates of this PQ state succeed, and refill gives the replaced signer epoch 10.

The kernel evaluates the step. -/
theorem registry_validators :
    (processRegistryUpdates config state).toOption.map (·.validators.data.toList) =
      some expected := by
  decide +kernel

/-- The step succeeds, so it has a post state with those validators. -/
theorem registry_ok : ∃ after, processRegistryUpdates config state = .ok after ∧
    after.validators.data.toList = expected := by
  have h := registry_validators
  cases computed : processRegistryUpdates config state with
  | error _ => simp [computed, Except.toOption] at h
  | ok after => simp [computed, Except.toOption] at h; exact ⟨after, rfl, h⟩

/-- Read the activity of each position, over a registry given as a list. -/
private theorem isActiveAtFork_of_list {fork : Fork} {s : BeaconState .minimal fork}
    {list : List Validator} (data : s.validators.data.toList = list) (epoch : Epoch)
    (position : Nat) :
    isActiveAtFork s epoch position =
      ((list[position]?).map (isActiveValidatorAtFork fork · epoch)).getD false := by
  simp [isActiveAtFork, ← data]

/-- The successful PQ registry updates break `ActiveKept` from the start of the run.

At epoch 2, at most the fixed epoch of the state, position 0 is active before and not after.

They also break `ForkActiveKept`: epoch 2 is before the handover epoch 3.

They keep `ForkActiveAt` at epochs 4 and 5, where the signer is handed over in both states. -/
theorem refill_breaks_activeKept :
    ∃ after, processRegistryUpdates config state = .ok after ∧
      ¬ ActiveKept (activityFixedEpoch state) state after ∧
      ¬ ForkActiveKept (activityFixedEpoch state) state after ∧
      ForkActiveAt 4 state after ∧ ForkActiveAt 5 state after := by
  obtain ⟨after, computed, data⟩ := registry_ok
  have before : state.validators.data.toList = validators.toList := rfl
  have bound : (2 : Epoch) ≤ activityFixedEpoch state := by decide +kernel
  refine ⟨after, computed, fun kept => ?_, fun kept => ?_, fun position => ?_, fun position => ?_⟩
  · have flip := kept 2 bound 0
    have now : after.validators.data[0]? = expected[0]? := by
      rw [← Array.getElem?_toList, data]
    have was : state.validators.data[0]? = validators.toList[0]? := by
      rw [← Array.getElem?_toList, before]
    simp only [isActiveAt, now, was] at flip
    revert flip
    decide
  · have flip := kept 2 bound 0
    rw [isActiveAtFork_of_list data, isActiveAtFork_of_list before] at flip
    revert flip
    decide
  all_goals
    rw [isActiveAtFork_of_list data, isActiveAtFork_of_list before]
    match position with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => decide
    | n + 9 => simp [expected, validators]

end EthLib.Consensus.RefillWitness

#print axioms EthLib.Consensus.RefillWitness.registry_validators
#print axioms EthLib.Consensus.RefillWitness.refill_breaks_activeKept
