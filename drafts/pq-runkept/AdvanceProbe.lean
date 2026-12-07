import EthLib.Consensus.Proofs.Transition.PqDeposits
import EthLib.Consensus.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Transition.StateTransition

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


def lastSlot : BeaconState .minimal .pq := { state with slot := 39 }

set_option maxHeartbeats 0 in
theorem advance_validators :
    (advanceSlot config SignatureChecks.acceptAll lastSlot).toOption.map
        (·.validators.data.toList) =
      some ({ replacedSigner with activationEpoch := 9, activationEligibilityEpoch := 2 } ::
        List.replicate 8 signer) := by
  decide +kernel

end EthLib.Consensus.RefillWitness

#print axioms EthLib.Consensus.RefillWitness.advance_validators
