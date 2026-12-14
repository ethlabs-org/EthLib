import EthLib.Consensus.Proofs.Transition.PqRegistrations

/-!
# In Heze a validator with `0x01` credentials registers a PQ key

This is the registered execution control, ported to the current library for pq-orbit-swarm task 351.

It checks that the compounding form of `RegisteredValidatorsEligible` fails on the current rules.

That form had each registration name an unexited validator with compounding credentials.

The state `heze` is a constructed Heze state at slot 80 on the minimal preset.

It is not a run from genesis.

Its one validator is active from epoch 0 and does not exit.

It has `0x01` credentials with address `0x0a…0a`, and no registration.

- `register_ok`: the request from that address registers validator 0.
  `processValidatorPqRegistrationRequest` checks only execution credentials.
- `compoundingForm_fails`: the request succeeds.
  After it, the old form with compounding credentials fails.
- `registered_eligible`: after the request, the current `RegisteredValidatorsEligible` holds.
  It asks for execution credentials, and for owners that are distinct.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.RegisteredExecutionControl

open Base Uint64 Serialization.Ssz

/-- The address in the credentials of the validator. -/
def address : ExecutionAddress := Vector.replicate 20 10

/-- An active validator with `0x01` credentials naming `address`, and no exit. -/
def eth1 : Validator :=
  ⟨⟨Vector.replicate 48 9⟩,
    Vector.ofFn fun i : Fin 32 => if i.val = 0 then (1 : UInt8) else if i.val < 12 then 0 else 10,
    32000000000, false, 0, 0, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH, Validator.zeroKey,
    Validator.zeroKey, 0⟩

/-- A bid with no value, to fill the bid field of the state. -/
def anyBid : ExecutionPayloadBid Preset.minimal .hegota where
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

/-- A closed Heze state at slot 80 whose one validator has `0x01` credentials. -/
def heze : BeaconState Preset.minimal .hegota where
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
  validators := .ofData #[eth1] (fun h => absurd h (by decide))
  balances := ⟨#[32000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0], fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun _ => .of (SyncCommittee.empty Preset.minimal)
  nextSyncCommittee := fun _ => .of (SyncCommittee.empty Preset.minimal)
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
  validatorPqRegistrations := fun _ => ⟨#[]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  builderPreregistrations := fun h => absurd h (by decide)
  attestingSets := fun h => absurd h (by decide)
  coreEntryBalance := fun h => absurd h (by decide)

/-- The PQ registration request of the validator, from its withdrawal address.

It names the validator as its own target, so it registers a key, with sweep threshold 0. -/
def request : ValidatorPQRegistrationRequest :=
  ⟨address, ⟨Vector.replicate 48 9⟩, ⟨Vector.replicate 48 9⟩, Vector.replicate 72 3, 0⟩

/-- The form before upstream #5975: each registration names an unexited compounding validator. -/
def CompoundingForm (state : BeaconState Preset.minimal .hegota) : Prop :=
  ∀ r ∈ (state.validatorPqRegistrations (by decide)).data, ∃ v,
    state.validators.data[r.validatorIndex.toNat]? = some v ∧
    v.exitEpoch = FAR_FUTURE_EPOCH ∧ hasCompoundingWithdrawalCredential v = true

/-- The validator has execution credentials, not compounding ones. -/
theorem eth1_credentials :
    hasExecutionWithdrawalCredential eth1 = true ∧
      hasCompoundingWithdrawalCredential eth1 = false := by
  decide +kernel

#print axioms eth1_credentials

/-- What the control reads of the result.

The request succeeds and the registry is unchanged.

The one registration is of validator 0. -/
def registers (result : Except TransitionError (BeaconState Preset.minimal .hegota)) : Bool :=
  match result with
  | .ok after =>
    after.validators.data == heze.validators.data &&
      ((after.validatorPqRegistrations (by decide)).data.map (·.validatorIndex)) == #[0]
  | .error _ => false

/-- The request registers the validator. -/
theorem register_ok :
    registers (processValidatorPqRegistrationRequest heze (by decide) request) = true := by
  decide +kernel

#print axioms register_ok

/-- After the request, every registration is of validator 0, which has `0x01` credentials. -/
private theorem registered_eth1 {after : BeaconState Preset.minimal .hegota}
    (ok : processValidatorPqRegistrationRequest heze (by decide) request = .ok after) :
    (after.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex) = [0] ∧
      after.validators.data[0]? = some eth1 := by
  have read := register_ok
  rw [ok] at read
  simp only [registers, Bool.and_eq_true, beq_iff_eq] at read
  obtain ⟨validators, named⟩ := read
  refine ⟨by simpa using congrArg Array.toList named, ?_⟩
  rw [validators]
  rfl

/-- Every registration after the request is of validator 0, and there is one. -/
private theorem registered_zero {after : BeaconState Preset.minimal .hegota}
    (ok : processValidatorPqRegistrationRequest heze (by decide) request = .ok after) :
    (∀ r ∈ (after.validatorPqRegistrations (by decide)).data, r.validatorIndex = 0) ∧
      ∃ r, r ∈ (after.validatorPqRegistrations (by decide)).data := by
  have named := (registered_eth1 ok).1
  refine ⟨fun r member => ?_, ?_⟩
  · have := List.mem_map_of_mem (f := (·.validatorIndex)) (Array.mem_toList_iff.mpr member)
    rw [named] at this
    simpa using this
  · obtain ⟨r, member, -⟩ := List.exists_of_mem_map (show (0 : ValidatorIndex) ∈ _ by
      rw [named]; exact List.mem_singleton_self 0)
    exact ⟨r, Array.mem_toList_iff.mp member⟩

/-- The request succeeds, and after it the old form with compounding credentials fails. -/
theorem compoundingForm_fails :
    ∃ after, processValidatorPqRegistrationRequest heze (by decide) request = .ok after ∧
      ¬ CompoundingForm after := by
  have read := register_ok
  cases result : processValidatorPqRegistrationRequest heze (by decide) request with
  | error => rw [result] at read; simp [registers] at read
  | ok after =>
    refine ⟨after, rfl, fun old => ?_⟩
    obtain ⟨each, r, member⟩ := registered_zero result
    obtain ⟨v, at0, -, compound⟩ := old r member
    rw [each r member] at at0
    obtain rfl := Option.some.inj (at0.symm.trans (registered_eth1 result).2)
    rw [eth1_credentials.2] at compound
    contradiction

#print axioms compoundingForm_fails

/-- After the request the current form, with execution credentials, holds. -/
theorem registered_eligible {after : BeaconState Preset.minimal .hegota}
    (ok : processValidatorPqRegistrationRequest heze (by decide) request = .ok after) :
    RegisteredValidatorsEligible after (by decide) := by
  obtain ⟨named, found⟩ := registered_eth1 ok
  refine ⟨fun r member => ?_, ?_⟩
  · rw [(registered_zero ok).1 r member]
    exact ⟨eth1, found, by decide +kernel, eth1_credentials.1⟩
  · rw [named]
    exact List.nodup_singleton 0

#print axioms registered_eligible

end EthLib.Consensus.RegisteredExecutionControl
