import EthLib.Consensus.Proofs.Transition.PqRegistrations

/-!
# From spec 43baf66f3 a validator with `0x01` credentials registers a PQ key

Arbitrary-state control for the #5975 change to `RegisteredValidatorsEligible` (workbench#13 r425).

The state `heze` is a constructed Heze state at slot 80 on the minimal preset, not a run from
genesis.

Its one validator is active from epoch 0, does not exit, and has `0x01` credentials with
address `0x0a…0a`. It has no registration.

- `register_ok`: the request from that address registers validator 0
  (heze/beacon-chain.md:622–624 at 43baf66f3 checks only execution credentials).
- `compoundingForm_fails`: the request succeeds, and the old form with compounding credentials
  fails after it.
- `registered_eligible`: after any success, the form with execution credentials holds.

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
    32000000000, false, 0, 0, FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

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
  blobKzgCommitments := ⟨#[], fun h => absurd h (by decide)⟩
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
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  attesterRecords := fun h => absurd h (by decide)

/-- The PQ registration request of the validator, from its withdrawal address. -/
def request : ValidatorPQRegistrationRequest := ⟨address, ⟨Vector.replicate 48 9⟩,
  Vector.replicate 64 3⟩

/-- The form before #5975: each registration names an unexited validator with compounding
credentials. -/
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

/-- What the control reads of the result: the request succeeds, the registry is unchanged, and
the one registration is of validator 0 with the request's data. -/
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
    (∀ r ∈ (after.validatorPqRegistrations (by decide)).data, r.validatorIndex = 0) ∧
      ((after.validatorPqRegistrations (by decide)).data.size = 1) ∧
      after.validators.data[0]? = some eth1 := by
  have read := register_ok
  rw [ok] at read
  simp only [registers, Bool.and_eq_true, beq_iff_eq] at read
  obtain ⟨validators, named⟩ := read
  refine ⟨fun r member => ?_, by simpa using congrArg Array.size named, ?_⟩
  · have := Array.mem_map_of_mem (f := (·.validatorIndex)) member
    rw [named] at this
    simpa using this
  · rw [validators]
    rfl

/-- The request succeeds, and after it the old form with compounding credentials fails. -/
theorem compoundingForm_fails :
    ∃ after, processValidatorPqRegistrationRequest heze (by decide) request = .ok after ∧
      ¬ CompoundingForm after := by
  have read := register_ok
  cases result : processValidatorPqRegistrationRequest heze (by decide) request with
  | error => rw [result] at read; simp [registers] at read
  | ok after =>
    refine ⟨after, rfl, fun old => ?_⟩
    obtain ⟨each, one, found⟩ := registered_eth1 result
    obtain ⟨r, member⟩ : ∃ r, r ∈ (after.validatorPqRegistrations (by decide)).data :=
      ⟨_, Array.getElem_mem (show 0 < _ by rw [one]; decide)⟩
    obtain ⟨v, at0, -, compound⟩ := old r member
    rw [each r member] at at0
    obtain rfl := Option.some.inj (at0.symm.trans found)
    rw [eth1_credentials.2] at compound
    contradiction

#print axioms compoundingForm_fails

/-- After the request the form with execution credentials holds. -/
theorem registered_eligible {after : BeaconState Preset.minimal .hegota}
    (ok : processValidatorPqRegistrationRequest heze (by decide) request = .ok after) :
    RegisteredValidatorsEligible after (by decide) := by
  obtain ⟨each, -, found⟩ := registered_eth1 ok
  intro r member
  rw [each r member]
  exact ⟨eth1, found, by decide +kernel, eth1_credentials.1⟩

#print axioms registered_eligible

end EthLib.Consensus.RegisteredExecutionControl
