import EthLib.Consensus.Proofs.Transition.EligibilityAssigned

/-!
# The PQ registry pass can activate a validator with no eligibility epoch

This is the arbitrary-state control for the registry stage of the ring, on the minimal preset.

It is ported to the current library for pq-orbit-swarm task 352.

The ring here is spec 0272625d3, which runs the Electra pass at PQ.

It checks Q, the library's `ActivatedEligible`, and its step relation `EligibleKept`.

It uses one constructed PQ state `s0` at epoch 10.

It is not a run from genesis: on a run the finalized epoch stays below `FAR_FUTURE_EPOCH`.

Validator 0 has 16 ETH, below `MIN_ACTIVATION_BALANCE`, so it never joins the queue.

It has neither an eligibility nor an activation epoch.

Validator 1 is active with 32 ETH.

The finalized epoch is `FAR_FUTURE_EPOCH`, so `isEligibleForActivation` holds for validator 0.

- `entry_breaks_q`: Q holds at `s0`.
  Visit validator 0 with the activation epoch 0.
  After the visit validator 0 has activation epoch 0 and eligibility epoch FAR, so Q fails.
  The visit does not keep Q at index 0 either.
  So `eligibleKept_updateRegistryEntryElectra_of_finalized` needs its premise `finalized`.
- `registry_breaks_q`: the whole registry stage also breaks Q at `s0`.
  So `eligibleKept_processRegistryUpdates` needs its premise `finalized`.
  So does `activatedEligible_processRegistryUpdates_pq`.
- `registry_keeps_q_of_finalized`: with the finalized epoch 8, the same stage keeps Q.
-/

namespace EthLib.Consensus.RegistryQControl

open Base Uint64 Serialization.Ssz

/-- A validator with 16 ETH and no eligibility, activation or exit epoch. -/
def waiting : Validator :=
  { pubkey := ⟨Vector.replicate 48 7⟩
    withdrawalCredentials := Vector.replicate 32 2
    effectiveBalance := 16000000000
    slashed := false
    activationEligibilityEpoch := FAR_FUTURE_EPOCH
    activationEpoch := FAR_FUTURE_EPOCH
    exitEpoch := FAR_FUTURE_EPOCH
    withdrawableEpoch := FAR_FUTURE_EPOCH
    xmssPubkey := Validator.zeroKey
    vrfRoot := Validator.zeroKey }

/-- An active validator with 32 ETH. -/
def seated : Validator :=
  { pubkey := ⟨Vector.replicate 48 8⟩
    withdrawalCredentials := Vector.replicate 32 2
    effectiveBalance := 32000000000
    slashed := false
    activationEligibilityEpoch := 0
    activationEpoch := 0
    exitEpoch := FAR_FUTURE_EPOCH
    withdrawableEpoch := FAR_FUTURE_EPOCH
    xmssPubkey := Validator.zeroKey
    vrfRoot := Validator.zeroKey }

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
  blobKzgCommitments := ⟨#[], rfl⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A PQ state at slot 80, epoch 10, with finalized epoch FAR: validator 0 waits unqueued. -/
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
  validators := .ofData #[waiting, seated] rfl
  balances := ⟨#[16000000000, 32000000000], rfl⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], rfl⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0], rfl⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨FAR_FUTURE_EPOCH, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0], rfl⟩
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
  pendingDeposits := fun _ => ⟨#[], rfl⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], rfl⟩
  pendingConsolidations := fun _ => ⟨#[], rfl⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => anyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], rfl⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun h => absurd h.2 (by decide)
  builderPqRegistrations := fun h => absurd h.2 (by decide)
  attestingSets := fun _ => Vector.replicate _ default
  coreEntryBalance := fun _ => 0

/-- `s0` with a finalized epoch of 8. -/
def s1 : BeaconState Preset.minimal .pq :=
  { s0 with finalizedCheckpoint := ⟨8, Vector.replicate 32 0⟩ }

/-- Q for one validator, as a test: no activation epoch, or an eligibility epoch. -/
def assignedEligible (v : Validator) : Bool :=
  v.activationEpoch == FAR_FUTURE_EPOCH || v.activationEligibilityEpoch != FAR_FUTURE_EPOCH

/-- The test `assignedEligible` gives Q for the validator. -/
theorem assignedEligible_of {v : Validator} (test : assignedEligible v = true) :
    AssignedEligible v := by
  intro activated
  simp only [assignedEligible, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at test
  exact test.resolve_left activated

/-- Q holds at a state whose validators all pass the test, which the kernel checks one by one. -/
theorem activatedEligible_of_all {s : BeaconState Preset.minimal .pq}
    (all : s.validators.data.all assignedEligible = true) : ActivatedEligible s := by
  intro i v found
  obtain ⟨lt, read⟩ := Array.getElem?_eq_some_iff.mp found
  have := Array.all_eq_true.mp all i lt
  rw [read] at this
  exact assignedEligible_of this

/-- Validator 0 of `s` is `waiting`, and validator 0 of `t` is activated with no eligibility epoch.

Then `t` breaks Q, and `t` does not keep the Q of `s` at index 0. -/
theorem breaks_q {s t : BeaconState Preset.minimal .pq}
    (before : s.validators.data[0]? = some waiting)
    (after : ∃ w, t.validators.data[0]? = some w ∧ w.activationEpoch ≠ FAR_FUTURE_EPOCH ∧
      w.activationEligibilityEpoch = FAR_FUTURE_EPOCH) :
    ¬ ActivatedEligible t ∧ ¬ EligibleKept s t := by
  obtain ⟨w, found, activated, unqueued⟩ := after
  refine ⟨fun q => q 0 w found activated unqueued, fun kept => ?_⟩
  obtain ⟨w', found', q⟩ := kept 0 waiting before (fun far => absurd rfl far)
  rw [found] at found'
  cases found'
  exact q activated unqueued

/-- Reads validator 0 of a computed state: its activation and eligibility epochs. -/
def readFirst (t : BeaconState Preset.minimal .pq) : Option (Epoch × Epoch) :=
  t.validators.data[0]?.map fun v => (v.activationEpoch, v.activationEligibilityEpoch)

/-- Validator 0 of a state, read as `readFirst` reads it. -/
theorem of_readFirst {t : BeaconState Preset.minimal .pq} {pair : Epoch × Epoch}
    (read : readFirst t = some pair) :
    ∃ w, t.validators.data[0]? = some w ∧ w.activationEpoch = pair.1 ∧
      w.activationEligibilityEpoch = pair.2 := by
  obtain ⟨w, found, rfl⟩ := Option.map_eq_some_iff.mp read
  exact ⟨w, found, rfl, rfl⟩

/-- Q holds at `s0`. -/
theorem q_s0 : ActivatedEligible s0 :=
  activatedEligible_of_all (by decide +kernel)

/-- The state after the visit of validator 0 with the activation epoch 0, or `s0` on an error.

`entered_ok` shows that it is no error. -/
def entered : BeaconState Preset.minimal .pq :=
  match updateRegistryEntryElectra Config.minimal 0 s0 0 with
  | .ok state => state
  | .error _ => s0

/-- The visit of validator 0 succeeds and gives `entered`. -/
theorem entered_ok : updateRegistryEntryElectra Config.minimal 0 s0 0 = .ok entered := by
  -- `Except` here has no `DecidableEq`, so the kernel decides that the result is `ok`.
  have h : (match updateRegistryEntryElectra Config.minimal 0 s0 0 with
      | .ok _ => true | .error _ => false) = true := by
    decide +kernel
  unfold entered
  revert h
  cases updateRegistryEntryElectra Config.minimal 0 s0 0 <;> simp

/-- Q holds at `s0`, whose finalized epoch is FAR.

The visit of validator 0 with the activation epoch 0 activates it with no eligibility epoch.

So the visit breaks Q, and it does not keep Q at index 0. -/
theorem entry_breaks_q :
    ActivatedEligible s0 ∧ s0.finalizedCheckpoint.epoch = FAR_FUTURE_EPOCH ∧
      updateRegistryEntryElectra Config.minimal 0 s0 0 = .ok entered ∧
      readFirst entered = some (0, FAR_FUTURE_EPOCH) ∧
      ¬ ActivatedEligible entered ∧ ¬ EligibleKept s0 entered := by
  have read : readFirst entered = some (0, FAR_FUTURE_EPOCH) := by
    decide +kernel
  obtain ⟨w, found, activation, unqueued⟩ := of_readFirst read
  have broken := breaks_q (s := s0) rfl ⟨w, found, by rw [activation]; decide, unqueued⟩
  exact ⟨q_s0, rfl, entered_ok, read, broken⟩

#print axioms entry_breaks_q

/-- The state after the registry stage at `s0`, or `s0` on an error.

`registered_ok` shows that it is no error. -/
def registered : BeaconState Preset.minimal .pq :=
  match processRegistryUpdates Config.minimal s0 with
  | .ok state => state
  | .error _ => s0

/-- The registry stage at `s0` succeeds and gives `registered`. -/
theorem registered_ok : processRegistryUpdates Config.minimal s0 = .ok registered := by
  -- `Except` here has no `DecidableEq`, so the kernel decides that the result is `ok`.
  have h : (match processRegistryUpdates Config.minimal s0 with
      | .ok _ => true | .error _ => false) = true := by
    decide +kernel
  unfold registered
  revert h
  cases processRegistryUpdates Config.minimal s0 <;> simp

/-- The registry stage at `s0` activates validator 0 at epoch 15, with no eligibility epoch.

Epoch 15 is the current epoch 10, plus 1, plus `MAX_SEED_LOOKAHEAD` 4.

So the stage breaks Q, and it does not keep Q at index 0. -/
theorem registry_breaks_q :
    processRegistryUpdates Config.minimal s0 = .ok registered ∧
      readFirst registered = some (15, FAR_FUTURE_EPOCH) ∧
      ¬ ActivatedEligible registered ∧ ¬ EligibleKept s0 registered := by
  have read : readFirst registered = some (15, FAR_FUTURE_EPOCH) := by
    decide +kernel
  obtain ⟨w, found, activation, unqueued⟩ := of_readFirst read
  have broken := breaks_q (s := s0) rfl ⟨w, found, by rw [activation]; decide, unqueued⟩
  exact ⟨registered_ok, read, broken⟩

#print axioms registry_breaks_q

/-- The state after the registry stage at `s1`, or `s1` on an error.

`kept_ok` shows that it is no error. -/
def kept : BeaconState Preset.minimal .pq :=
  match processRegistryUpdates Config.minimal s1 with
  | .ok state => state
  | .error _ => s1

/-- The registry stage at `s1` succeeds and gives `kept`. -/
theorem kept_ok : processRegistryUpdates Config.minimal s1 = .ok kept := by
  -- `Except` here has no `DecidableEq`, so the kernel decides that the result is `ok`.
  have h : (match processRegistryUpdates Config.minimal s1 with
      | .ok _ => true | .error _ => false) = true := by
    decide +kernel
  unfold kept
  revert h
  cases processRegistryUpdates Config.minimal s1 <;> simp

/-- With the finalized epoch 8, Q holds at `s1`, and the same stage keeps it. -/
theorem registry_keeps_q_of_finalized :
    s1.finalizedCheckpoint.epoch = 8 ∧ ActivatedEligible s1 ∧
      processRegistryUpdates Config.minimal s1 = .ok kept ∧ ActivatedEligible kept :=
  ⟨rfl, activatedEligible_of_all (by decide +kernel), kept_ok,
    activatedEligible_of_all (by decide +kernel)⟩

#print axioms registry_keeps_q_of_finalized

end EthLib.Consensus.RegistryQControl
