import EthLib.Consensus.Transition.EpochUpdates
import EthLib.Consensus.Transition.Requests
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverExits

/-!
# A consolidation target that books its exit at 32 ETH is active at 2048 ETH before it leaves

This is F2's control, ported to the current library for pq-orbit-swarm task 346.

It checks the open law `R` of the exit reserve.

`R` bounds how far a validator rises after its exit is booked.

`Run.exitReserveWithin_le_tight` takes it in the premise `rises`.

There each charged validator ends the run with effective balance at most its charge plus `R`.

A bound by the charge alone is the case `R = 0`.

One constructed Heze state `h0` sits at slot 80, epoch 10, on the minimal preset.

- Validator 0, the target V, is compounding, active and not exiting.
  Its balance and effective balance are 32 ETH.
- Validator 1, the source S, has a balance and effective balance of 2016 ETH.
  Its exit epoch is 5 and its withdrawable epoch is 9.
- One pending consolidation moves S to V, and the earliest exit epoch is 20.

The control takes the pending consolidation as input.

No run reaches these exact values.

`queueConsolidation` sets the source's withdrawable epoch 256 epochs after its exit epoch, not 4.

The exit epoch is at least 5 epochs after the request, so the withdrawable epoch is at least 261.

The request also needs the source active for 64 epochs on minimal, 256 on mainnet.

The ordering can be argued for analogous states with later epochs and enough churn.

From PQ those states also need the ring set of the epoch tagged.

Neither argument is checked here.

The control runs the rules of Electra, which Heze keeps:

- `initiateValidatorExit` books V's exit at its effective balance, 32 ETH.
  The exit epoch is 21 (`target_books_32`).
- `processPendingConsolidations` reads only the source.
  It moves the consolidation when S's withdrawable epoch is at most the next epoch.
  Here S's withdrawable epoch ≤ the settling epoch < V's exit epoch, as 9 ≤ 11 < 21.
  `source_settles_before_exit` checks it.
- `processEffectiveBalanceUpdates` then raises V to 2048 ETH.
  V is active at epoch 11 (`target_active_at_2048`).

So V is active at 2048 ETH effective balance while its booked charge is 32 ETH.

The near exit reserve that `exitReserveBoundWithin` bounds then holds V at 2048 ETH.

`target_in_exit_reserve` checks it.

V's exit was charged 32 ETH, so `rises` holds there only with `R` ≥ 2016 ETH.

From PQ a consolidation reaches 8192 ETH, on a second constructed state `p0` at the PQ rules.

There V's record stores a maximum effective balance of 8192 ETH, Izar's largest.

S has 8160 ETH, withdrawable at epoch 9.

From PQ the exit churn reads the attesting set of the epoch.

`p0` tags its ring set at epoch 10 as the empty set of that epoch.

With the default tag, epoch 0, the booking fails with `attestingSetNotHeld`.

- `pq_target_books_32`: `initiateValidatorExit` books V's exit at 32 ETH, at epoch 21.
  It leaves 32 ETH of that epoch's 64 ETH churn to consume.
- `pqTarget_cap_8192`: from PQ V's cap is that stored maximum.
- `pq_source_settles_before_exit`: 9 ≤ 11 < 21, as at Heze.
- `pq_target_active_at_8192`: the consolidation raises V's balance to 8192 ETH.
  The update raises its effective balance to 8192 ETH too.
  V is still active at epoch 11, so `rises` holds there only with `R` ≥ 8160 ETH.

From PQ the control checks activity by the epoch predicate `isActiveValidator`.

It does not check membership in an attesting set.
-/

namespace EthLib.Consensus.TargetExitControl

open Base Uint64 Serialization.Ssz

/-- The target V: compounding, active from genesis, not exiting, with 32 ETH. -/
def target : Validator :=
  { pubkey := ⟨Vector.replicate 48 1⟩
    withdrawalCredentials := Vector.replicate 32 2
    effectiveBalance := 32000000000
    slashed := false
    activationEligibilityEpoch := 0
    activationEpoch := 0
    exitEpoch := FAR_FUTURE_EPOCH
    withdrawableEpoch := FAR_FUTURE_EPOCH
    xmssPubkey := Validator.zeroKey
    vrfRoot := Validator.zeroKey }

/-- The source S: 2016 ETH, exit epoch 5, withdrawable epoch 9. -/
def source : Validator :=
  { pubkey := ⟨Vector.replicate 48 2⟩
    withdrawalCredentials := Vector.replicate 32 2
    effectiveBalance := 2016000000000
    slashed := false
    activationEligibilityEpoch := 0
    activationEpoch := 0
    exitEpoch := 5
    withdrawableEpoch := 9
    xmssPubkey := Validator.zeroKey
    vrfRoot := Validator.zeroKey }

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
  blobKzgCommitments := ⟨#[], rfl⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A sync committee with one repeated key. -/
def committee : SyncCommittee Preset.minimal :=
  ⟨Vector.replicate _ ⟨Vector.replicate 48 3⟩, ⟨Vector.replicate 48 3⟩⟩

/-- The Heze state at slot 80 with V, S and the consolidation of S into V. -/
def h0 : BeaconState Preset.minimal .hegota where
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
  validators := .ofData #[target, source] rfl
  balances := ⟨#[32000000000, 2016000000000], rfl⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], rfl⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0], rfl⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0], rfl⟩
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
  earliestExitEpoch := fun _ => 20
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], rfl⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], rfl⟩
  pendingConsolidations := fun _ => ⟨#[⟨1, 0⟩], rfl⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => hezeBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], rfl⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  attestingSets := fun h => absurd h (by decide)
  coreEntryBalance := fun h => absurd h (by decide)

/-- The state after V books its exit, or `h0` if the booking fails.

`booked_ok` shows that it does not fail. -/
def booked : BeaconState Preset.minimal .hegota :=
  match initiateValidatorExit Config.minimal h0 0 with
  | .ok state => state
  | .error _ => h0

/-- The booking of V's exit succeeds and gives `booked`. -/
theorem booked_ok : initiateValidatorExit Config.minimal h0 0 = .ok booked := by
  -- `Except` here has no `DecidableEq`, so the kernel decides that the result is `ok`.
  have h : (match initiateValidatorExit Config.minimal h0 0 with
      | .ok _ => true | .error _ => false) = true := by
    decide +kernel
  unfold booked
  revert h
  cases initiateValidatorExit Config.minimal h0 0 <;> simp

#print axioms booked_ok

/-- V books its exit at its effective balance of 32 ETH, and leaves at epoch 21. -/
theorem target_books_32 :
    initiateValidatorExit Config.minimal h0 0 = .ok booked ∧
      h0.validators.data[0]?.map (·.effectiveBalance) = some 32000000000 ∧
      booked.validators.data[0]?.map (·.exitEpoch) = some 21 :=
  ⟨booked_ok, rfl, by decide +kernel⟩

#print axioms target_books_32

/-- After the booking, S's withdrawable epoch ≤ the settling epoch < V's exit epoch.

That is 9 ≤ 11 < 21. -/
theorem source_settles_before_exit :
    booked.validators.data[1]?.map (·.withdrawableEpoch) = some 9 ∧
      getCurrentEpoch booked + 1 = 11 ∧
      booked.validators.data[0]?.map (·.exitEpoch) = some 21 := by
  decide +kernel

#print axioms source_settles_before_exit

/-- What the control reads of V after the epoch steps:

its balance, effective balance and exit epoch, and whether it is active at the settling epoch 11. -/
def readTarget (state : BeaconState Preset.minimal .hegota) :
    Option (Gwei × Gwei × Epoch × Bool) := do
  let validator ← state.validators.data[0]?
  return (← state.balances.data[0]?, validator.effectiveBalance, validator.exitEpoch,
    isActiveValidator validator 11)

/-- After the booking, the consolidation moves 2016 ETH to V.

The update then raises V to 2048 ETH effective balance.

V still has exit epoch 21, and it is active at the settling epoch 11. -/
theorem target_active_at_2048 :
    (processPendingConsolidations booked (by decide) >>= processEffectiveBalanceUpdates).map
        readTarget = .ok (some (2048000000000, 2048000000000, 21, true)) := by
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have h : (match (processPendingConsolidations booked (by decide) >>=
        processEffectiveBalanceUpdates).map readTarget with
      | .ok x => decide (x = some (2048000000000, 2048000000000, 21, true))
      | .error _ => false) = true := by
    decide +kernel
  revert h
  cases (processPendingConsolidations booked (by decide) >>= processEffectiveBalanceUpdates).map
    readTarget <;> simp

#print axioms target_active_at_2048

/-- The state after the consolidation and the effective balance update, or `booked` if they fail.

`reserveFacts_raised` reads it through the same computation, so they do not fail. -/
def raised : BeaconState Preset.minimal .hegota :=
  match processPendingConsolidations booked (by decide) >>= processEffectiveBalanceUpdates with
  | .ok state => state
  | .error _ => booked

/-- Whether a state at slot 80, epoch 10, has V in its near exit reserve over eleven epochs:

V is active at epoch 10, and its exit epoch lies in the next eleven epochs.

Its effective balance is 2048 ETH. -/
def reserveFacts (state : BeaconState Preset.minimal .hegota) : Bool :=
  decide (state.slot = 80) &&
    (getActiveValidatorIndices state 10).contains 0 &&
    (state.validators.data[(0 : ValidatorIndex).toNat]?).any (fun validator =>
      validator.exitEpoch != FAR_FUTURE_EPOCH &&
        decide ((10 : Epoch).toNat < validator.exitEpoch.toNat) &&
        decide (validator.exitEpoch.toNat ≤ (10 : Epoch).toNat + 11)) &&
    balanceAt state (0 : ValidatorIndex).toNat == 2048000000000

/-- The raised state has the facts of `reserveFacts`. -/
theorem reserveFacts_raised : reserveFacts raised = true := by
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have h : (match (processPendingConsolidations booked (by decide) >>=
        processEffectiveBalanceUpdates).map reserveFacts with
      | .ok b => b
      | .error _ => false) = true := by
    decide +kernel
  unfold raised
  revert h
  cases processPendingConsolidations booked (by decide) >>= processEffectiveBalanceUpdates <;>
    simp [Except.map]

/-- The near exit reserve of the raised state over eleven epochs holds V at 2048 ETH.

The raised state is still at epoch 10, the epoch whose processing settles the consolidation.

V is active there, and its exit epoch 21 lies in the window `(10, 21]`. -/
theorem target_in_exit_reserve :
    2048000000000 ≤ Models.Network.exitReserveWithin raised 11 := by
  have facts := reserveFacts_raised
  simp only [reserveFacts, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at facts
  obtain ⟨⟨⟨slot, active⟩, near⟩, balance⟩ := facts
  -- Slot 80 is the first slot of epoch 10 on the minimal preset, with 8 slots an epoch.
  have epoch : getCurrentEpoch raised = 10 := by
    simp only [getCurrentEpoch, slot]
    decide
  have member : (0 : ValidatorIndex) ∈ Models.Network.activeVoters raised := by
    unfold Models.Network.activeVoters
    rw [epoch]
    exact List.mem_toFinset.mpr (List.elem_iff.mp active)
  unfold Models.Network.exitReserveWithin Models.stake
  rw [← balance]
  exact Finset.single_le_sum (f := fun v : ValidatorIndex => balanceAt raised v.toNat)
    (fun _ _ => Nat.zero_le _) (Finset.mem_filter.mpr ⟨member, by rw [epoch]; exact near⟩)

#print axioms target_in_exit_reserve

/-! ## The same consolidation from PQ, into a target that stores its own maximum -/

/-- Compounding credentials whose bytes 1 and 2 hold 8192, little-endian: `0x00`, `0x20`.

Before spec c49bb00df they stored a cap; since then only byte 0, `0x02`, is read. -/
def storedCap : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => if i.val = 1 then 0 else if i.val = 2 then 32 else 2

/-- The target V from PQ: active, not exiting, with 32 ETH and a stored maximum of 8192 ETH. -/
def pqTarget : Validator :=
  { pubkey := ⟨Vector.replicate 48 1⟩
    withdrawalCredentials := storedCap
    effectiveBalance := 32000000000
    slashed := false
    activationEligibilityEpoch := 0
    activationEpoch := 0
    exitEpoch := FAR_FUTURE_EPOCH
    withdrawableEpoch := FAR_FUTURE_EPOCH
    xmssPubkey := Validator.zeroKey
    vrfRoot := Validator.zeroKey
    maxEffectiveBalance := Preset.minimal.MAX_EFFECTIVE_BALANCE_IZAR }

/-- The source S from PQ: 8160 ETH under the same maximum, exit epoch 5, withdrawable epoch 9. -/
def pqSource : Validator :=
  { pubkey := ⟨Vector.replicate 48 2⟩
    withdrawalCredentials := storedCap
    effectiveBalance := 8160000000000
    slashed := false
    activationEligibilityEpoch := 0
    activationEpoch := 0
    exitEpoch := 5
    withdrawableEpoch := 9
    xmssPubkey := Validator.zeroKey
    vrfRoot := Validator.zeroKey
    maxEffectiveBalance := Preset.minimal.MAX_EFFECTIVE_BALANCE_IZAR }

/-- A bid with no value, at PQ. -/
def pqBid : ExecutionPayloadBid Preset.minimal .pq where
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

/-- The PQ state at slot 80, epoch 10, with V, S and the consolidation of S into V. -/
def p0 : BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 1, 0⟩
  latestBlockHeader := ⟨70, 1, Vector.replicate 32 6, Vector.replicate 32 0,
    Vector.replicate 32 8⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 4))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[pqTarget, pqSource] rfl
  balances := ⟨#[32000000000, 8160000000000], rfl⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], rfl⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0], rfl⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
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
  earliestExitEpoch := fun _ => 20
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], rfl⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], rfl⟩
  pendingConsolidations := fun _ => ⟨#[⟨1, 0⟩], rfl⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => pqBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], rfl⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun h => absurd h.2 (by decide)
  builderPqRegistrations := fun h => absurd h.2 (by decide)
  -- Position 10 mod 3 carries epoch 10, so the churn of epoch 10 reads; the others keep epoch 0.
  attestingSets := fun _ => Vector.ofFn fun i => if i.val = 1 then .empty 10 else default
  coreEntryBalance := fun _ => 0

/-- The PQ state after V books its exit, or `p0` if the booking fails.

`pqBooked_ok` shows that it does not fail. -/
def pqBooked : BeaconState Preset.minimal .pq :=
  match initiateValidatorExit Config.minimal p0 0 with
  | .ok state => state
  | .error _ => p0

/-- From PQ the booking of V's exit succeeds and gives `pqBooked`. -/
theorem pqBooked_ok : initiateValidatorExit Config.minimal p0 0 = .ok pqBooked := by
  -- `Except` here has no `DecidableEq`, so the kernel decides that the result is `ok`.
  have h : (match initiateValidatorExit Config.minimal p0 0 with
      | .ok _ => true | .error _ => false) = true := by
    decide +kernel
  unfold pqBooked
  revert h
  cases initiateValidatorExit Config.minimal p0 0 <;> simp

#print axioms pqBooked_ok

/-- From PQ, V books its exit at its effective balance of 32 ETH, and leaves at epoch 21.

The booking leaves 32 ETH of the 64 ETH churn of epoch 21 to consume. -/
theorem pq_target_books_32 :
    initiateValidatorExit Config.minimal p0 0 = .ok pqBooked ∧
      p0.validators.data[0]?.map (·.effectiveBalance) = some 32000000000 ∧
      pqBooked.validators.data[0]?.map (·.exitEpoch) = some 21 ∧
      pqBooked.exitBalanceToConsume (by decide) = 32000000000 := by
  exact ⟨pqBooked_ok, rfl, by decide +kernel⟩

#print axioms pq_target_books_32

/-- From PQ, V's cap is the maximum of 8192 ETH that its record stores. -/
theorem pqTarget_cap_8192 :
    maxEffectiveBalanceAtFork Preset.minimal .pq pqTarget = 8192000000000 := by
  decide +kernel

#print axioms pqTarget_cap_8192

/-- After the booking, S's withdrawable epoch ≤ the settling epoch < V's exit epoch.

That is 9 ≤ 11 < 21. -/
theorem pq_source_settles_before_exit :
    pqBooked.validators.data[1]?.map (·.withdrawableEpoch) = some 9 ∧
      getCurrentEpoch pqBooked + 1 = 11 ∧
      pqBooked.validators.data[0]?.map (·.exitEpoch) = some 21 := by
  decide +kernel

#print axioms pq_source_settles_before_exit

/-- What the control reads of V in a PQ state, as `readTarget` does at Heze.

Its activity is the epoch predicate `isActiveValidator`, not membership in an attesting set. -/
def readTargetPq (state : BeaconState Preset.minimal .pq) :
    Option (Gwei × Gwei × Epoch × Bool) := do
  let validator ← state.validators.data[0]?
  return (← state.balances.data[0]?, validator.effectiveBalance, validator.exitEpoch,
    isActiveValidator validator 11)

/-- From PQ the consolidation moves 8160 ETH to V, whose balance becomes 8192 ETH.

The update then raises V to 8192 ETH effective balance, its stored maximum.

V still has exit epoch 21, and it is active at the settling epoch 11. -/
theorem pq_target_active_at_8192 :
    (processPendingConsolidations pqBooked (by decide) >>= processEffectiveBalanceUpdates).map
        readTargetPq = .ok (some (8192000000000, 8192000000000, 21, true)) := by
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have h : (match (processPendingConsolidations pqBooked (by decide) >>=
        processEffectiveBalanceUpdates).map readTargetPq with
      | .ok x => decide (x = some (8192000000000, 8192000000000, 21, true))
      | .error _ => false) = true := by
    decide +kernel
  revert h
  cases (processPendingConsolidations pqBooked (by decide) >>= processEffectiveBalanceUpdates).map
    readTargetPq <;> simp

#print axioms pq_target_active_at_8192

end EthLib.Consensus.TargetExitControl
