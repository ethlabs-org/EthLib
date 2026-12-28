import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ExitReserveBound

/-!
# From PQ a member of an attesting set need not be active

This is L7's arbitrary-state control, ported to the current library for pq-orbit-swarm task 352.

It shows why `Run.activated_of_source` takes the activation at the source as a premise.

It also shows why `mem_exitWindow_activated` takes `AttestingSetsActive`.

`source` is a constructed minimal PQ state at slot 80, epoch 10, not a run from genesis.

Its ring holds the set of epoch 10 with core `[0]` and orbit `[1]`.

Validator 1 activates at epoch 11 and exits at epoch 12.

- `attesting_not_active`: validator 1 attests at epoch 10 and is not active there.
- `activated_premise_fails`: validator 1 is a voter of `source`.
  It is not activated by the source's epoch.
  So the premise `activated` of `Run.activated_of_source` fails for the set `{1}` of voters.
- `not_attestingSetsActive`: `source` breaks `AttestingSetsActive`.
- `window_not_activated`: validator 1 exits at 12, in the window `10 < 12 ≤ 10 + 2`.
  So it is in `exitWindow source 2`, but it activates at 11, after the epoch 10.
  That is the conclusion of `mem_exitWindow_activated` failing at `source`.

A run keeps the members of its attesting sets active only under a lookahead bound.

That bound is `MIN_SEED_LOOKAHEAD + 1 ≤ MAX_SEED_LOOKAHEAD` (`Run.attestingSetsWellFormed`).

So this control does not refute either statement on a reached run with such a preset.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.AttesterActivityControl

open Base Uint64 Serialization.Ssz Models.Network

/-- The attesting set of epoch 10: core `[0]` and orbit `[1]`. -/
def set10 : AttestingSet Preset.minimal :=
  ⟨10, ⟨#[0], by decide⟩, ⟨#[1], by decide⟩, 1⟩

/-- The attesting set of epoch 11: core `[0]` and orbit `[2]`. -/
def set11 : AttestingSet Preset.minimal :=
  ⟨11, ⟨#[0], by decide⟩, ⟨#[2], by decide⟩, 1⟩

/-- An active, non-exiting validator with effective balance `b` Gwei and a fixed key byte. -/
def validatorWith (key : UInt8) (b : Gwei) : Validator :=
  { pubkey := ⟨Vector.replicate 48 key⟩
    withdrawalCredentials := Vector.replicate 32 2
    effectiveBalance := b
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

/-- Validator 1: activated at epoch 11, after the source's epoch 10, with its exit at epoch 12. -/
def entrant : Validator :=
  { pubkey := ⟨Vector.replicate 48 8⟩
    withdrawalCredentials := Vector.replicate 32 2
    effectiveBalance := 32000000000
    slashed := false
    activationEligibilityEpoch := 0
    activationEpoch := 11
    exitEpoch := 12
    withdrawableEpoch := 20
    xmssPubkey := Validator.zeroKey
    vrfRoot := Validator.zeroKey }

/-- The source: a PQ state at slot 80, epoch 10, whose epoch-10 orbit holds validator 1. -/
def source : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[validatorWith 7 32000000000, entrant,
    validatorWith 9 32000000000] rfl
  balances := ⟨#[32000000000, 32000000000, 32000000000], rfl⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0, 0], rfl⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0, 0], rfl⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0, 0], rfl⟩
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
  -- Each set sits at its epoch modulo 3: epoch 12 at 0, epoch 10 at 1, epoch 11 at 2.
  attestingSets := fun _ => #v[.empty 12, set10, set11]
  coreEntryBalance := fun _ => 0

/-- The source is at epoch 10. -/
theorem epoch_source : getCurrentEpoch source = 10 := by
  decide +kernel

/-- The source holds the set of epoch 10. -/
theorem reads : getAttestingSet source (by decide) 10 = .ok set10 := by
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have one : (getAttestingSet source (by decide) 10).toOption = some set10 := by
    decide +kernel
  revert one
  cases getAttestingSet source (by decide) 10 <;> simp [Except.toOption]

/-- Validator 1 is in the registry of the source as `entrant`. -/
theorem found_entrant : source.validators.data[(1 : ValidatorIndex).toNat]? = some entrant := by
  decide +kernel

/-- Validator 1 is a member of the set of epoch 10. -/
theorem member_set10 : (1 : ValidatorIndex) ∈ set10.members := by
  simp only [AttestingSet.members_eq_mergeSort, List.mem_mergeSort, set10]
  decide

/-- Validator 1 is among the active indices of the source at epoch 10. -/
theorem member_active : (1 : ValidatorIndex) ∈ getActiveValidatorIndices source 10 := by
  have pq : Fork.pq ≤ Fork.pq := by decide
  simp only [getActiveValidatorIndices, pq, ↓reduceDIte, reads]
  exact member_set10

/-- Validator 1 attests at epoch 10 and is not active there. -/
theorem attesting_not_active :
    source.validators.data[1]? = some entrant ∧
      (1 : ValidatorIndex) ∈ getActiveValidatorIndices source 10 ∧
      isAttestingAtFork source 1 entrant 10 = true ∧
      isActiveValidator entrant 10 = false := by
  have pq : Fork.pq ≤ Fork.pq := by decide
  refine ⟨found_entrant, member_active, ?_, by decide +kernel⟩
  simp only [isAttestingAtFork, pq, ↓reduceDIte]
  exact List.elem_eq_true_of_mem member_active

#print axioms attesting_not_active

/-- Validator 1 is a voter of the source, and it is not activated by the source's epoch.

So the premise `activated` of `Run.activated_of_source` fails for the voters `{1}`. -/
theorem activated_premise_fails :
    ({1} : Finset ValidatorIndex) ⊆ activeVoters source ∧
      ¬ ∀ v ∈ ({1} : Finset ValidatorIndex), ∃ validator,
        source.validators.data[v.toNat]? = some validator ∧
          validator.activationEpoch ≤ getCurrentEpoch source := by
  refine ⟨?_, fun activated => ?_⟩
  · intro v member
    rw [Finset.mem_singleton.mp member]
    unfold activeVoters
    rw [epoch_source]
    exact List.mem_toFinset.mpr member_active
  · obtain ⟨validator, found, early⟩ := activated 1 (Finset.mem_singleton_self 1)
    rw [found_entrant] at found
    cases found
    rw [epoch_source] at early
    exact absurd early (by decide)

#print axioms activated_premise_fails

/-- The source breaks `AttestingSetsActive`: validator 1 is in the set of epoch 10, not active. -/
theorem not_attestingSetsActive : ¬ AttestingSetsActive source := by
  intro active
  have := active (by decide) 10 set10 reads 1 member_set10 entrant found_entrant
  exact absurd this (by decide)

#print axioms not_attestingSetsActive

/-- Validator 1 exits within two epochs of the source's epoch 10, and activates after it.

So it is in `exitWindow source 2`, and it is not activated by the source's epoch. -/
theorem window_not_activated :
    (1 : ValidatorIndex) ∈ exitWindow source 2 ∧
      ¬ ∃ validator, source.validators.data[(1 : ValidatorIndex).toNat]? = some validator ∧
        validator.activationEpoch.toNat ≤ (getCurrentEpoch source).toNat := by
  refine ⟨Finset.mem_filter.mpr ⟨(activated_premise_fails.1 (Finset.mem_singleton_self 1)),
    by rw [found_entrant, epoch_source]; decide⟩, fun ⟨validator, found, early⟩ => ?_⟩
  rw [found_entrant] at found
  cases found
  rw [epoch_source] at early
  exact absurd early (by decide)

#print axioms window_not_activated

end EthLib.Consensus.AttesterActivityControl
