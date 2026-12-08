module

public import EthLib.Consensus.Proofs.Transition.PqDeposits
public import EthLib.Consensus.Transition.EpochPending

/-!
# A kernel control: a fresh winning PQ admission leaves the pending suffix

One closed PQ state on the minimal preset, built as a record, with no run from genesis.

It shows the failed preservation step only, and no witness to the `pendingTailRun_*` theorems.
-/

@[expose] public section

namespace EthLib.Consensus.PqPendingTailControl

-- The registry of `s0` holds two active validators, so its suffix from position 2 is empty.
--
-- Validator 0 has so much stake that the consolidation churn exceeds the activation balance.
--
-- Validator 1 has 16 ETH, the smallest active validator that a 32 ETH bid replaces.
--
-- The deposit names a fresh XMSS key with 32 ETH, which wins the admission at position 2.

open Base

/-- The pending suffix of `PendingTail.lean`, restated here, since that module does not build. -/
def PendingTail (count : Nat) (epoch : Epoch) {preset : Preset} {fork : Fork}
    (state : BeaconState preset fork) : Prop :=
  ∀ index validator, count ≤ index → state.validators.data[index]? = some validator →
    epoch < validator.activationEligibilityEpoch ∧ validator.activationEpoch = FAR_FUTURE_EPOCH

/-- An active compounding validator whose effective balance makes the churn large. -/
def whale : Validator :=
  ⟨⟨Vector.replicate 48 9⟩, Vector.replicate 32 2, 2 ^ 60, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- An active compounding validator with 16 ETH: the smallest replaceable validator. -/
def small : Validator :=
  ⟨⟨Vector.replicate 48 7⟩, Vector.replicate 32 2, 16000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- The key field of a fresh XMSS deposit: 16 zero bytes, then the XMSS public key. -/
def freshKey : Cryptography.Bls.BLSPubkey :=
  ⟨Vector.replicate 16 (0 : UInt8) ++ Vector.replicate 32 (5 : UInt8)⟩

/-- A fresh XMSS deposit of 32 ETH with compounding credentials. -/
def d0 : PendingDeposit :=
  ⟨freshKey, Vector.replicate 32 2, 32000000000, Vector.replicate 96 0, 0⟩

/-- Signature checks that accept nothing: an XMSS deposit reads none of them. -/
def checks0 : SignatureChecks :=
  ⟨fun _ _ _ => false, fun _ _ _ => false, fun _ _ _ => false⟩

/-- A closed PQ state at epoch 10 with the two validators, no registration and nothing finalized. -/
def s0 : BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨70, 1, Vector.replicate 32 6, Vector.replicate 32 0, Vector.replicate 32 8⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 4))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[whale, small] (fun h => absurd h (by decide))
  balances := ⟨#[2 ^ 60, 16000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0], fun h => absurd h (by decide)⟩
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
  proposerLookahead := fun _ => Vector.replicate _ 1
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ =>
    { parentBlockHash := Vector.replicate 32 1, parentBlockRoot := Vector.replicate 32 4
      blockHash := Vector.replicate 32 3, prevRandao := Vector.replicate 32 5
      feeRecipient := Vector.replicate 20 0, gasLimit := 0
      builderIndex := BUILDER_INDEX_SELF_BUILD, slot := 79, value := 0, executionPayment := 0
      blobKzgCommitments := ⟨#[], fun h => absurd h (by decide)⟩
      executionRequestsRoot := Vector.replicate 32 0 }
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩

/-- The deposit step on `s0`. -/
def run0 : Except TransitionError (BeaconState Preset.minimal .pq) :=
  applyPendingDepositPq Config.minimal checks0 s0 (by decide) d0

/-- The state after the step, or `s0` if it failed. -/
def after0 : BeaconState Preset.minimal .pq :=
  match run0 with
  | .ok after => after
  | .error _ => s0

/-- `Array.zip` is not exposed to the kernel, so the control reads it through lists. -/
theorem zip_eq_toList {α β : Type} (xs : Array α) (ys : Array β) :
    xs.zip ys = (xs.toList.zip ys.toList).toArray := by
  apply Array.ext'
  simp

/-- The step succeeds. -/
theorem run0_ok : run0 = .ok after0 := by
  have ok : run0.isOk = true := by
    simp only [run0, applyPendingDepositPq, getConsolidationChurnLimit, getTotalActiveBalance,
      getTotalBalance, sumMarked, zip_eq_toList]
    decide +kernel
  unfold after0
  cases h : run0 with
  | ok after => rfl
  | error e => rw [h] at ok; cases ok

/-- The step appends the fresh key at position 2, eligible at epoch 11 and active from epoch 15.

The outgoing validator 1 keeps activation 0 and gets the handover epoch 15 as its marker. -/
theorem after0_entries :
    (after0.validators.data.toList.map fun v =>
      (v.activationEligibilityEpoch, v.activationEpoch, v.exitEpoch)) =
      [(0, 0, FAR_FUTURE_EPOCH), (15, 0, FAR_FUTURE_EPOCH), (11, 15, FAR_FUTURE_EPOCH)] ∧
    (after0.validators.data[2]?.map (·.pubkey)) = some freshKey := by
  simp only [after0, run0, applyPendingDepositPq, getConsolidationChurnLimit,
    getTotalActiveBalance, getTotalBalance, sumMarked, zip_eq_toList]
  decide +kernel

/-- The entry at position 2 after the step, and the size of the registry. -/
theorem after0_two : after0.validators.data.size = 3 ∧ ∃ v,
    after0.validators.data[2]? = some v ∧ v.pubkey = freshKey ∧
      v.activationEligibilityEpoch = 11 ∧ v.activationEpoch = 15 ∧
      v.exitEpoch = FAR_FUTURE_EPOCH := by
  obtain ⟨entries, key⟩ := after0_entries
  refine ⟨by simpa using congrArg List.length entries, ?_⟩
  cases read : after0.validators.data[2]? with
  | none => rw [read] at key; cases key
  | some v =>
    rw [read] at key
    have entry := congrArg (·[2]?) entries
    simp only [List.getElem?_map, Array.getElem?_toList, read, Option.map_some,
      List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at entry
    exact ⟨v, rfl, Option.some.inj key, entry.1, entry.2.1, entry.2.2⟩

/-- The step's hypotheses in `PendingTail.lean` hold at `s0` for position 2 and epoch 10. -/
theorem s0_hypotheses :
    s0.finalizedCheckpoint.epoch ≤ 10 ∧ (10 : Epoch) < FAR_FUTURE_EPOCH ∧ PendingTail 2 10 s0 := by
  refine ⟨by decide, by decide, fun index validator lower found => ?_⟩
  have size : s0.validators.data.size = 2 := rfl
  rw [Array.getElem?_eq_none (by omega)] at found
  cases found

/-- The control: `s0` meets every hypothesis of the step, and the step leaves the suffix.

Position 2 gets activation epoch 15, so the suffix from position 2 is not pending. -/
theorem freshAdmission_leaves_pendingTail :
    ∃ after, applyPendingDepositPq Config.minimal checks0 s0 (by decide) d0 = .ok after ∧
      s0.finalizedCheckpoint.epoch ≤ 10 ∧ (10 : Epoch) < FAR_FUTURE_EPOCH ∧
      PendingTail 2 10 s0 ∧
      (∃ v, after.validators.data[2]? = some v ∧ v.pubkey = freshKey ∧
        v.activationEpoch = 15) ∧
      ¬ PendingTail 2 10 after := by
  obtain ⟨final, finite, tail⟩ := s0_hypotheses
  obtain ⟨-, v, read, key, -, activation, -⟩ := after0_two
  refine ⟨after0, run0_ok, final, finite, tail, ⟨v, read, key, activation⟩, fun broken => ?_⟩
  have far := (broken 2 v (Nat.le_refl _) read).2
  rw [activation] at far
  exact absurd far (by decide)

/-! ## The reader's question: which epochs may a later tail serve -/

/-- The candidate PQ tail: each entry from the position on is unscheduled or scheduled late.

Late means no earlier than the first activation epoch that a step at the epoch or later books. -/
def LateTail (count : Nat) (epoch : Epoch) {preset : Preset} {fork : Fork}
    (state : BeaconState preset fork) : Prop :=
  ∀ index validator, count ≤ index → state.validators.data[index]? = some validator →
    validator.activationEpoch = FAR_FUTURE_EPOCH ∨
      epoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ validator.activationEpoch.toNat

/-- The entrant is active at epoch 15, so a reader that asks for every epoch loses position 2.

It is inactive at epoch 14, the last epoch at or before `10 + MAX_SEED_LOOKAHEAD`.

The candidate tail holds after the step, with equality: `10 + 1 + 4 = 15`. -/
theorem after0_reader :
    isActiveAt after0 15 2 = true ∧ isActiveAt after0 14 2 = false ∧ LateTail 2 10 after0 := by
  obtain ⟨size, v, read, -, -, activation, exit⟩ := after0_two
  refine ⟨?_, ?_, fun index validator lower found => ?_⟩
  · simp only [isActiveAt, read, Option.map_some, Option.getD_some, isActiveValidator,
      activation, exit]
    decide
  · simp only [isActiveAt, read, Option.map_some, Option.getD_some, isActiveValidator,
      activation]
    simp
  · have inside := (Array.getElem?_eq_some_iff.mp found).1
    have two : index = 2 := by omega
    subst two
    rw [read] at found
    cases found
    right
    rw [activation]
    decide

end EthLib.Consensus.PqPendingTailControl
