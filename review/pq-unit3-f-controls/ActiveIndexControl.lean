import EthLib.Consensus.Proofs.Accessors

/-!
# From PQ the checked active-index read succeeds past `2^64`

Arbitrary-state control for `getActiveValidatorIndicesChecked_eq_error` and
`lt_of_getActiveValidatorIndicesChecked_ok`, which hold before PQ.

From Gloas the registry has no size bound, so a PQ state can hold an active validator at
position `2^64`. The state `big` holds `2^64 + 1` copies of one active validator, and one attester
record, for index 0. It is not a run from genesis, and nothing evaluates the registry: every
read of it goes through lemmas about `Array.replicate`.

- `big_large`: the premise `large` of `_eq_error` holds on `big` at epoch 10: the active position
  `2^64` is not below `2^64`.
- `big_checked`: the checked read returns `.ok [0]`, the record indices, since from PQ it converts
  no position (Accessors.lean:213–214).
- `eq_error_fails`: so the conclusion of `_eq_error` fails on `big`.
- `lt_ok_fails`: the premises of `lt_of_…_ok` hold on `big` at position `2^64`, and its
  conclusion `2^64 < 2^64` fails.
-/

namespace EthLib.Consensus.ActiveIndexControl

open Base Uint64 Serialization.Ssz

/-- An active compounding validator with 32 ETH and no exit. -/
def active : Validator :=
  ⟨⟨Vector.replicate 48 8⟩, Vector.replicate 32 2, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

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
  blobKzgCommitments := ⟨#[], fun h => absurd h (by decide)⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A PQ state at slot 80, epoch 10: `2^64 + 1` copies of `active`, and one record for index 0.

Only the registry and the records are read; the other lists are left short. -/
def big : BeaconState Preset.minimal .pq where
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
  validators := .ofData (Array.replicate (2 ^ 64 + 1) active) (fun h => absurd h (by decide))
  balances := ⟨#[], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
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
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨#[⟨0, GENESIS_EPOCH, FAR_FUTURE_EPOCH⟩]⟩

/-- The registry of `big` reads `active` at every position below `2^64 + 1`. -/
theorem big_read {position : Nat} (inside : position < 2 ^ 64 + 1) :
    big.validators.data[position]? = some active := by
  simp [big, RootedForkList.ofData, inside]

/-- The premise `large` of `getActiveValidatorIndicesChecked_eq_error` holds on `big`. -/
theorem big_large :
    ¬ ∀ position (inside : position < big.validators.data.size),
      isActiveValidatorAtFork .pq big.validators.data[position] 10 = true →
        position < 2 ^ 64 := by
  intro bounded
  have inside : 2 ^ 64 < big.validators.data.size := by simp [big, RootedForkList.ofData]
  have read := big_read (position := 2 ^ 64) (by omega)
  rw [Array.getElem?_eq_getElem inside] at read
  have := bounded (2 ^ 64) inside (by rw [Option.some.inj read]; decide)
  omega

#print axioms big_large

/-- The checked read on `big` returns the record indices. -/
theorem big_checked : getActiveValidatorIndicesChecked big 10 = .ok [0] := by
  have records : (big.attesterRecords (Nat.le_refl _)).data =
      #[⟨0, GENESIS_EPOCH, FAR_FUTURE_EPOCH⟩] := rfl
  have zero : big.validators.data[(0 : ValidatorIndex).toNat]? = some active :=
    big_read (by decide)
  simp only [getActiveValidatorIndicesChecked, getActiveValidatorIndices, getAttesterIndices,
    isAttestingValidator, getAttesterRecord?, show Fork.pq ≤ Fork.pq from Nat.le_refl _,
    ↓reduceIte, ↓reduceDIte, records]
  simp only [List.map_cons, List.map_nil, List.filter_cons, List.filter_nil, zero]
  have found : Array.find? (fun x : AttesterRecord => x.validatorIndex == 0)
      #[(⟨0, GENESIS_EPOCH, FAR_FUTURE_EPOCH⟩ : AttesterRecord)] =
      some ⟨0, GENESIS_EPOCH, FAR_FUTURE_EPOCH⟩ := rfl
  have attesting : (isActiveValidator active 10 && decide (GENESIS_EPOCH ≤ (10 : Epoch)) &&
      decide ((10 : Epoch) < FAR_FUTURE_EPOCH)) = true := by decide
  simp only [found, attesting, ↓reduceIte, List.mergeSort_singleton]

#print axioms big_checked

/-- The conclusion of `getActiveValidatorIndicesChecked_eq_error` fails on `big`. -/
theorem eq_error_fails : getActiveValidatorIndicesChecked big 10 ≠ .error (.arith .overflow) := by
  rw [big_checked]
  exact fun h => nomatch h

#print axioms eq_error_fails

/-- The premises of `lt_of_getActiveValidatorIndicesChecked_ok` hold on `big` at position `2^64`,
and its conclusion fails there. -/
theorem lt_ok_fails :
    getActiveValidatorIndicesChecked big 10 = .ok [0] ∧
      big.validators.data[2 ^ 64]? = some active ∧
      isActiveValidatorAtFork .pq active 10 = true ∧ ¬ 2 ^ 64 < 2 ^ 64 :=
  ⟨big_checked, big_read (by omega), by decide, Nat.lt_irrefl _⟩

#print axioms lt_ok_fails

end EthLib.Consensus.ActiveIndexControl
