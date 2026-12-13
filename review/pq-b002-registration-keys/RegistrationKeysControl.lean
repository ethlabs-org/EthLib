import EthLib.Consensus.Proofs.Transition.PqRegistrations

/-!
# From spec d296c473b two consolidation entries repeat a key in Heze

Arbitrary-state control for the restated `PqRegistrationsDistinct` (workbench#13 r444 (D), r448).

The state `heze` is a constructed minimal Heze state at slot 80, not a run from genesis.

It holds three active validators with no exit, whose credentials name one address:

- validator 0, `target`, has compounding credentials and a key registration;
- validators 1 and 2, `sourceA` and `sourceB`, have `0x01` credentials and no registration.

Each source sends a registration request.

Its PQ data is `PQ_CONSOLIDATION_PREFIX` followed by the public key of `target`.

The rule is heze/beacon-chain.md:646–661 at d296c473b.

- `requests_register`: both requests succeed, and the registrations are of 0, 1 and 2.
- `keys_repeat`: the two new entries have the same first 32 bytes.
  So the old form of `PqRegistrationsDistinct`, with every key distinct, fails after them.
- `distinct_before` and `distinct_after`: the restated form holds before and after.
  That form has keys distinct over the entries that hold a key, and owners distinct.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.RegistrationKeysControl

open Base Uint64 Serialization.Ssz

/-- The address in the credentials of the three validators. -/
def address : ExecutionAddress := Vector.replicate 20 10

/-- Credentials with a prefix byte that name `address`. -/
def credentials (kind : UInt8) : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => if i.val = 0 then kind else if i.val < 12 then 0 else 10

/-- An active validator with the given key and credentials, and no exit. -/
def validatorWith (key : UInt8) (kind : UInt8) (balance : Gwei) : Validator :=
  ⟨⟨Vector.replicate 48 key⟩, credentials kind, balance, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- The validator that the others consolidate into, with compounding credentials. -/
def target : Validator := validatorWith 9 2 64000000000

/-- A validator with `0x01` credentials and the address of `target`. -/
def sourceA : Validator := validatorWith 8 1 32000000000

/-- Another validator with `0x01` credentials and the address of `target`. -/
def sourceB : Validator := validatorWith 7 1 32000000000

/-- The key registration of `target`. -/
def keyData : Vector UInt8 64 := Vector.replicate 64 3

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

/-- A closed Heze state at slot 80 with the three validators; only `target` is registered. -/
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
  validators := .ofData #[target, sourceA, sourceB] (fun h => absurd h (by decide))
  balances := ⟨#[64000000000, 32000000000, 32000000000], fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0, 0], fun h => absurd h (by decide)⟩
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
  validatorPqRegistrations := fun _ => ⟨#[⟨0, keyData⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  attesterRecords := fun h => absurd h (by decide)

/-- Consolidation PQ data that names `target`. -/
def consolidationData : Vector UInt8 64 :=
  Vector.ofFn fun i : Fin 64 => if i.val < 16 then 0 else 9

/-- The consolidation request of a source, from the shared address. -/
def requestOf (source : Validator) : ValidatorPQRegistrationRequest :=
  ⟨address, source.pubkey, consolidationData⟩

/-- Both requests, in turn. -/
def both : Except TransitionError (BeaconState Preset.minimal .hegota) := do
  let middle ← processValidatorPqRegistrationRequest heze (by decide) (requestOf sourceA)
  processValidatorPqRegistrationRequest middle (by decide) (requestOf sourceB)

/-- The keys of every registration, consolidation entries included. -/
def allKeys (state : BeaconState Preset.minimal .hegota) : List Bytes32 :=
  (state.validatorPqRegistrations (by decide)).data.toList.map (pqKey ·.pqData)

/-- The owners of the registrations. -/
def owners (state : BeaconState Preset.minimal .hegota) : List ValidatorIndex :=
  (state.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)

/-- What the control reads of the result. -/
def reads (result : Except TransitionError (BeaconState Preset.minimal .hegota)) : Bool :=
  match result with
  | .ok after =>
    owners after == [0, 1, 2] && !decide (allKeys after).Nodup &&
      decide (validatorPqKeys after (by decide)).Nodup && decide (owners after).Nodup
  | .error _ => false

/-- Both requests register their source, and the old form fails while the new one holds. -/
theorem requests_register : reads both = true := by
  decide +kernel

#print axioms requests_register

/-- Before the requests the restated form holds, and so does the old one. -/
theorem distinct_before :
    PqRegistrationsDistinct heze (by decide) ∧ (allKeys heze).Nodup := by
  unfold PqRegistrationsDistinct
  decide +kernel

#print axioms distinct_before

/-- The requests succeed. After them two entries repeat a key, so the old form fails. -/
theorem keys_repeat :
    ∃ after, both = .ok after ∧ ¬ (allKeys after).Nodup := by
  have read := requests_register
  cases result : both with
  | error => rw [result] at read; simp [reads] at read
  | ok after =>
    rw [result] at read
    simp only [reads, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at read
    exact ⟨after, rfl, read.1.1.2⟩

#print axioms keys_repeat

/-- After the requests the restated form holds: keys distinct over key entries, owners distinct. -/
theorem distinct_after :
    ∃ after, both = .ok after ∧ (validatorPqKeys after (by decide)).Nodup ∧
      (owners after).Nodup := by
  have read := requests_register
  cases result : both with
  | error => rw [result] at read; simp [reads] at read
  | ok after =>
    rw [result] at read
    simp only [reads, Bool.and_eq_true, decide_eq_true_eq] at read
    exact ⟨after, rfl, read.1.2, read.2⟩

#print axioms distinct_after

end EthLib.Consensus.RegistrationKeysControl
