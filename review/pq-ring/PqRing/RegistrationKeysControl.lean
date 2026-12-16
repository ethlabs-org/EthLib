import EthLib.Consensus.Proofs.Transition.PqRegistrations

/-!
# In Heze two consolidation entries repeat a key

This is the registration keys control, ported to the current library for pq-orbit-swarm task 351.

It checks that the old form of `PqRegistrationsDistinct` fails on the current Heze rules.

The old form had the key of every validator registration distinct, consolidation entries included.

The current form reads the keys through `validatorPqKeys`, which skips consolidation entries.

The key of a registration is `pqKey`, the first 40 bytes of its 80 bytes of PQ data.

That is the width at upstream-ready 3cfe84014; at 89dee62f9 it was the first 36 of 72.

The state `heze` is a constructed minimal Heze state at slot 80, not a run from genesis.

It holds three active validators with no exit, whose credentials name one address:

- validator 0, `target`, has compounding credentials and a self-registration;
- validators 1 and 2, `sourceA` and `sourceB`, have `0x01` credentials and no registration.

Each source sends a registration request that names `target` as its target.

Its zero prefix precedes the target key, and its sweep threshold is zero.

The rule is `processValidatorPqRegistrationRequest`, at work/pq-orbit-upstream-ready ccfa50275.

A consolidation entry skips the key check there.

It needs an active target with a self-registration and a zero threshold.

So the two consolidation entries repeat one key, the zero key.

- `entries_consolidate`: after both requests, the entries of 1 and 2 consolidate into 0.
- `requests_register`: both requests succeed, and the registrations are of 0, 1 and 2.
- `keys_repeat`: the entries repeat a key.
  So the old form, with the key of every entry distinct, fails after them.
- `distinct_before` and `distinct_after`: the current `PqRegistrationsDistinct` holds.
  It holds before the requests and after them.
  It has keys distinct over the entries that hold a key, and owners distinct.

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
    FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey, 0⟩

/-- The validator that the others consolidate into, with compounding credentials. -/
def target : Validator := validatorWith 9 2 64000000000

/-- A validator with `0x01` credentials and the address of `target`. -/
def sourceA : Validator := validatorWith 8 1 32000000000

/-- Another validator with `0x01` credentials and the address of `target`. -/
def sourceB : Validator := validatorWith 7 1 32000000000

/-- The PQ data of `target`'s self-registration. -/
def keyData : PQData := Vector.replicate 80 3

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
  validatorPqRegistrations := fun _ => ⟨#[⟨0, 0, keyData, 0, 70⟩]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  builderPreregistrations := fun h => absurd h (by decide)
  attestingSets := fun h => absurd h (by decide)
  coreEntryBalance := fun h => absurd h (by decide)

/-- The consolidation request of a source into `target`, from the shared address.

Its zero prefix precedes the target key, and its sweep threshold is zero. -/
def requestOf (source : Validator) : ValidatorPQRegistrationRequest :=
  ⟨address, source.pubkey, Vector.replicate 32 (0 : UInt8) ++ target.pubkey.bytes, 0⟩

/-- Both requests, in turn. -/
def both : Except TransitionError (BeaconState Preset.minimal .hegota) := do
  let middle ← processValidatorPqRegistrationRequest heze (by decide) (requestOf sourceA)
  processValidatorPqRegistrationRequest middle (by decide) (requestOf sourceB)

/-- The keys of every registration, consolidation entries included.

The old form of `PqRegistrationsDistinct` had these distinct. -/
def allKeys (state : BeaconState Preset.minimal .hegota) : List (XMSSPubkey) :=
  (state.validatorPqRegistrations (by decide)).data.toList.map (pqKey ·.pqData)

/-- The owners of the registrations. -/
def owners (state : BeaconState Preset.minimal .hegota) : List ValidatorIndex :=
  (state.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)

/-- After both requests, the entries of 1 and 2 consolidate into 0, and the entry of 0 does not. -/
theorem entries_consolidate :
    (match both with
      | .ok after => ((after.validatorPqRegistrations (by decide)).data.toList.map
          fun r => (r.validatorIndex, r.targetIndex, isConsolidationEntry r)) ==
          [(0, 0, false), (1, 0, true), (2, 0, true)]
      | .error _ => false) = true := by
  decide +kernel

#print axioms entries_consolidate

/-- The current form is a conjunction of four `Nodup` facts, so the kernel can decide it. -/
instance (state : BeaconState Preset.minimal .hegota) :
    Decidable (PqRegistrationsDistinct state (by decide)) :=
  inferInstanceAs (Decidable ((validatorPqKeys state (by decide)).Nodup ∧
    ((state.validatorPqRegistrations (by decide)).data.toList.map (·.validatorIndex)).Nodup ∧
    ((state.builderPqRegistrations (by decide)).data.toList.map (·.pqData)).Nodup ∧
    ((state.builderPqRegistrations (by decide)).data.toList.map (·.builderPubkey)).Nodup))

/-- Heze lies in the forks that hold the registrations. -/
theorem hezeFork : Fork.hegota ≤ .hegota ∧ Fork.hegota < .pq := by decide

/-- What the control reads of the result.

The registrations are of 0, 1 and 2, the old form fails, and the current form holds. -/
def reads (result : Except TransitionError (BeaconState Preset.minimal .hegota)) : Bool :=
  match result with
  | .ok after =>
    owners after == [0, 1, 2] && !decide (allKeys after).Nodup &&
      decide (PqRegistrationsDistinct after hezeFork)
  | .error _ => false

/-- Both requests register their source, and the old form fails while the current one holds. -/
theorem requests_register : reads both = true := by
  unfold reads
  decide +kernel

#print axioms requests_register

/-- Before the requests the current form holds, and so does the old one. -/
theorem distinct_before :
    PqRegistrationsDistinct heze (by decide) ∧ (allKeys heze).Nodup := by
  decide +kernel

#print axioms distinct_before

/-- The requests succeed and register the two sources.

After them two entries repeat a key, so the old form fails. -/
theorem keys_repeat :
    ∃ after, both = .ok after ∧ owners after = [0, 1, 2] ∧ ¬ (allKeys after).Nodup := by
  have read := requests_register
  cases result : both with
  | error => rw [result] at read; simp [reads] at read
  | ok after =>
    rw [result] at read
    simp only [reads, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
      decide_eq_false_iff_not] at read
    exact ⟨after, rfl, read.1.1, read.1.2⟩

#print axioms keys_repeat

/-- After the requests the current `PqRegistrationsDistinct` holds.

Keys are distinct over the entries that hold a key, and owners are distinct. -/
theorem distinct_after :
    ∃ after, both = .ok after ∧ PqRegistrationsDistinct after (by decide) := by
  have read := requests_register
  cases result : both with
  | error => rw [result] at read; simp [reads] at read
  | ok after =>
    rw [result] at read
    simp only [reads, Bool.and_eq_true, decide_eq_true_eq] at read
    exact ⟨after, rfl, read.2⟩

#print axioms distinct_after

end EthLib.Consensus.RegistrationKeysControl
