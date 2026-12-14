import EthLib.Consensus.Proofs.Transition.Operations
import EthLib.Consensus.Proofs.Transition.RegisteredDeposits

/-!
# From PQ a deposit without BLS credentials inserts a validator with no signature check

This is the XMSS deposit control, ported to the current library for pq-orbit-swarm task 351.

Before PQ, every key in the registry came from a deposit with a valid BLS signature.

From PQ, `applyPendingDeposit` adds a validator for a new key with non-BLS withdrawal credentials.

It reads no signature on that path (spec 2f7a0fe35).

So the keys clause of `DepositsWitnessed` needs the disjunct `.pq ≤ fork` and non-BLS credentials.

The third case of `applyPendingDeposit_cases` has the same disjunct.

It gives a necessary condition for the insertion, not a signature that was checked.

The state `q0` is a PQ state at slot 80, epoch 10, on the minimal preset, with an empty registry.

It is not a run from genesis.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.

The pending deposit `xmssDeposit` has a key that opens with `XMSS_DEPOSIT_PREFIX`.

So the key is not legacy, and the validator it adds holds the deposit's key and does not exit.

The deposit has compounding credentials, 32 ETH, and a signature of 96 zero bytes.

- `rejectAll` rejects every signature.
  `signature_rejected` shows that under it the deposit check never returns `.ok true`.
- `xmssDeposit_inserted`: under `rejectAll`, `applyPendingDeposit` succeeds.
  The registry then holds one validator with the deposit's key and no exit, and 32 ETH.
- `xmssDeposit_inserted_any`: the same result for every choice of checks.
- `oldKeys_fails`: under `rejectAll`, the keys clause before PQ fails after the insertion.
  It fails for every set of inputs.
  That clause asks for a deposit among the inputs whose signature the check accepts.
- `depositsWitnessed_after`: the current `DepositsWitnessed` holds after the insertion.
  Its witness is the deposit itself, through the non-BLS credential disjunct.
- `blsDeposit_ignored`: the same deposit with BLS credentials leaves the state unchanged.
  So the credentials, not the signature, decide the insertion.
- `legacyDeposit_exits`: the same deposit to a key without the XMSS prefix is also inserted.
  Its key is legacy, so its validator exits at once, at the current epoch 10.
  The old control's contrast, that such a deposit is not inserted, no longer holds.
-/

namespace EthLib.Consensus.XmssDepositControl

open Base Uint64 Serialization.Ssz

/-- Checks that reject every signature. -/
def rejectAll : SignatureChecks where
  verify _ _ _ := false
  fastAggregateVerify _ _ _ := false
  xmssVerify _ _ _ := false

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
  blobKzgCommitments := ⟨#[], Nat.zero_le _⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A closed PQ state at slot 80, epoch 10, with an empty registry. -/
def q0 : BeaconState Preset.minimal .pq where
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
  validators := .ofData #[] (fun h => absurd h (by decide))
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
  payloadExpectedWithdrawals := fun _ => ⟨#[], Nat.zero_le _⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun h => absurd h.2 (by decide)
  builderPqRegistrations := fun h => absurd h.2 (by decide)
  validatorPreregistrations := fun _ => ⟨#[]⟩
  builderPreregistrations := fun _ => ⟨#[]⟩
  attestingSets := fun _ => Vector.replicate _ default
  coreEntryBalance := fun _ => 0

/-- A key with `XMSS_DEPOSIT_PREFIX`, 12 zero bytes, then 36 bytes of 7. -/
def xmssKey : Cryptography.Bls.BLSPubkey :=
  ⟨Vector.replicate 12 (0 : UInt8) ++ Vector.replicate 36 (7 : UInt8)⟩

/-- A 32 ETH deposit to `xmssKey` with a signature of 96 zero bytes. -/
def depositWith (credentials : Bytes32) : PendingDeposit :=
  ⟨xmssKey, credentials, 32000000000, Vector.replicate 96 0, 0⟩

/-- The deposit with compounding credentials, which are not BLS credentials. -/
def xmssDeposit : PendingDeposit := depositWith (Vector.replicate 32 2)

/-- The same deposit with BLS credentials, prefix `0x00`. -/
def blsDeposit : PendingDeposit := depositWith (Vector.replicate 32 0)

/-- The key of `xmssDeposit` is not legacy, its credentials are not BLS ones.

A deposit to it names the validator by the key itself. -/
theorem xmssDeposit_shape :
    isLegacyPubkey xmssDeposit.pubkey.bytes = false ∧
      xmssDeposit.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0] ∧
      blsDeposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0] ∧
      validatorDepositRecordPubkey .pq xmssDeposit.pubkey xmssDeposit.withdrawalCredentials =
          xmssKey := by
  decide +kernel

#print axioms xmssDeposit_shape

/-- Under `rejectAll` no deposit signature is valid: the check never returns `.ok true`. -/
theorem signature_rejected (pubkey : Cryptography.Bls.BLSPubkey) (credentials : Bytes32)
    (amount : Gwei) (signature : Cryptography.Bls.BLSSignature) :
    isValidDepositSignature Config.minimal rejectAll pubkey credentials amount signature ≠
      .ok true := by
  simp only [isValidDepositSignature, isValidDepositMessageSignature]
  cases liftSsz (computeDomain Config.minimal DOMAIN_DEPOSIT) <;> simp [bind, Except.bind]
  split <;> simp [pure, Except.pure, rejectAll]

#print axioms signature_rejected

/-- What the control reads of a state after the deposit.

It holds one validator, with the key `xmssKey`, no exit, and a balance of 32 ETH.

Its XMSS key is the last 36 bytes of `xmssKey`.

No deposit is pending. -/
def inserted (result : Except TransitionError (BeaconState Preset.minimal .pq)) : Bool :=
  match result with
  | .ok after =>
    validatorKeys after == [xmssKey] &&
      (after.validators.data[0]?.any fun v =>
        v.xmssPubkey == Vector.replicate 36 7 && v.exitEpoch == FAR_FUTURE_EPOCH) &&
      after.balances.data == #[32000000000] &&
      (after.pendingDeposits (by decide)).data.isEmpty
  | .error _ => false

/-- Under `rejectAll` the deposit is inserted. -/
theorem xmssDeposit_inserted :
    inserted (applyPendingDeposit Config.minimal rejectAll q0 xmssDeposit) = true := by
  decide +kernel

#print axioms xmssDeposit_inserted

/-- The deposit reaches no validator of `q0`. -/
private theorem fresh (deposit : PendingDeposit) :
    depositTargetPosition q0 deposit.pubkey deposit.withdrawalCredentials = none := by
  have empty : q0.validators.data = #[] := rfl
  simp [depositTargetPosition, empty]

/-- For every choice of checks a deposit with non-BLS credentials has the same result on `q0`.

No signature is read on that path. -/
theorem nonBls_checks_unread (deposit : PendingDeposit)
    (credentials : deposit.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
    (checks : SignatureChecks) :
    applyPendingDeposit Config.minimal checks q0 deposit =
      applyPendingDeposit Config.minimal rejectAll q0 deposit := by
  simp only [applyPendingDeposit, fresh, credentials, and_false, ↓reduceIte,
    show Fork.pq ≤ Fork.pq from by decide]

#print axioms nonBls_checks_unread

/-- For every choice of checks the deposit is inserted. -/
theorem xmssDeposit_inserted_any (checks : SignatureChecks) :
    inserted (applyPendingDeposit Config.minimal checks q0 xmssDeposit) = true := by
  rw [nonBls_checks_unread _ xmssDeposit_shape.2.1]
  exact xmssDeposit_inserted

#print axioms xmssDeposit_inserted_any

/-- The keys clause of `DepositsWitnessed` before PQ, under `rejectAll`.

Each key of the registry is the key of a deposit among the inputs.

The check accepts the signature of that deposit. -/
def OldKeys (inputs : DepositData → Prop) (state : BeaconState Preset.minimal .pq) : Prop :=
  ∀ key ∈ validatorKeys state, ∃ data, inputs data ∧ data.pubkey = key ∧
    isValidDepositSignature Config.minimal rejectAll data.pubkey data.withdrawalCredentials
      data.amount data.signature = .ok true

/-- The deposit succeeds, and after it the keys clause before PQ fails, whatever the inputs. -/
theorem oldKeys_fails (inputs : DepositData → Prop) :
    ∃ after, applyPendingDeposit Config.minimal rejectAll q0 xmssDeposit = .ok after ∧
      ¬ OldKeys inputs after := by
  have read := xmssDeposit_inserted
  cases result : applyPendingDeposit Config.minimal rejectAll q0 xmssDeposit with
  | error => rw [result] at read; simp [inserted] at read
  | ok after =>
    rw [result] at read
    simp only [inserted, Bool.and_eq_true, beq_iff_eq] at read
    refine ⟨after, rfl, fun old => ?_⟩
    obtain ⟨data, -, -, valid⟩ := old xmssKey (by rw [read.1.1.1]; exact List.mem_singleton_self _)
    exact signature_rejected _ _ _ _ valid

#print axioms oldKeys_fails

/-- The deposit succeeds, and after it the current `DepositsWitnessed` holds.

Its inputs are the deposit alone, which witnesses the key through its non-BLS credentials. -/
theorem depositsWitnessed_after :
    ∃ after, applyPendingDeposit Config.minimal rejectAll q0 xmssDeposit = .ok after ∧
      DepositsWitnessed Config.minimal rejectAll (· = xmssDeposit.depositData) after := by
  have read := xmssDeposit_inserted
  cases result : applyPendingDeposit Config.minimal rejectAll q0 xmssDeposit with
  | error => rw [result] at read; simp [inserted] at read
  | ok after =>
    rw [result] at read
    simp only [inserted, Bool.and_eq_true, beq_iff_eq] at read
    obtain ⟨⟨⟨keys, -⟩, -⟩, empty⟩ := read
    refine ⟨after, rfl, ⟨fun key member => ?_, fun _ deposit member => ?_⟩⟩
    · rw [keys, List.mem_singleton] at member
      exact ⟨_, rfl, member.symm, .inr ⟨by decide, xmssDeposit_shape.2.1⟩⟩
    · exact absurd member (by simp [Array.isEmpty_iff.mp empty])

#print axioms depositsWitnessed_after

/-- With BLS credentials the same deposit leaves the state unchanged, for every choice of checks. -/
theorem blsDeposit_ignored (checks : SignatureChecks) :
    applyPendingDeposit Config.minimal checks q0 blsDeposit = .ok q0 := by
  have bls : blsDeposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0] := by decide
  simp only [applyPendingDeposit, fresh, show Fork.hegota ≤ Fork.pq from by decide, bls, and_self,
    ↓reduceIte]
  rfl

#print axioms blsDeposit_ignored

/-- The key of `xmssKey` with its first byte changed to 1, so it is legacy. -/
def legacyKey : Cryptography.Bls.BLSPubkey :=
  ⟨Vector.ofFn fun i : Fin 48 => if i.val = 0 then 1 else if i.val < 12 then 0 else 7⟩

/-- The deposit of `xmssDeposit` to `legacyKey`. -/
def legacyDeposit : PendingDeposit :=
  ⟨legacyKey, Vector.replicate 32 2, 32000000000, Vector.replicate 96 0, 0⟩

/-- What the control reads of a state after the legacy deposit.

It holds one validator, whose exit epoch is the current epoch 10, and a balance of 32 ETH. -/
def exitedAtOnce (result : Except TransitionError (BeaconState Preset.minimal .pq)) : Bool :=
  match result with
  | .ok after =>
    after.validators.data.size == 1 &&
      (after.validators.data[0]?.any fun v => v.exitEpoch == 10) &&
      after.balances.data == #[32000000000]
  | .error _ => false

/-- For every choice of checks the legacy deposit is inserted, and its validator exits at once. -/
theorem legacyDeposit_exits (checks : SignatureChecks) :
    isLegacyPubkey legacyDeposit.pubkey.bytes = true ∧
      exitedAtOnce (applyPendingDeposit Config.minimal checks q0 legacyDeposit) = true := by
  refine ⟨by decide +kernel, ?_⟩
  rw [nonBls_checks_unread _ (by decide)]
  decide +kernel

#print axioms legacyDeposit_exits

end EthLib.Consensus.XmssDepositControl
