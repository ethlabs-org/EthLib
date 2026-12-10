import EthLib.Consensus.Transition.EpochPending

/-!
# From PQ a deposit with an invalid BLS signature creates a registered validator

Arbitrary-state control for `depositsWitnessed_of_before` (workbench#2 7507948904).

Before PQ, every key in the registry came from a deposit with a valid BLS signature.

From PQ that clause needs the disjunct `.pq ≤ fork ∧ isXmssPubkey key`.

The state `q0` is a PQ state at slot 80, epoch 10, on the minimal preset, with an empty registry.

It is not a run from genesis.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.

The pending deposit `xmssDeposit` has a key with the XMSS deposit prefix, 16 zero bytes.

It has compounding credentials, 32 ETH, and a signature of 96 zero bytes.

- `rejectAll` rejects every BLS signature, so under it no deposit signature is valid.
  `xmssDeposit_signature_invalid` shows the deposit check never returns `.ok true`.
- `createsValidator_xmss`: for every choice of checks, `createsValidator` accepts the deposit.
  It reads no signature: the XMSS branch follows the BLS-credential test (PqDepositIdentity).
- `xmssDeposit_inserted`: under `rejectAll`, `applyPendingDepositPq` succeeds.
  The registry then holds one unexited validator with the deposit's key.
  It also holds one registration of that validator.
- `xmssDeposit_inserted_any`: the same result for every choice of checks.
- `blsDeposit_rejected`: the same deposit without the XMSS prefix is not inserted under `rejectAll`.
  So the bypass is what lets the deposit in.
-/

namespace EthLib.Consensus.XmssDepositControl

open Base Uint64 Serialization.Ssz

/-- Checks that reject every signature. -/
def rejectAll : SignatureChecks where
  verify _ _ _ := false
  fastAggregateVerify _ _ _ := false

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

/-- A closed PQ state at slot 80, epoch 10, with an empty registry. -/
def q0 : BeaconState Preset.minimal .pq where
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
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨#[]⟩

/-- A key with the XMSS deposit prefix: 16 zero bytes, then 32 bytes of 7. -/
def xmssKey : Cryptography.Bls.BLSPubkey :=
  ⟨Vector.replicate 16 (0 : UInt8) ++ Vector.replicate 32 (7 : UInt8)⟩

/-- The same key with its first byte changed, so it has no XMSS prefix. -/
def blsKey : Cryptography.Bls.BLSPubkey :=
  ⟨Vector.ofFn fun i : Fin 48 => if i.val = 0 then 1 else if i.val < 16 then 0 else 7⟩

/-- A 32 ETH deposit with compounding credentials and a signature of 96 zero bytes. -/
def depositFor (key : Cryptography.Bls.BLSPubkey) : PendingDeposit :=
  ⟨key, Vector.replicate 32 2, 32000000000, Vector.replicate 96 0, 0⟩

/-- The XMSS-prefixed deposit. -/
def xmssDeposit : PendingDeposit := depositFor xmssKey

/-- Under `rejectAll` the deposit signature is not valid: the check never returns `.ok true`. -/
theorem xmssDeposit_signature_invalid :
    isValidDepositSignature Config.minimal rejectAll xmssDeposit.pubkey
      xmssDeposit.withdrawalCredentials xmssDeposit.amount xmssDeposit.signature ≠ .ok true := by
  simp only [isValidDepositSignature, isValidDepositMessageSignature]
  cases liftSsz (computeDomain Config.minimal DOMAIN_DEPOSIT) <;> simp [bind, Except.bind]
  split <;> simp [pure, Except.pure, rejectAll]

#print axioms xmssDeposit_signature_invalid

/-- For every choice of checks, the XMSS deposit creates a validator without reading a signature. -/
theorem createsValidator_xmss (checks : SignatureChecks) :
    PqDepositIdentity.createsValidator Config.minimal checks xmssDeposit = .ok true := by
  have credentials :
      (xmssDeposit.withdrawalCredentials[0] == BLS_WITHDRAWAL_PREFIX[0]) = false := by decide
  have xmss : PqDepositIdentity.isXmssDeposit xmssDeposit = true := by decide
  simp only [PqDepositIdentity.createsValidator, credentials, xmss]
  rfl

#print axioms createsValidator_xmss

/-- What the control reads of a state after the deposit.

It holds one validator with the deposit's key and no exit, and one registration of index 0.

Its balance is that of the deposit. -/
def inserted (result : Except TransitionError (BeaconState Preset.minimal .pq)) : Bool :=
  match result with
  | .ok after =>
    after.validators.data.size == 1 &&
      (after.validators.data[0]?.any fun v =>
        v.pubkey == xmssKey && v.exitEpoch == FAR_FUTURE_EPOCH) &&
      ((after.validatorPqRegistrations (by decide)).data.map (·.validatorIndex)) == #[0] &&
      after.balances.data == #[32000000000]
  | .error _ => false

/-- Under `rejectAll` the XMSS deposit is inserted and registered. -/
theorem xmssDeposit_inserted :
    inserted (applyPendingDepositPq Config.minimal rejectAll q0 (by decide) xmssDeposit) =
      true := by
  decide +kernel

#print axioms xmssDeposit_inserted

/-- For every choice of checks the XMSS deposit is inserted and registered. -/
theorem xmssDeposit_inserted_any (checks : SignatureChecks) :
    inserted (applyPendingDepositPq Config.minimal checks q0 (by decide) xmssDeposit) = true := by
  have same : applyPendingDepositPq Config.minimal checks q0 (by decide) xmssDeposit =
      applyPendingDepositPq Config.minimal rejectAll q0 (by decide) xmssDeposit := by
    simp only [applyPendingDepositPq, createsValidator_xmss]
  rw [same]
  exact xmssDeposit_inserted

#print axioms xmssDeposit_inserted_any

/-- Without the XMSS prefix the same deposit is not inserted under `rejectAll`.

The registry stays empty. -/
theorem blsDeposit_rejected :
    (match applyPendingDepositPq Config.minimal rejectAll q0 (by decide) (depositFor blsKey) with
      | .ok after => after.validators.data.size == 0
      | .error _ => false) = true := by
  decide +kernel

#print axioms blsDeposit_rejected

end EthLib.Consensus.XmssDepositControl
