import EthLib.Consensus.Transition.UpgradePq
import EthLib.Consensus.Transition.Withdrawals
import EthLib.Consensus.Transition.EpochUpdates

/-!
# From spec d296c473b a PQ validator can hold an effective balance above its cap, unswept

Arbitrary-state controls (b) and (c) of workbench#13 r444, for spec `pq-fast/gloas-min` at
d296c473b.

The states are constructed Heze states at slot 80, epoch 10, on the minimal preset.

They are not runs from genesis.

The model at this head does not yet carry d296c473b, so two of its functions are translated
here, line for line:
- `specMaxEffectiveBalance` is PQ `get_max_effective_balance` (pq/beacon-chain.md, "Modified
  `get_max_effective_balance`"): bytes 1 and 2 of compounding credentials, little-endian, in ETH,
  when the value is in `[MIN_ACTIVATION_BALANCE, MAX_EFFECTIVE_BALANCE_PQ]`.
- `specMerge` is `merge_consolidation_registrations` (pq/fork.md), on the registry, the balances
  and the registrations; the pending queues it retargets are empty in these states.

Everything else is the model's own: `computeValidators`, `computeAttesterRecords`, `hasSeat`,
`processEffectiveBalanceUpdates` and `getValidatorsSweepWithdrawals`.

- (b) `crossing_*`: a registered compounding validator with stored cap 100 ETH and effective
  balance 2000 ETH crosses the upgrade unchanged and seated.
  Its effective balance is above its PQ cap, which was 2048 ETH at Heze.
  With 2001 ETH, inside the hysteresis band, the update keeps 2000 ETH and the sweep withdraws
  nothing.
- (c) `merged_*`: a consolidation entry folds a 600 ETH source into a 400 ETH target with stored
  cap 100 ETH.
  The target's effective balance becomes 1000 ETH, at most 2048 ETH, so its cap stays 100 ETH.
  It is seated, above its cap, and the update and the sweep leave it as in (b).

The sweep's partial arm reads `get_effective_balance_cap`, which for a seated validator is
`get_max_effective_balance`: 100 ETH at d296c473b (`*_spec_sweep_skips`), 2048 ETH in the model at
this head. The effective balance equals neither, so both withdraw nothing.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.CapAboveControl

open Base Uint64 Serialization.Ssz

instance : Inhabited Validator :=
  ⟨⟨⟨Vector.replicate 48 0⟩, Vector.replicate 32 0, 0, false, 0, 0, 0, 0⟩⟩

/-- `MAX_EFFECTIVE_BALANCE_PQ` at d296c473b: 8192 ETH. -/
def maxEffectiveBalancePq : Gwei := 8192000000000

/-- PQ `get_max_effective_balance` at d296c473b, on the minimal preset. -/
def specMaxEffectiveBalance (v : Validator) : Gwei :=
  if hasCompoundingWithdrawalCredential v then
    -- Bytes 1 and 2 of the credentials, little-endian, count whole increments.
    let increments := v.withdrawalCredentials[1].toNat + 256 * v.withdrawalCredentials[2].toNat
    let largest := increments * Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat
    if Preset.minimal.MIN_ACTIVATION_BALANCE.toNat ≤ largest ∧
        largest ≤ maxEffectiveBalancePq.toNat then
      largest.toUInt64
    else Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA
  else Preset.minimal.MIN_ACTIVATION_BALANCE

/-- PQ `set_max_effective_balance` at d296c473b, for 8192 ETH: bytes 1 and 2 become 8192. -/
def setCapPq (v : Validator) : Validator :=
  { v with withdrawalCredentials := Vector.ofFn fun i : Fin 32 =>
      if i.val = 1 then 0 else if i.val = 2 then 32 else v.withdrawalCredentials[i] }

/-- Whether PQ data starts with `PQ_CONSOLIDATION_PREFIX`, 16 zero bytes. -/
def isEntry (r : ValidatorPQRegistration) : Bool :=
  (List.finRange 16).all fun i => r.pqData[i.val]'(by omega) == 0

/-- The BLS public key of the target, in the last 48 bytes of a consolidation entry. -/
def entryTarget (r : ValidatorPQRegistration) : Cryptography.Bls.BLSPubkey :=
  ⟨Vector.ofFn fun i : Fin 48 => r.pqData[16 + i.val]'(by omega)⟩

/-- `merge_consolidation_registrations` at d296c473b, at `epoch`, on the registry, the balances and
the registrations. -/
def specMerge (epoch : Epoch) (vs : Array Validator) (bs : Array Gwei)
    (regs : Array ValidatorPQRegistration) :
    Array Validator × Array Gwei × Array ValidatorPQRegistration :=
  let keyHolders := (regs.filter (!isEntry ·)).map (·.validatorIndex)
  let step := fun (acc : Array Validator × Array Gwei × List Nat) (r : ValidatorPQRegistration) =>
    let (vs, bs, targets) := acc
    if !isEntry r then acc else
    match vs.findIdx? (·.pubkey == entryTarget r) with
    | none => acc
    | some t =>
      let s := r.validatorIndex.toNat
      if !keyHolders.contains t.toUInt64 then acc
      else if !hasCompoundingWithdrawalCredential vs[t]! then acc
      else if credentialAddress vs[t]!.withdrawalCredentials !=
          credentialAddress vs[s]!.withdrawalCredentials then acc
      else
        -- The target takes the source's balance; the source exits now, with nothing left.
        let bs := bs.set! t (bs[t]! + bs[s]!)
        let bs := bs.set! s 0
        let vs := vs.set! s
          { vs[s]! with effectiveBalance := 0, exitEpoch := epoch, withdrawableEpoch := epoch }
        (vs, bs, targets ++ [t])
  let (vs, bs, targets) := regs.foldl step (vs, bs, [])
  -- Each target's effective balance is its new balance, rounded down, up to 8192 ETH.
  let vs := targets.eraseDups.foldl (fun vs t =>
      let balance := bs[t]!
      let effective := min (balance - balance % Preset.minimal.EFFECTIVE_BALANCE_INCREMENT)
        maxEffectiveBalancePq
      let v := { vs[t]! with effectiveBalance := effective }
      vs.set! t (if Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA < effective then setCapPq v
        else v)) vs
  (vs, bs, regs.filter (!isEntry ·))

/-- The partial arm of PQ `get_validators_sweep_withdrawals` at d296c473b, with
`get_effective_balance_cap` read through `specMaxEffectiveBalance`. -/
def specSweepPartial (state : BeaconState Preset.minimal .pq) (index : ValidatorIndex)
    (v : Validator) (balance : Gwei) : Bool :=
  let cap := if isActiveValidator v (getCurrentEpoch state) && !hasSeat state (by decide) index
    then v.effectiveBalance else specMaxEffectiveBalance v
  hasExecutionWithdrawalCredential v && v.effectiveBalance == cap && cap < balance

/-- Compounding credentials with address `0x0a…0a` and `cap` ETH in bytes 1 and 2. -/
def credentials (cap : Nat) : Bytes32 :=
  Vector.ofFn fun i : Fin 32 =>
    if i.val = 0 then 2 else if i.val = 1 then (cap % 256).toUInt8
    else if i.val = 2 then (cap / 256).toUInt8 else if i.val < 12 then 0 else 10

/-- `0x01` credentials with the same address. -/
def eth1Credentials : Bytes32 :=
  Vector.ofFn fun i : Fin 32 => if i.val = 0 then 1 else if i.val < 12 then 0 else 10

/-- A key registration of `index` with PQ data `7…7`. -/
def keyOf (index : ValidatorIndex) : ValidatorPQRegistration := ⟨index, Vector.replicate 64 7⟩

/-- A consolidation entry of `index` into the validator with key `1…1`. -/
def entryOf (index : ValidatorIndex) : ValidatorPQRegistration :=
  ⟨index, Vector.ofFn fun i : Fin 64 => if i.val < 16 then 0 else 1⟩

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
  blobKzgCommitments := ⟨#[], Nat.zero_le _⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- A bid with no value, at PQ. -/
def pqBid : ExecutionPayloadBid Preset.minimal .pq :=
  { hezeBid with blobKzgCommitments := ⟨#[], Nat.zero_le _⟩ }

/-- A sync committee with one repeated key. -/
def committee : SyncCommittee Preset.minimal :=
  ⟨Vector.replicate _ ⟨Vector.replicate 48 3⟩, ⟨Vector.replicate 48 3⟩⟩

/-- A closed Heze state at slot 80, epoch 10 finalized, with the registry, balances and
registrations given. -/
def hezeWith (vs : Array Validator) (bs : Array Gwei) (regs : Array ValidatorPQRegistration) :
    BeaconState Preset.minimal .hegota where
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
  validators := .ofData vs (fun h => absurd h (by decide))
  balances := ⟨bs, fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨bs.map fun _ => 0, fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨bs.map fun _ => 0, fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨bs.map fun _ => 0, fun h => absurd h (by decide)⟩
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
  latestExecutionPayloadBid := fun _ => hezeBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], Nat.zero_le _⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨regs⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  attesterRecords := fun h => absurd h (by decide)

/-- A closed PQ state at slot 80, epoch 10, with the registry, balances, records and
registrations given. -/
def pqWith (vs : Array Validator) (bs : Array Gwei) (records : Array AttesterRecord)
    (regs : Array ValidatorPQRegistration) : BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 10⟩
  latestBlockHeader := ⟨70, 1, Vector.replicate 32 6, Vector.replicate 32 0,
    Vector.replicate 32 8⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 4))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData vs (fun h => absurd h (by decide))
  balances := ⟨bs, fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨bs.map fun _ => 0, fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨bs.map fun _ => 0, fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨10, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨bs.map fun _ => 0, fun h => absurd h (by decide)⟩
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
  latestExecutionPayloadBid := fun _ => pqBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], Nat.zero_le _⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨regs⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩
  attesterRecords := fun _ => ⟨records⟩

/-- The one record of a seat for validator 0, as the upgrade writes it. -/
def seat0 : Array AttesterRecord := #[⟨0, GENESIS_EPOCH, FAR_FUTURE_EPOCH⟩]

/-! ## (b) A stored cap below the effective balance, across the upgrade -/

/-- A registered compounding validator with stored cap 100 ETH at 2000 ETH effective. -/
def capped : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, credentials 100, 2000000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- The Heze state: `capped` with 2001 ETH, registered with a key. -/
def crossingPre : BeaconState Preset.minimal .hegota :=
  hezeWith #[capped] #[2001000000000] #[keyOf 0]

/-- At Heze the cap of `capped` is 2048 ETH, so its effective balance is within it. -/
theorem crossing_heze_capped :
    withdrawalMaxEffectiveBalance Preset.minimal .hegota capped = 2048000000000 ∧
      capped.effectiveBalance ≤ withdrawalMaxEffectiveBalance Preset.minimal .hegota capped := by
  decide +kernel

#print axioms crossing_heze_capped

/-- The upgrade keeps `capped` as it is. -/
theorem crossing_computeValidators :
    computeValidators (2 ^ 14) crossingPre = .ok #[capped] := by
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have h : (match computeValidators (2 ^ 14) crossingPre with
      | .ok x => decide (x = #[capped]) | .error _ => false) = true := by
    decide +kernel
  revert h
  cases computeValidators (2 ^ 14) crossingPre <;> simp

#print axioms crossing_computeValidators

/-- The upgrade gives `capped` a seat. -/
theorem crossing_computeAttesterRecords : computeAttesterRecords 1 crossingPre = .ok seat0 := by
  -- The kernel does not reduce `mergeSort`; the one candidate is already in order.
  simp only [computeAttesterRecords, pqSignerIndices]
  rw [List.mergeSort_of_pairwise]
  all_goals first | decide +kernel | rfl

#print axioms crossing_computeAttesterRecords

/-- The PQ state after the upgrade, with the registry and records of the upgrade. -/
def crossingPost : BeaconState Preset.minimal .pq :=
  pqWith #[capped] #[2001000000000] seat0 #[keyOf 0]

/-- After the upgrade `capped` holds a seat, its PQ cap is 100 ETH, and its effective balance of
2000 ETH is above that cap. -/
theorem crossing_above_cap :
    hasSeat crossingPost (by decide) 0 = true ∧
      specMaxEffectiveBalance capped = 100000000000 ∧
      specMaxEffectiveBalance capped < capped.effectiveBalance := by
  decide +kernel

#print axioms crossing_above_cap

/-- The effective balance update keeps 2000 ETH: 2001 ETH is inside the hysteresis band. -/
theorem crossing_effective_kept :
    (processEffectiveBalanceUpdates crossingPost).map
        (·.validators.data.map (·.effectiveBalance)) = .ok #[2000000000000] := by
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have h : (match (processEffectiveBalanceUpdates crossingPost).map
        (·.validators.data.map (·.effectiveBalance)) with
      | .ok x => decide (x = #[2000000000000]) | .error _ => false) = true := by
    decide +kernel
  revert h
  cases (processEffectiveBalanceUpdates crossingPost).map
        (·.validators.data.map (·.effectiveBalance)) <;> simp

#print axioms crossing_effective_kept

/-- The sweep of the model withdraws nothing. -/
theorem crossing_sweep_none :
    (getValidatorsSweepWithdrawals crossingPost (by decide) 0 #[]).map (·.1.size) = .ok 0 := by
  rfl

#print axioms crossing_sweep_none

/-- With the d296c473b cap of 100 ETH, the partial arm of the sweep does not fire either. -/
theorem crossing_spec_sweep_skips :
    specSweepPartial crossingPost 0 capped 2001000000000 = false := by
  decide +kernel

#print axioms crossing_spec_sweep_skips

/-! ## (c) A merge target above its cap -/

/-- The target: a registered compounding validator with stored cap 100 ETH at 400 ETH. -/
def target : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, credentials 100, 400000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- The source: an active `0x01` validator with the same address, holding 600 ETH. -/
def source : Validator :=
  ⟨⟨Vector.replicate 48 2⟩, eth1Credentials, 32000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- The target after the merge: 1000 ETH effective, its cap unchanged. -/
def mergedTarget : Validator := { target with effectiveBalance := 1000000000000 }

/-- The source after the merge: no effective balance, exited and withdrawable at epoch 10. -/
def mergedSource : Validator :=
  { source with effectiveBalance := 0, exitEpoch := 10, withdrawableEpoch := 10 }

/-- The merge folds the source into the target and removes the consolidation entry. -/
theorem merged_specMerge :
    specMerge 10 #[target, source] #[400000000000, 600000000000] #[keyOf 0, entryOf 1] =
      (#[mergedTarget, mergedSource], #[1000000000000, 0], #[keyOf 0]) := by
  decide +kernel

#print axioms merged_specMerge

/-- The Heze state after the merge, which the rest of the upgrade reads. -/
def mergedPre : BeaconState Preset.minimal .hegota :=
  hezeWith #[mergedTarget, mergedSource] #[1000000000000, 0] #[keyOf 0]

/-- The rest of the upgrade keeps the target as the merge left it. -/
theorem merged_computeValidators :
    (computeValidators (2 ^ 14) mergedPre).map (·[0]?) = .ok (some mergedTarget) := by
  -- `Except` here has no `DecidableEq`, so the kernel decides the `ok` value instead.
  have h : (match (computeValidators (2 ^ 14) mergedPre).map (·[0]?) with
      | .ok x => decide (x = some mergedTarget) | .error _ => false) = true := by
    decide +kernel
  revert h
  cases (computeValidators (2 ^ 14) mergedPre).map (·[0]?) <;> simp

#print axioms merged_computeValidators

/-- The upgrade gives the target a seat. -/
theorem merged_computeAttesterRecords : computeAttesterRecords 1 mergedPre = .ok seat0 := by
  simp only [computeAttesterRecords, pqSignerIndices]
  rw [List.mergeSort_of_pairwise]
  all_goals first | decide +kernel | rfl

#print axioms merged_computeAttesterRecords

/-- The PQ state after the upgrade; the exited source is kept as the merge left it. -/
def mergedPost : BeaconState Preset.minimal .pq :=
  pqWith #[mergedTarget, mergedSource] #[1000000000000, 0] seat0 #[keyOf 0]

/-- After the upgrade the target holds a seat, its PQ cap is 100 ETH, and its effective balance of
1000 ETH is above that cap. -/
theorem merged_above_cap :
    hasSeat mergedPost (by decide) 0 = true ∧
      specMaxEffectiveBalance mergedTarget = 100000000000 ∧
      specMaxEffectiveBalance mergedTarget < mergedTarget.effectiveBalance := by
  decide +kernel

#print axioms merged_above_cap

/-- The effective balance update keeps 1000 ETH for the target. -/
theorem merged_effective_kept :
    (processEffectiveBalanceUpdates mergedPost).map
        (·.validators.data[0]?.map (·.effectiveBalance)) = .ok (some 1000000000000) := by
  rfl

#print axioms merged_effective_kept

/-- The sweep of the model withdraws nothing from the target. -/
theorem merged_sweep_none :
    (getValidatorsSweepWithdrawals mergedPost (by decide) 0 #[]).map
        (·.1.toList.filter (·.validatorIndex == 0) |>.length) = .ok 0 := by
  rfl

#print axioms merged_sweep_none

/-- With the d296c473b cap of 100 ETH, the partial arm of the sweep does not fire for it. -/
theorem merged_spec_sweep_skips :
    specSweepPartial mergedPost 0 mergedTarget 1000000000000 = false := by
  decide +kernel

#print axioms merged_spec_sweep_skips

end EthLib.Consensus.CapAboveControl
