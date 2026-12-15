import PqRing.BoundaryControl
import EthLib.Consensus.Proofs.DirectSafety.Apriori.Assembly

/-!
# Upgrades into PQ break the reserved replay of a slot's upgrades

Control for the crossing cut of `reservedReplay_upgrades`, for pq-orbit-swarm task 376.

`reservedReplay_upgrades` takes `within : PqUncrossed u.fork v.fork`.

This control shows that the premise is needed: on upgrades that cross into PQ the conclusion fails.

The reserve cut bounds a key's capped balance, `min (balance) (cap)`, by the tokens it holds.

Across the upgrade only a crossing credit adds tokens, and each needs a balance rise of its key.

From PQ the cap of a compounding key is its `sweepThreshold` field, up to 8,192 ETH.

At Heze the cap of a compounding key is 2,048 ETH, whatever that field holds.

So a capped balance above 2,048 ETH can rise across the upgrade by more than its balance.

That rise is the key's own balance, which Heze would otherwise have swept, and nothing is minted.

The behaviour is intended, and the reserve cut's ledger does not account for it.

The upgrade runs `process_validator_pq_registrations` at 60f972c2b (fork.md :162–203).

It passes the thresholds of that pass to `compute_validators`, which stores them in the field.

Two constructed Heze states sit at slot 80, the first slot of epoch 10, on the minimal preset.

With BoundaryControl's `config`, `PQ_FORK_EPOCH = 10`, so the upgrade to PQ is due there.

`heze` has sixteen compounding validators with one withdrawal address, none slashed.

- Validators 0 to 7 are targets, registered with a key, active from epoch 0 and not exiting.
  Each has an effective balance of 2,048 ETH, and target 0 a balance of 2,100 ETH.
- The other targets have a balance of 2,048 ETH.
- Validators 8 to 15 are sources, active from epoch 0 at an effective balance of 2,048 ETH.
  Source `8 + k` has a consolidation entry into target `k`, with the target's data and threshold.
- Source 8 has a balance of 6,092 ETH, and the other sources 6,144 ETH.

The registration pass moves each source's balance into its target.

It settles each target at 8,192 ETH and raises the target's threshold to that effective balance.

After the upgrade the targets are the only active validators, all at the PQ draw cap of 8,192 ETH.

So every draw of the upgrade accepts the candidate it reads, and the proof evaluates no hash.

Target 0 needs a cut of 8,192 ETH after the upgrade.

It held 2,048 ETH before, and the merge credit gives it at most its balance rise of 6,092 ETH.

That is 8,140 ETH, 52 ETH short.

This half reads the effective balance that the pass sets, not the threshold.

`hezePending` adds validator 16, registered with a key and still to activate at epoch 20.

Its balance is 2,100 ETH and its effective balance 2,048 ETH.

Its registration asks for a sweep threshold of 8,192 increments, in range, so 8,192 ETH.

The pass keeps the larger of that and the effective balance, and the upgrade stores 8,192 ETH.

So the capped balance of validator 16 rises from 2,048 to 2,100 ETH, with no token.

At draft d6491af02 this half read a cap that the upgrade stored in bytes 1 and 2 of the credentials.

There a threshold of 0 fell back to 2,048 ETH and rose to the balance, 2,100 ETH.

At 60f972c2b a threshold rises to the effective balance, so that witness no longer fails.

What the states are not:

- They carry no run premise, like BoundaryControl's state, and are not shown reachable.
- Every effective balance of both Heze input states is at most the Heze cap of 2,048 ETH.
  Some balances are above it, as Heze allows until the sweep.
- That ceiling is for the input states: after the merge each target is at 8,192 ETH.

The theorems:

- `upgrade_ok`: the upgrade from a state with the decided facts succeeds; both states have them.
- `reservedReplay_upgrades_merge_fails`: on `heze` the premises hold but `within`, and it fails.
- `reservedReplay_upgrades_threshold_fails`: the same on `hezePending`, through validator 16.
- `upgradeBalanceReplay_crossing_nonempty`: on `heze` the replay of the upgrades is not empty.
  So `upgradeBalanceReplay_electra_nil` needs `within` too.
-/

namespace EthLib.Consensus.ReservedCrossingControl

open Base Uint64 Serialization.Ssz DirectSafety DirectSafety.Apriori.Internal
open BoundaryControl (config hezeBid committee registration)

/-! ## The states -/

/-- Compounding credentials with bytes 1 to 11 zero and one withdrawal address. -/
def credentials : Bytes32 :=
  Vector.ofFn fun i => if i.val = 0 then 2 else if i.val < 12 then 0 else 7

/-- A compounding validator at 2,048 ETH, active from epoch 0 and not exiting. -/
def member (key : UInt8) : Validator :=
  ⟨⟨Vector.replicate 48 key⟩, credentials, 2048000000000, false, 0, 0,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey, 0⟩

/-- Validator 16 of `hezePending`: at 2,048 ETH, to activate at epoch 20. -/
def pending : Validator :=
  ⟨⟨Vector.replicate 48 40⟩, credentials, 2048000000000, false, 0, 20,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH, Validator.zeroKey, Validator.zeroKey, 0⟩

/-- The registration of validator 16: its key, and a sweep threshold of 8,192 increments. -/
def pendingRegistration : ValidatorPQRegistration :=
  { registration 16 with sweepThreshold := 8192 }

/-- The consolidation entry of `source` into `target`, written at slot 0, so finalized.

It repeats the PQ data and the sweep threshold of the target's own registration.

The upgrade applies it when the target has a registration for itself (`consolidationTargetStep`).

It reads neither the repeated data nor the threshold of the entry. -/
def consolidation (source target : Nat) : ValidatorPQRegistration :=
  ⟨source.toUInt64, target.toUInt64, (registration target).pqData,
    (registration target).sweepThreshold, 0⟩

/-- A Heze state at slot 80 with the given validators, balances and registrations. -/
def hezeWith (validators : Array Validator) (balances : Array Gwei)
    (registrations : Array ValidatorPQRegistration) : BeaconState Preset.minimal .hegota where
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
  validators := .ofData validators (fun h => absurd h (by decide))
  balances := ⟨balances, fun h => absurd h (by decide)⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 5))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ =>
    ⟨Array.replicate validators.size 0, fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ =>
    ⟨Array.replicate validators.size 0, fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨0, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨Array.replicate validators.size 0, fun h => absurd h (by decide)⟩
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
  payloadExpectedWithdrawals := fun _ => ⟨#[], by decide⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨registrations⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun h => absurd h (by decide)
  builderPreregistrations := fun h => absurd h (by decide)
  attestingSets := fun h => absurd h (by decide)
  coreEntryBalance := fun h => absurd h (by decide)

/-- The sixteen validators of `heze`: targets 0 to 7, then their sources. -/
def validators : Array Validator :=
  #[member 1, member 2, member 3, member 4, member 5, member 6, member 7, member 8,
    member 21, member 22, member 23, member 24, member 25, member 26, member 27, member 28]

/-- The balances of `heze`: target 0 at 2,100 ETH and its source at 6,092 ETH. -/
def balances : Array Gwei :=
  #[2100000000000, 2048000000000, 2048000000000, 2048000000000, 2048000000000, 2048000000000,
    2048000000000, 2048000000000, 6092000000000, 6144000000000, 6144000000000, 6144000000000,
    6144000000000, 6144000000000, 6144000000000, 6144000000000]

/-- The key registrations of the targets, then the consolidation entries of the sources. -/
def registrations : Array ValidatorPQRegistration :=
  #[registration 0, registration 1, registration 2, registration 3, registration 4,
    registration 5, registration 6, registration 7, consolidation 8 0, consolidation 9 1,
    consolidation 10 2, consolidation 11 3, consolidation 12 4, consolidation 13 5,
    consolidation 14 6, consolidation 15 7]

/-- The key bytes of the targets. -/
def targetKeys : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8]

/-- The key bytes of the sources. -/
def sourceKeys : List UInt8 := [21, 22, 23, 24, 25, 26, 27, 28]

/-- The key bytes of the validators of `hezePending`. -/
def keys : List UInt8 := targetKeys ++ sourceKeys ++ [40]

/-- Bytes 0 and 1 of the key derived from the BLS key whose bytes are all `key` differ. -/
def DerivedDiffers (key : UInt8) : Prop :=
  (computeLegacyXmssPubkey (Vector.replicate 48 key))[0] ≠
    (computeLegacyXmssPubkey (Vector.replicate 48 key))[1]

/-- Each target key derives a key whose bytes 0 and 1 differ.

Each key has its own kernel check: one derivation takes about half a gigabyte of kernel memory. -/
theorem targetKeys_differ : ∀ key ∈ targetKeys, DerivedDiffers key := by
  simp only [targetKeys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> (unfold DerivedDiffers; decide +kernel)

/-- Each source key derives a key whose bytes 0 and 1 differ, as for `targetKeys_differ`. -/
theorem sourceKeys_differ : ∀ key ∈ sourceKeys, DerivedDiffers key := by
  simp only [sourceKeys, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  and_intros <;> (unfold DerivedDiffers; decide +kernel)

/-- Each key of `keys` derives a key whose bytes 0 and 1 differ. -/
theorem keys_differ : ∀ key ∈ keys, DerivedDiffers key := by
  intro key member
  simp only [keys, List.mem_append, List.mem_singleton] at member
  rcases member with (target | source) | rfl
  · exact targetKeys_differ key target
  · exact sourceKeys_differ key source
  · unfold DerivedDiffers
    decide +kernel

/-- A validator whose BLS key bytes are all one key of `keys` derives a key whose bytes differ. -/
theorem derived_of_keys {pre : BeaconState Preset.minimal .hegota}
    (named : ∀ v ∈ pre.validators.data, ∃ key ∈ keys, v.pubkey.bytes = Vector.replicate 48 key) :
    ∀ v ∈ pre.validators.data, (computeLegacyXmssPubkey v.pubkey.bytes)[0] ≠
      (computeLegacyXmssPubkey v.pubkey.bytes)[1] := by
  intro v member
  obtain ⟨key, inKeys, same⟩ := named v member
  rw [same]
  exact keys_differ key inKeys

/-- The registrations that the upgrade reads at `heze`: the key registrations of the targets. -/
def selves : Array ValidatorPQRegistration :=
  #[registration 0, registration 1, registration 2, registration 3, registration 4,
    registration 5, registration 6, registration 7]

/-- The Heze state of the merge-target control. -/
def heze : BeaconState Preset.minimal .hegota := hezeWith validators balances registrations

/-- `heze` with validator 16, which asks for a threshold of 8,192 ETH and is still to activate. -/
def hezePending : BeaconState Preset.minimal .hegota :=
  hezeWith (validators.push pending) (balances.push 2100000000000)
    (registrations.push pendingRegistration)

/-! ## The upgrade succeeds -/

/-- What the upgrade reads of the state after the merge of consolidation entries.

Validators 0 to 7 are unslashed and active at epochs 10 and 11.

Every validator is at most at the draw cap, and every validator active at epoch 10 or 11 is at it.

No payment is due, and the quorum is computed; `upgrade_ok` takes the registrations. -/
def MergedFacts (m : BeaconState Preset.minimal .hegota) : Prop :=
  m.validators.data.size ≤ 32 ∧
    (∀ i < 8, i < m.validators.data.size ∧ (m.validators.data[i]?.all fun v =>
      !v.slashed && isActiveValidator v 10 && isActiveValidator v 11) = true) ∧
    (∀ v ∈ m.validators.data, v.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq) ∧
    (∀ v ∈ m.validators.data, isActiveValidator v 10 = true ∨ isActiveValidator v 11 = true →
      v.effectiveBalance.toNat = drawCap Preset.minimal .pq) ∧
    (∀ payment ∈ (m.builderPendingPayments (by decide)).elements.toArray,
      payment.withdrawal.amount = 0) ∧
    (match getBuilderPaymentQuorumThreshold m with | .ok _ => true | .error _ => false) = true

instance (m : BeaconState Preset.minimal .hegota) : Decidable (MergedFacts m) := by
  unfold MergedFacts
  infer_instance

/-- An epoch of 10 plus an offset of at most one is epoch 10 or 11. -/
theorem epoch_offset {e : Epoch} (ten : e = 10) {offset : Nat} (within : offset ≤ 1) :
    e + offset.toUInt64 = 10 ∨ e + offset.toUInt64 = 11 := by
  subst ten
  have cases : offset = 0 ∨ offset = 1 := by omega
  rcases cases with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

/-- A validator active after the upgrade was active before it, at the same epoch.

A registered validator is unchanged, and an unregistered one only exits earlier. -/
theorem active_of_upgraded {delay : Epoch} {m : BeaconState Preset.minimal .hegota}
    {sweepThresholds : Std.TreeMap Nat Gwei} {out : Array Validator}
    (ok : computeValidators delay m sweepThresholds = .ok out) (i : Nat)
    (hi : i < m.validators.data.size) (ho : i < out.size) {epoch : Epoch}
    (active : isActiveValidator out[i] epoch = true) :
    isActiveValidator m.validators.data[i] epoch = true := by
  obtain ⟨w, computed, eq⟩ := (computeValidators_spec ok).2 i hi ho
  rw [eq, upgradePqValidator_eq computed] at active
  split at active
  · exact active
  · simp only [isActiveValidator, upgradeSweepThreshold, upgradePqKeys, Bool.and_eq_true]
      at active ⊢
    obtain ⟨activated, below⟩ := active
    refine ⟨activated, decide_eq_true ?_⟩
    have below := of_decide_eq_true below
    rw [UInt64.min_def] at below
    split at below
    · exact below
    · exact UInt64.lt_trans below (UInt64.not_le.mp ‹_›)

/-- A validator that the upgrade reads a registration of is registered after the merge.

The merge keeps the registrations and the keys (`upgradeValidatorRegistrations_merge`). -/
theorem registered_of_merge {pre m : BeaconState Preset.minimal .hegota}
    (mergeOk : mergeConsolidationRegistrations pre = .ok m) {i : Nat}
    (named : ∃ r ∈ upgradeValidatorRegistrations pre, r.validatorIndex.toNat = i) :
    (pqRegisteredIndices m).contains i = true := by
  obtain ⟨r, member, index⟩ := named
  rw [← upgradeValidatorRegistrations_merge mergeOk] at member
  exact index ▸ pqRegisteredIndices_contains member

/-- The upgrade reads the self-registrations when no derived key can equal their keys.

Bytes 0 and 1 of each self-registration's key are equal, and those of each derived key differ.

So the kernel derives each key of a validator twice, not once per registration. -/
theorem kept_of_bytes {pre : BeaconState Preset.minimal .hegota}
    {selves : Array ValidatorPQRegistration}
    (derived : ∀ v ∈ pre.validators.data, (computeLegacyXmssPubkey v.pubkey.bytes)[0] ≠
      (computeLegacyXmssPubkey v.pubkey.bytes)[1])
    (own : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      isConsolidationEntry r = false → (pqKey r.pqData)[0] = (pqKey r.pqData)[1])
    (scan : (pre.validatorPqRegistrations (by decide)).data.filter
      (fun r => !isConsolidationEntry r) = selves) :
    upgradeValidatorRegistrations pre = selves := by
  rw [upgradeValidatorRegistrations_eq_filter, ← scan]
  apply Array.toList_inj.mp
  simp only [Array.toList_filter]
  apply List.filter_congr
  intro r member
  cases entry : isConsolidationEntry r
  · simp only [Bool.not_false, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true]
    cases found : (pre.validators.data.map fun v => computeLegacyXmssPubkey v.pubkey.bytes).contains
        (pqKey r.pqData)
    · rfl
    · obtain ⟨v, inside, same⟩ := Array.mem_map.mp (Array.contains_iff_mem.mp found)
      exact absurd (same ▸ own r (Array.mem_toList_iff.mp member) entry) (derived v inside)
  · rfl

/-- The getter reads every registration when no derived key can equal a registration's key.

Bytes 0 and 1 of each registration's key are equal, and those of each derived key differ. -/
theorem got_of_bytes {pre : BeaconState Preset.minimal .hegota}
    (derived : ∀ v ∈ pre.validators.data, (computeLegacyXmssPubkey v.pubkey.bytes)[0] ≠
      (computeLegacyXmssPubkey v.pubkey.bytes)[1])
    (own : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      (pqKey r.pqData)[0] = (pqKey r.pqData)[1]) :
    getValidatorPqRegistrations pre = (pre.validatorPqRegistrations (by decide)).data := by
  rw [getValidatorPqRegistrations_eq_filter]
  apply Array.toList_inj.mp
  simp only [Array.toList_filter]
  apply List.filter_eq_self.mpr
  intro r member
  simp only [Bool.not_eq_eq_eq_not, Bool.not_true]
  cases found : (pre.validators.data.map fun v => computeLegacyXmssPubkey v.pubkey.bytes).contains
      (pqKey r.pqData)
  · rfl
  · obtain ⟨v, inside, same⟩ := Array.mem_map.mp (Array.contains_iff_mem.mp found)
    exact absurd (same ▸ own r (Array.mem_toList_iff.mp member)) (derived v inside)

/-- The registration pass, with `selves` for the registrations that the upgrade reads.

It returns the state and the sweep thresholds, as `processValidatorPqRegistrations` does. -/
def passWith (selves : Array ValidatorPQRegistration) (pre : BeaconState Preset.minimal .hegota) :
    Except AccessorError (BeaconState Preset.minimal .hegota × Std.TreeMap Nat Gwei) := do
  let (creds, thresholds) ← selves.foldlM upgradeCredentialsStep (pre, ∅)
  let targets := (creds.validatorPqRegistrations (by decide)).data.foldl
    (consolidationTargetStep selves) []
  let (moved, applied) ← targets.foldlM (applyCappedConsolidation thresholds) (creds, [])
  raiseThresholds (applied.map (·.2)) thresholds moved

/-- When the upgrade reads `selves` at `pre`, the registration pass is `passWith selves`.

The switch of credentials keeps the registrations that the upgrade reads.

The kernel evaluates `passWith`; it cannot evaluate the search tree of the registrations read. -/
theorem pass_eq {selves : Array ValidatorPQRegistration} {pre : BeaconState Preset.minimal .hegota}
    (kept : upgradeValidatorRegistrations pre = selves)
    (got : getValidatorPqRegistrations pre = (pre.validatorPqRegistrations (by decide)).data) :
    processValidatorPqRegistrations pre = passWith selves pre := by
  have loop : upgradeCredentials pre = selves.foldlM upgradeCredentialsStep (pre, ∅) := by
    unfold upgradeCredentials
    rw [kept]
  unfold processValidatorPqRegistrations passWith
  rw [← loop]
  cases credsOk : upgradeCredentials pre with
  | error e => rfl
  | ok step =>
    obtain ⟨creds, thresholds⟩ := step
    have frame := upgradeCredentials_frame credsOk
    -- The targets read the getter, which reads every registration here.
    have targets : getConsolidationTargets creds =
        (creds.validatorPqRegistrations (by decide)).data.foldl
          (consolidationTargetStep selves) [] := by
      rw [frame.2.2.1]
      unfold getConsolidationTargets
      rw [got, kept, frame.1]
    simp only [bind, Except.bind, targets]

/-- When the upgrade reads `selves` at `pre`, the merged state is that of `passWith selves`. -/
theorem merge_eq {selves : Array ValidatorPQRegistration} {pre : BeaconState Preset.minimal .hegota}
    (kept : upgradeValidatorRegistrations pre = selves)
    (got : getValidatorPqRegistrations pre = (pre.validatorPqRegistrations (by decide)).data) :
    mergeConsolidationRegistrations pre = (·.1) <$> passWith selves pre := by
  unfold mergeConsolidationRegistrations
  rw [pass_eq kept got]

/-- The upgrade from a state at epoch 10 with the decided facts succeeds.

After the merge, the eight registered validators are active at the draw cap.

So the proposer and committee draws end whatever the hashes. -/
theorem upgrade_ok {pre : BeaconState Preset.minimal .hegota} (epoch : getCurrentEpoch pre = 10)
    (cap : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ Preset.minimal.MAX_EFFECTIVE_BALANCE_PQ)
    (matched : BalancesMatch pre)
    (registered : ∀ i < 8,
      ∃ r ∈ upgradeValidatorRegistrations (removeUnfinalizedPqRegistrations pre),
        r.validatorIndex.toNat = i)
    (inRegistry : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat < pre.validators.data.size)
    (supply : 2 * balanceSum pre < 2 ^ 64) (finalized : PqFinalizedNotAhead pre)
    (facts : (match mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations pre) with
      | .ok m => decide (MergedFacts m) | .error _ => false) = true) :
    ∃ post, upgradeToPq config pre = .ok post := by
  refine upgradeToPq_exists_ok_of_lookahead cap minSeedLookahead_pos_minimal
    (by decide) (by decide) (by decide) (by decide) (by decide) matched inRegistry supply
    (by rw [epoch]; decide) (by decide) (by rw [epoch]; decide) (by decide)
    (by rw [epoch]; decide) (by decide) (by decide) ?_ finalized
  intro m mergeOk
  rw [mergeOk] at facts
  obtain ⟨small, live, capped, atCap, zero, quorum⟩ := of_decide_eq_true facts
  have registered : ∀ i < 8, (pqRegisteredIndices m).contains i = true :=
    fun i lt => registered_of_merge mergeOk (registered i lt)
  have epochM : getCurrentEpoch m = getCurrentEpoch pre :=
    mergeConsolidationRegistrations_epoch (pre := removeUnfinalizedPqRegistrations pre) mergeOk
  -- Each of the eight validators is active at the epochs that the upgrade draws for.
  have liveAt : ∀ i < 8, ∀ {offset : Nat}, offset ≤ 1 →
      ∃ v, m.validators.data[i]? = some v ∧ v.slashed = false ∧
        isActiveValidator v (getCurrentEpoch pre + offset.toUInt64) = true := by
    intro i lt offset within
    obtain ⟨inside, facts⟩ := live i lt
    rw [Array.getElem?_eq_getElem inside] at facts
    simp only [Option.all_some, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at facts
    obtain ⟨⟨clean, ten⟩, eleven⟩ := facts
    refine ⟨_, Array.getElem?_eq_getElem inside, clean, ?_⟩
    rcases epoch_offset epoch within with same | same <;> rw [same] <;> assumption
  refine ⟨fun payment member nonzero => absurd (zero payment member) nonzero, ?_, ?_, ?_⟩
  · -- The quorum reads the total active balance, which the kernel computes.
    revert quorum
    cases getBuilderPaymentQuorumThreshold m with
    | ok q => exact fun _ => ⟨q, rfl⟩
    | error => simp
  · -- The proposers: every validator is at most at the cap, and validator 0 is active at it.
    intro delay out outOk post postValidators _ offset within
    have size := (computeValidators_spec outOk).1
    have few : post.validators.data.size ≤ 2 ^ 40 := by
      rw [postValidators, size]
      omega
    have keptCap : ∀ validator ∈ post.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq := by
      intro validator member
      rw [postValidators] at member
      obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
      have hi : i < m.validators.data.size := size ▸ ho
      rw [(computeValidators_kept outOk i hi ho).2.1]
      exact capped _ (Array.getElem_mem hi)
    obtain ⟨v, found, clean, active⟩ := liveAt 0 (by decide) within
    have upgraded := computeValidators_registered outOk found (registered 0 (by decide))
    have tenOrEleven : isActiveValidator v 10 = true ∨ isActiveValidator v 11 = true := by
      rcases epoch_offset epoch within with same | same <;> rw [same] at active
      · exact .inl active
      · exact .inr active
    refine ⟨few, ProposersDrawEnd.of_atCap (drawFits_presets .pq).2 keptCap
      ⟨upgradeSweepThreshold Preset.minimal
          (registrationThresholds (removeUnfinalizedPqRegistrations pre)) 0
          (upgradePqKeys (upgradePqData m 0) (computeRegisteredValidator m v)),
        Array.mem_of_getElem? (postValidators ▸ upgraded), active, fun _ => clean,
        atCap v (Array.mem_of_getElem? found) tenOrEleven⟩ few⟩
  · -- The committees: every slot of the epoch has members, and every active one is at the cap.
    intro post ok offset within
    have wellFormed := upgradeToPqMergedLookahead_attestingSetsWellFormed ok
    obtain ⟨ring, -⟩ := RingHolds.of_upgradeToPqMergedLookahead (by decide) ok
    obtain ⟨-, -, computed, -, -, -, slot, -⟩ := upgradeToPqMergedLookahead_steps ok
    have size := (computeValidators_spec computed).1
    have epochPost : getCurrentEpoch post = getCurrentEpoch pre := by
      rw [← epochM]
      simp only [getCurrentEpoch, slot]
    have offsetLe : offset ≤ 1 := within
    have few : post.validators.data.size ≤ 2 ^ 40 := by
      rw [size]
      omega
    have keptCap : ∀ validator ∈ post.validators.data,
        validator.effectiveBalance.toNat ≤ drawCap Preset.minimal .pq := by
      intro validator member
      obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
      have hi : i < m.validators.data.size := size ▸ ho
      rw [(computeValidators_kept computed i hi ho).2.1]
      exact capped _ (Array.getElem_mem hi)
    have activeCap : ∀ validator ∈ post.validators.data,
        isActiveValidator validator (getCurrentEpoch pre + offset.toUInt64) = true →
          validator.effectiveBalance.toNat = drawCap Preset.minimal .pq := by
      intro validator member active
      obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
      have hi : i < m.validators.data.size := size ▸ ho
      have before := active_of_upgraded computed i hi ho active
      rw [(computeValidators_kept computed i hi ho).2.1]
      refine atCap _ (Array.getElem_mem hi) ?_
      rcases epoch_offset epoch offsetLe with same | same <;> rw [same] at before
      · exact .inl before
      · exact .inr before
    have live : PqUpgradeLiveAt m (getCurrentEpoch m + offset.toUInt64) := by
      refine ⟨List.range 8, List.nodup_range, by decide, fun i inRange => ?_⟩
      obtain ⟨v, found, clean, active⟩ := liveAt i (List.mem_range.mp inRange) offsetLe
      exact ⟨v, found, registered i (List.mem_range.mp inRange), clean,
        by rw [epochM]; exact active⟩
    have enough := slots_le_active_of_upgradeToPqMergedLookahead (by decide) (by decide) ok
      offsetLe live
    rw [epochM] at enough
    have room : (ptcSize Preset.minimal .pq).toNat * post.validators.data.size < 2 ^ 64 := by
      rw [size]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ small) (by decide)
    have committeeRoom : post.validators.data.size *
        (Preset.minimal.MAX_COMMITTEES_PER_SLOT.toNat + 1) *
        Preset.minimal.SLOTS_PER_EPOCH.toNat < 2 ^ 64 := by
      rw [size]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small))
        (by decide)
    refine ⟨PtcDrawsEnd.of_atCap (drawFits_presets .pq).2 keptCap
      (PtcDrawable.full_of_active_atCap wellFormed.inRange wellFormed.active (by decide) enough
        activeCap) few room wellFormed.nodup wellFormed.inRange,
      wellFormed.nodup, wellFormed.inRange, fun pq => (ring pq _).mpr ?_, few, committeeRoom⟩
    unfold inWindow
    rw [epochPost]
    rcases epoch_offset epoch offsetLe with same | same <;> rw [same, epoch] <;> decide

#print axioms upgrade_ok

/-- The upgrade keeps the slot, so its epoch. -/
theorem epoch_upgraded {pre : BeaconState Preset.minimal .hegota}
    {post : BeaconState Preset.minimal .pq} (ok : upgradeToPq config pre = .ok post) :
    getCurrentEpoch post = getCurrentEpoch pre := by
  obtain ⟨merged, mid, mergedOk, upgraded, rfl⟩ := upgradeToPq_merged ok
  have epoch := mergeConsolidationRegistrations_epoch mergedOk
  obtain ⟨lookahead, window, lookaheadOk, -, rfl⟩ := upgradeToPqMerged_redraw upgraded
  obtain ⟨-, -, -, -, -, -, slot, -⟩ := upgradeToPqMergedLookahead_steps lookaheadOk
  have same : getCurrentEpoch { lookahead with ptcWindow := fun _ => window } =
      getCurrentEpoch merged := by
    simp only [getCurrentEpoch, slot]
  rw [same, epoch]
  rfl

/-- The upgrades due at a Heze state at the PQ fork epoch are its upgrade to PQ.

Their replay lists one crossing, from the Heze state to the PQ state. -/
theorem upgrades_crossing (checks : SignatureChecks) {u : ForkedBeaconState Preset.minimal}
    {pre : BeaconState Preset.minimal .hegota} {post : BeaconState Preset.minimal .pq}
    (state : u = ⟨.hegota, pre⟩) (due : upgradeDue config u = true)
    (ok : upgradeToPq config pre = .ok post) :
    processUpgrades config checks u = .ok ⟨.pq, post⟩ ∧
      upgradeBalanceReplay (config := config) (checks := checks) u =
        .ok [⟨.crossing, u, ⟨.pq, post⟩, mergeLimit u, mergeLimit u⟩] := by
  subst state
  -- From PQ no upgrade is due.
  have notDue : upgradeDue config (⟨.pq, post⟩ : ForkedBeaconState Preset.minimal) = false := by
    simp [upgradeDue, Config.nextFork]
  have next : upgradeNext config checks ⟨.hegota, pre⟩ =
      .ok ⟨⟨.pq, post⟩, (by decide : Fork.hegota < .pq)⟩ := by
    simp [upgradeNext, ok, bind, Except.bind, pure, Except.pure]
  constructor
  · rw [processUpgrades]
    simp only [due, ↓reduceIte, next, bind, Except.bind]
    rw [processUpgrades]
    simp [notDue, pure, Except.pure]
  · rw [upgradeBalanceReplay]
    simp only [due, ↓reduceIte, next, bind, Except.bind]
    rw [upgradeBalanceReplay]
    simp [notDue, pure, Except.pure]

/-! ## The premises of `reservedReplay_upgrades` hold at the Heze states -/

/-- The units that each key holds, 2,048 ETH in Gwei. -/
def units : Nat := 2048000000000

/-- The units of key `i`. -/
def tokensOf (i : Nat) : Finset TokenOrigin :=
  (Finset.range units).image (TokenOrigin.initial 0 i)

/-- The units of the first `n` keys. -/
def issuedOf (n : Nat) : Finset TokenOrigin :=
  (Finset.range n).biUnion tokensOf

/-- Each of the first `n` keys owns its 2,048 ETH of units, all at the endpoint.

No key is retired and no original is held. -/
def owned (n : Nat) : Ownership where
  issued := issuedOf n
  owner token := if token ∈ issuedOf n then
    match token with
    | .initial _ i _ => some i
    | _ => none
    else none
  endpoint := issuedOf n
  original _ := 0
  retired := ∅

theorem mem_issuedOf {n : Nat} {token : TokenOrigin} :
    token ∈ issuedOf n ↔ ∃ i < n, ∃ unit < units, token = .initial 0 i unit := by
  simp only [issuedOf, tokensOf, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨i, lt, unit, below, rfl⟩
    exact ⟨i, lt, unit, below, rfl⟩
  · rintro ⟨i, lt, unit, below, rfl⟩
    exact ⟨i, lt, unit, below, rfl⟩

theorem owned_valid (n : Nat) : OwnershipValid (owned n) := by
  refine ⟨fun token some => ?_, Finset.Subset.refl _, fun token member => ?_⟩
  · by_contra absent
    change token ∉ issuedOf n at absent
    simp [owned, absent] at some
  · change token ∈ issuedOf n at member
    obtain ⟨i, -, unit, -, rfl⟩ := mem_issuedOf.mp member
    simp [owned, member]

/-- Each of the first `n` keys holds exactly its 2,048 ETH of units, all at the endpoint. -/
theorem held_owned {n i : Nat} (lt : i < n) :
    (held (owned n) i).card = units ∧ (held (owned n) i ∩ (owned n).endpoint).card = units := by
  have same : held (owned n) i = tokensOf i := by
    ext token
    simp only [held, Finset.mem_filter]
    constructor
    · rintro ⟨member, owner⟩
      obtain ⟨j, -, unit, below, rfl⟩ := mem_issuedOf.mp member
      have member' : TokenOrigin.initial 0 j unit ∈ issuedOf n := member
      simp only [owned, member', ↓reduceIte, Option.some.injEq] at owner
      subst owner
      exact Finset.mem_image.mpr ⟨unit, Finset.mem_range.mpr below, rfl⟩
    · intro member
      obtain ⟨unit, below, rfl⟩ := Finset.mem_image.mp member
      have inside : TokenOrigin.initial 0 i unit ∈ issuedOf n :=
        mem_issuedOf.mpr ⟨i, lt, unit, Finset.mem_range.mp below, rfl⟩
      exact ⟨inside, by simp [owned, inside]⟩
  have card : (tokensOf i).card = units := by
    rw [tokensOf, Finset.card_image_of_injective _ (fun a b eq => by injection eq),
      Finset.card_range]
  have inter : held (owned n) i ∩ (owned n).endpoint = held (owned n) i :=
    Finset.inter_eq_left.mpr (Finset.filter_subset _ _)
  rw [inter, same]
  exact ⟨card, card⟩

/-- At a Heze state whose keys each have a potential of at most 2,048 ETH, `owned` meets them.

These are the premises of `reservedReplay_upgrades` that read the ownership.

The window starts at the state itself, with no pending consolidation and an empty queue. -/
theorem premises (checks : SignatureChecks) {pre : BeaconState Preset.minimal .hegota} {n : Nat}
    (size : pre.validators.data.size = n)
    (empty : pendingQueue (⟨.hegota, pre⟩ : ForkedBeaconState Preset.minimal) = [])
    (bounded : ∀ i < n, potential (⟨.hegota, pre⟩ : ForkedBeaconState Preset.minimal) i ≤ units) :
    ReservedFrame (config := config) (checks := checks) ⟨.hegota, pre⟩ 0 (fun _ => 0)
        ⟨.hegota, pre⟩ ⟨.hegota, pre⟩ (getCurrentEpoch pre) (getCurrentEpoch pre) [] (owned n)
        (owned n) ∧
      RetiredActivated pre (owned n).retired ∧
      EndpointCoverAll ⟨.hegota, pre⟩ ⟨.hegota, pre⟩ (owned n) ∧
      FutureEffectiveCover ⟨.hegota, pre⟩ ⟨.hegota, pre⟩ (owned n) := by
  -- Every bound of the cut, the endpoint cover and the future cover is at most the potential.
  have cover : ∀ i v, pre.validators.data[i]? = some v →
      max (effectiveAt (⟨.hegota, pre⟩ : ForkedBeaconState Preset.minimal) i)
          (min (actualBalanceAt (⟨.hegota, pre⟩ : ForkedBeaconState Preset.minimal) i)
            (withdrawalMaxEffectiveBalance Preset.minimal .hegota v).toNat) ≤ units ∧
        (held (owned n) i).card = units ∧
        (held (owned n) i ∩ (owned n).endpoint).card = units := by
    intro i v found
    have lt : i < n := size ▸ (Array.getElem?_eq_some_iff.mp found).1
    have bound := bounded i lt
    simp only [potential, found, Option.map_some, Option.getD_some] at bound
    have effective : effectiveAt (⟨.hegota, pre⟩ : ForkedBeaconState Preset.minimal) i =
        v.effectiveBalance.toNat := by
      simp [effectiveAt, found]
    rw [effective]
    exact ⟨bound, held_owned lt⟩
  have valid := owned_valid n
  have reserve : ReserveCut ⟨.hegota, pre⟩ 0 ⟨.hegota, pre⟩ (getCurrentEpoch pre)
      (([] : List TaggedEntry).map (·.entry)) (owned n) := by
    refine ⟨valid, fun i member => by simp [owned] at member, fun i => ⟨Nat.zero_le _,
      fun _ => rfl⟩, ?_, ?_, ?_, fun c member => by simp at member, ?_, ?_, ?_⟩
    · rintro i - - ⟨v, found, -⟩
      obtain ⟨bound, card, -⟩ := cover i v found
      simp only [potential, found, Option.map_some, Option.getD_some]
      have effective : effectiveAt (⟨.hegota, pre⟩ : ForkedBeaconState Preset.minimal) i =
          v.effectiveBalance.toNat := by
        simp [effectiveAt, found]
      have original : (owned n).original i = 0 := rfl
      rw [original]
      omega
    · intro i initial v _ _ _ _ found _
      obtain ⟨bound, -, card⟩ := cover i v found
      exact Nat.le_trans bound (card ▸ Nat.le_add_left _ _)
    · intro i _ _ _ v found
      obtain ⟨bound, card, -⟩ := cover i v found
      exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) bound) card.ge
    · intro i v found _ _ _ _
      obtain ⟨bound, card, -⟩ := cover i v found
      exact Nat.le_trans bound card.ge
    · intro i _ v initial found _ _ _ _
      obtain ⟨bound, -, card⟩ := cover i v found
      exact ⟨Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) bound)
          (card ▸ Nat.le_add_left _ _),
        Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) bound) (card ▸ Nat.le_add_left _ _)⟩
    · intro i v found _ _
      obtain ⟨bound, -, card⟩ := cover i v found
      exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) bound) (card ▸ Nat.le_add_left _ _)
  have erasure :
      QueueErasure [] (pendingQueue (⟨.hegota, pre⟩ : ForkedBeaconState Preset.minimal)) :=
    by rw [empty]; rfl
  have assignment : AssignmentCut (fun _ => 0) [] (owned n) := fun _ member => by cases member
  have identity : OwnedFrame (owned n) (owned n) :=
    ⟨valid, valid, rfl, fun _ => Or.inl rfl, Finset.Subset.refl _, rfl, fun _ => Nat.le_refl _⟩
  refine ⟨⟨.nil, UInt64.le_refl _, identity, assignment, assignment, erasure, erasure, reserve,
    reserve⟩, fun i member => by simp [owned] at member, ?_, ?_⟩
  · intro i v found _ _ _
    obtain ⟨bound, -, card⟩ := cover i v found
    exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) bound) (card ▸ Nat.le_add_left _ _)
  · intro i v found _ _ _ _
    obtain ⟨bound, -, card⟩ := cover i v found
    exact Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) bound) (card ▸ Nat.le_add_left _ _)

/-! ## What a replay of one crossing can hold -/

theorem OwnedFrame.held_subset {before after : Ownership} (frame : OwnedFrame before after)
    (i : Nat) : held after i ⊆ held before i := by
  obtain ⟨-, -, issued, owners, -⟩ := frame
  intro token member
  simp only [held, Finset.mem_filter] at member ⊢
  obtain ⟨inside, owner⟩ := member
  rcases owners token with same | erased
  · exact ⟨issued ▸ inside, same.symm.trans owner⟩
  · rw [erased] at owner
    cases owner

theorem OwnedCredit.held_subset {position : Nat} {e : BalanceEvent Preset.minimal}
    {before after : Ownership} (credit : OwnedCredit position e before after) (i : Nat) :
    held after i ⊆ held before i ∪ (Finset.range (actualBalanceAt e.after i -
      actualBalanceAt e.before i)).image (TokenOrigin.credit position i) := by
  obtain ⟨-, -, minted, -, issued, fresh, -, kept, -⟩ := credit
  intro token member
  simp only [held, Finset.mem_filter] at member
  obtain ⟨inside, owner⟩ := member
  rw [issued] at inside
  rcases Finset.mem_union.mp inside with old | new
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨old, (kept token old).symm.trans owner⟩)
  · obtain ⟨j, unit, rfl, below, -, ownerJ⟩ := fresh _ new
    obtain rfl : j = i := Option.some.inj (ownerJ.symm.trans owner)
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨unit, Finset.mem_range.mpr below, rfl⟩)

theorem OwnedCredit.held_card {position : Nat} {e : BalanceEvent Preset.minimal}
    {before after : Ownership} (credit : OwnedCredit position e before after) (i : Nat) :
    (held after i).card ≤
      (held before i).card + (actualBalanceAt e.after i - actualBalanceAt e.before i) := by
  calc (held after i).card
      ≤ (held before i ∪ (Finset.range (actualBalanceAt e.after i -
          actualBalanceAt e.before i)).image (TokenOrigin.credit position i)).card :=
        Finset.card_le_card (OwnedCredit.held_subset credit i)
    _ ≤ (held before i).card + ((Finset.range (actualBalanceAt e.after i -
          actualBalanceAt e.before i)).image (TokenOrigin.credit position i)).card :=
        Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (Finset.card_image_le.trans (Finset.card_range _).le) _

/-- Along a replay of one crossing, a key gains at most its balance rise at the crossing.

The originals do not rise and the retired keys stay. -/
theorem held_le_of_replay {x u v : ForkedBeaconState Preset.minimal} {high : Nat}
    {rounding : Nat → Nat} {startEpoch finishEpoch : Epoch}
    {eventPosition paymentPosition callPosition : Nat} {e : BalanceEvent Preset.minimal}
    {queue final : List TaggedEntry} {tagged : List (TaggedEntry × Payment Preset.minimal)}
    {allocations : List OwnedRelease} {calls : List (IndexedDepartureCall Preset.minimal config)}
    {checks : SignatureChecks} {before after : Ownership}
    (replay : ReservedReplay (config := config) (checks := checks) x high rounding u startEpoch
      v finishEpoch eventPosition paymentPosition callPosition [e] queue final tagged allocations
      calls before after)
    (crossing : e.source = .crossing) (i : Nat) :
    (held after i).card ≤
        (held before i).card + (actualBalanceAt e.after i - actualBalanceAt e.before i) ∧
      after.original i ≤ before.original i ∧ after.retired = before.retired := by
  cases replay with
  | cons frame _ event rest =>
    cases rest with
    | nil last =>
      obtain ⟨-, -, first, -⟩ := frame
      obtain ⟨-, -, second, -⟩ := last
      have owned := event.1
      unfold OwnedEvent at owned
      simp only [crossing, reduceCtorEq, ↓reduceIte] at owned
      obtain ⟨-, -, middle⟩ := owned
      have firstHeld := Finset.card_le_card (OwnedFrame.held_subset first i)
      have secondHeld := Finset.card_le_card (OwnedFrame.held_subset second i)
      obtain ⟨-, -, -, -, -, firstRetired, firstOriginal⟩ := first
      obtain ⟨-, -, -, -, -, secondRetired, secondOriginal⟩ := second
      rcases middle with credit | frame
      · have middleHeld := OwnedCredit.held_card credit i
        obtain ⟨-, -, -, -, -, -, -, -, -, middleRetired, middleOriginal⟩ := credit
        refine ⟨by omega, Nat.le_trans (secondOriginal i)
          (Nat.le_trans (middleOriginal i) (firstOriginal i)), ?_⟩
        rw [secondRetired, middleRetired, firstRetired]
      · have middleHeld := Finset.card_le_card (OwnedFrame.held_subset frame i)
        obtain ⟨-, -, -, -, -, middleRetired, middleOriginal⟩ := frame
        refine ⟨by omega, Nat.le_trans (secondOriginal i)
          (Nat.le_trans (middleOriginal i) (firstOriginal i)), ?_⟩
        rw [secondRetired, middleRetired, firstRetired]

/-! ## The merge-target control -/

/-- The Heze state of the merge-target control, with its fork. -/
def hezeF : ForkedBeaconState Preset.minimal := ⟨.hegota, heze⟩

/-- What the control reads of the state after the merge.

Target 0 is unslashed and active at epoch 10.

Its effective balance and its balance are 8,192 ETH. -/
def TargetFacts (m : BeaconState Preset.minimal .hegota) : Prop :=
  0 < m.validators.data.size ∧
    (m.validators.data[0]?.all fun v => !v.slashed && isActiveValidator v 10 &&
      v.effectiveBalance == 8192000000000) = true ∧
    m.balances.data[0]? = some 8192000000000

instance (m : BeaconState Preset.minimal .hegota) : Decidable (TargetFacts m) := by
  unfold TargetFacts
  infer_instance

/-- The upgrade reads the key registrations of the targets at `heze`, and no other.

No derived key of a validator equals the key of a registration (`kept_of_bytes`). -/
theorem kept_heze :
    upgradeValidatorRegistrations (removeUnfinalizedPqRegistrations heze) = selves :=
  kept_of_bytes (derived_of_keys (by decide +kernel)) (by decide +kernel) (by decide +kernel)

/-- The getter reads every registration of `heze`: no derived key equals one. -/
theorem got_heze : getValidatorPqRegistrations (removeUnfinalizedPqRegistrations heze) =
    ((removeUnfinalizedPqRegistrations heze).validatorPqRegistrations (by decide)).data :=
  got_of_bytes (derived_of_keys (by decide +kernel)) (by decide +kernel)

/-- The upgrade reads a registration of each target of `heze`. -/
theorem registered_heze : ∀ i < 8, ∃ r ∈ upgradeValidatorRegistrations
    (removeUnfinalizedPqRegistrations heze), r.validatorIndex.toNat = i := by
  rw [kept_heze]
  decide +kernel

/-- The merge succeeds on `heze`, and its state has `MergedFacts` and `TargetFacts`.

Each consolidation entry matches its target's registration, so all eight apply. -/
theorem mergedFacts_heze :
    (match mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations heze) with
      | .ok m => decide (MergedFacts m) && decide (TargetFacts m) | .error _ => false) = true := by
  rw [merge_eq kept_heze got_heze]
  decide +kernel

theorem upgradeDue_heze : upgradeDue config hezeF = true := by decide +kernel

theorem epoch_heze : getCurrentEpoch heze = 10 := by decide +kernel

theorem upgradeToPq_heze_ok : ∃ post, upgradeToPq config heze = .ok post := by
  refine upgrade_ok epoch_heze (by decide +kernel) (by unfold BalancesMatch; decide +kernel)
    registered_heze (by decide +kernel) (by decide +kernel)
    (by unfold PqFinalizedNotAhead; decide +kernel) ?_
  have facts := mergedFacts_heze
  revert facts
  cases mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations heze) with
  | ok m => simp only [Bool.and_eq_true]; exact fun facts => facts.1
  | error => simp

#print axioms upgradeToPq_heze_ok

/-- The keys of `heze` each have a potential of at most 2,048 ETH. -/
theorem potential_heze : ∀ i < 16, potential hezeF i ≤ units := by decide +kernel

/-- After the upgrade, target 0 is active at an effective balance and balance of 8,192 ETH.

Before it the balance was 2,100 ETH. -/
theorem target_upgraded {post : BeaconState Preset.minimal .pq}
    (ok : upgradeToPq config heze = .ok post) :
    ∃ w, post.validators.data[0]? = some w ∧ w.slashed = false ∧ isActiveValidator w 10 = true ∧
      w.effectiveBalance.toNat = 8192000000000 ∧
      actualBalanceAt (⟨.pq, post⟩ : ForkedBeaconState Preset.minimal) 0 = 8192000000000 ∧
      actualBalanceAt hezeF 0 = 2100000000000 := by
  obtain ⟨m, -, mergeOk, -, -⟩ := upgradeToPq_merged ok
  have facts := mergedFacts_heze
  rw [mergeOk] at facts
  simp only [Bool.and_eq_true, decide_eq_true_eq] at facts
  obtain ⟨inside, target, balance⟩ := facts.2
  have registered := registered_of_merge mergeOk (registered_heze 0 (by decide))
  rw [Array.getElem?_eq_getElem inside] at target
  simp only [Option.all_some, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
    beq_iff_eq] at target
  obtain ⟨⟨clean, active⟩, effective⟩ := target
  -- The upgrade keeps the effective balance that the merge set for target 0.
  have computed := upgradeToPq_validators ok mergeOk
  have inPost : 0 < post.validators.data.size := (computeValidators_spec computed).1 ▸ inside
  have kept := (computeValidators_kept computed 0 inside inPost).2.1
  have upgraded := computeValidators_registered computed (Array.getElem?_eq_getElem inside)
    registered
  rw [Option.some.inj ((Array.getElem?_eq_getElem inPost).symm.trans upgraded)] at kept
  have balances := upgradeToPq_balances ok mergeOk
  refine ⟨_, upgraded, clean, active, by rw [kept, effective]; decide, ?_, by decide +kernel⟩
  simp only [actualBalanceAt, balances, balance, Option.map_some, Option.getD_some]
  rfl

/-- On `heze` every premise of `reservedReplay_upgrades` but `within` holds, and it fails.

The window starts at `heze` itself, with `owned 16` and an empty queue.

The upgrades cross into PQ, so `within` fails.

After them target 0 needs a cut of 8,192 ETH, and it can hold at most 2,048 + 6,092 = 8,140 ETH. -/
theorem reservedReplay_upgrades_merge_fails (checks : SignatureChecks) :
    ∃ (v : ForkedBeaconState Preset.minimal) (crossings : List (BalanceEvent Preset.minimal)),
      processUpgrades config checks hezeF = .ok v ∧ .pectra ≤ hezeF.fork ∧
      ¬ PqUncrossed hezeF.fork v.fork ∧
      upgradeBalanceReplay (config := config) (checks := checks) hezeF = .ok crossings ∧
      ReservedFrame (config := config) (checks := checks) hezeF 0 (fun _ => 0) hezeF hezeF
        (getCurrentEpoch hezeF.state) (getCurrentEpoch hezeF.state) [] (owned 16) (owned 16) ∧
      RetiredActivated hezeF.state (owned 16).retired ∧
      EndpointCoverAll hezeF hezeF (owned 16) ∧ FutureEffectiveCover hezeF hezeF (owned 16) ∧
      ¬ ∃ (queue' : List TaggedEntry) (calls' : List (IndexedDepartureCall Preset.minimal config))
        (owned' : Ownership),
        ReservedReplay (config := config) (checks := checks) hezeF 0 (fun _ => 0)
          hezeF (getCurrentEpoch hezeF.state) v (getCurrentEpoch v.state)
          0 0 0 crossings [] queue' [] [] calls' (owned 16) owned' ∧
        ReservedFrame (config := config) (checks := checks) hezeF 0 (fun _ => 0)
          v v (getCurrentEpoch v.state) (getCurrentEpoch v.state) queue' owned' owned' ∧
        RetiredActivated v.state owned'.retired ∧
        EndpointCoverAll hezeF v owned' ∧ FutureEffectiveCover hezeF v owned' := by
  obtain ⟨post, ok⟩ := upgradeToPq_heze_ok
  obtain ⟨upgrades, replayed⟩ := upgrades_crossing checks (u := hezeF) rfl upgradeDue_heze ok
  obtain ⟨frame, retired, cover, future⟩ := premises (n := 16) checks (pre := heze)
    (by decide +kernel) (by decide +kernel) potential_heze
  refine ⟨_, _, upgrades, by decide, (by decide : ¬ PqUncrossed Fork.hegota Fork.pq), replayed,
    frame, retired, cover, future, ?_⟩
  rintro ⟨queue', calls', owned', replay, frameV, -⟩
  obtain ⟨w, found, clean, active, effective, after, before⟩ := target_upgraded ok
  obtain ⟨heldLe, originalLe, retiredEq⟩ := held_le_of_replay replay rfl 0
  obtain ⟨-, -, -, -, -, -, -, -, reserveV⟩ := frameV
  obtain ⟨-, -, -, potentialCut, -⟩ := reserveV
  have epoch : getCurrentEpoch post = 10 := (epoch_upgraded ok).trans epoch_heze
  have cut := potentialCut 0 (by unfold NewReference; decide +kernel)
    (by rw [retiredEq]; simp [owned])
    ⟨w, found, .inl ⟨clean, .inl (by rw [epoch]; exact active)⟩⟩
  have potentialAt :
      8192000000000 ≤ potential (⟨.pq, post⟩ : ForkedBeaconState Preset.minimal) 0 := by
    simp only [potential, found, Option.map_some, Option.getD_some]
    omega
  have held := (held_owned (n := 16) (i := 0) (by decide)).1
  dsimp only at heldLe
  rw [after, before, held] at heldLe
  have original : owned'.original 0 = 0 := Nat.le_zero.mp originalLe
  rw [original] at cut
  unfold units at heldLe
  omega

#print axioms reservedReplay_upgrades_merge_fails

/-- On `heze` the replay of the upgrades lists the merge crossing, so it is not empty.

`upgradeBalanceReplay_electra_crossing` gives the list.

The upgrades cross into PQ, so `within` fails, and `upgradeBalanceReplay_electra_nil` needs it. -/
theorem upgradeBalanceReplay_crossing_nonempty (checks : SignatureChecks) :
    ∃ (v : ForkedBeaconState Preset.minimal) (crossings : List (BalanceEvent Preset.minimal)),
      processUpgrades config checks hezeF = .ok v ∧ .pectra ≤ hezeF.fork ∧
      ¬ PqUncrossed hezeF.fork v.fork ∧
      upgradeBalanceReplay (config := config) (checks := checks) hezeF = .ok crossings ∧
      crossings ≠ [] := by
  obtain ⟨post, ok⟩ := upgradeToPq_heze_ok
  obtain ⟨upgrades, -⟩ := upgrades_crossing checks (u := hezeF) rfl upgradeDue_heze ok
  obtain ⟨crossings, replayed, -⟩ := upgradeBalanceReplay_bounded upgrades
  -- The library states the replay of a crossing exactly: one merge crossing.
  obtain ⟨heze', upgraded, -, -, -, list⟩ := upgradeBalanceReplay_electra_crossing (by decide)
    upgrades (by decide : ¬ PqUncrossed Fork.hegota Fork.pq) replayed
  refine ⟨_, crossings, upgrades, by decide, (by decide : ¬ PqUncrossed Fork.hegota Fork.pq),
    replayed, ?_⟩
  rw [list]
  exact List.cons_ne_nil _ _

#print axioms upgradeBalanceReplay_crossing_nonempty

#print axioms upgradeBalanceReplay_electra_crossing

/-! ## The stored-cap control -/

/-- The Heze state of the stored-cap control, with its fork. -/
def hezePendingF : ForkedBeaconState Preset.minimal := ⟨.hegota, hezePending⟩

/-- What the control reads of the registration pass on `hezePending`.

Validator 16 stays `pending` and keeps its balance of 2,100 ETH.

Its sweep threshold is 8,192 ETH, the larger of its registered 8,192 ETH and its effective balance.
-/
def PendingFacts (m : BeaconState Preset.minimal .hegota) (sweepThresholds : Std.TreeMap Nat Gwei) :
    Prop :=
  m.validators.data[16]? = some pending ∧ m.balances.data[16]? = some 2100000000000 ∧
    sweepThresholds.getD 16 Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA = 8192000000000

instance (m : BeaconState Preset.minimal .hegota) (sweepThresholds : Std.TreeMap Nat Gwei) :
    Decidable (PendingFacts m sweepThresholds) := by
  unfold PendingFacts
  infer_instance

/-- The upgrade reads the key registrations of the targets and of validator 16. -/
theorem kept_hezePending : upgradeValidatorRegistrations
    (removeUnfinalizedPqRegistrations hezePending) = selves.push pendingRegistration :=
  kept_of_bytes (derived_of_keys (by decide +kernel)) (by decide +kernel) (by decide +kernel)

/-- The getter reads every registration of `hezePending`. -/
theorem got_hezePending :
    getValidatorPqRegistrations (removeUnfinalizedPqRegistrations hezePending) =
    ((removeUnfinalizedPqRegistrations hezePending).validatorPqRegistrations (by decide)).data :=
  got_of_bytes (derived_of_keys (by decide +kernel)) (by decide +kernel)

/-- The upgrade reads a registration of each target of `hezePending`, and of validator 16. -/
theorem registered_hezePending : ∀ i < 17, i < 8 ∨ i = 16 → ∃ r ∈ upgradeValidatorRegistrations
    (removeUnfinalizedPqRegistrations hezePending), r.validatorIndex.toNat = i := by
  rw [kept_hezePending]
  decide +kernel

/-- The merge succeeds on `hezePending`, and its state has `MergedFacts`. -/
theorem mergedFacts_hezePending :
    (match mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations hezePending) with
      | .ok m => decide (MergedFacts m) | .error _ => false) = true := by
  rw [merge_eq kept_hezePending got_hezePending]
  decide +kernel

/-- The registration pass on `hezePending` succeeds, and its result has `PendingFacts`. -/
theorem pendingFacts_hezePending :
    (match processValidatorPqRegistrations (removeUnfinalizedPqRegistrations hezePending) with
      | .ok (m, sweepThresholds) => decide (PendingFacts m sweepThresholds)
      | .error _ => false) = true := by
  rw [pass_eq kept_hezePending got_hezePending]
  decide +kernel

theorem upgradeDue_hezePending : upgradeDue config hezePendingF = true := by decide +kernel

theorem epoch_hezePending : getCurrentEpoch hezePending = 10 := by decide +kernel

theorem upgradeToPq_hezePending_ok : ∃ post, upgradeToPq config hezePending = .ok post := by
  exact upgrade_ok epoch_hezePending (by decide +kernel)
    (by unfold BalancesMatch; decide +kernel)
    (fun i lt => registered_hezePending i (by omega) (.inl lt)) (by decide +kernel)
    (by decide +kernel) (by unfold PqFinalizedNotAhead; decide +kernel) mergedFacts_hezePending

#print axioms upgradeToPq_hezePending_ok

/-- The keys of `hezePending` each have a potential of at most 2,048 ETH. -/
theorem potential_hezePending : ∀ i < 17, potential hezePendingF i ≤ units := by decide +kernel

/-- At Heze the cap of `pending` is 2,048 ETH, whatever its threshold field holds.

From PQ the cap of a compounding validator is its threshold field. -/
theorem pending_caps :
    withdrawalMaxEffectiveBalance Preset.minimal .hegota pending = 2048000000000 ∧
      withdrawalMaxEffectiveBalance Preset.minimal .hegota
        { pending with sweepThreshold := 8192000000000 } = 2048000000000 ∧
      ∀ v : Validator, hasCompoundingWithdrawalCredential v = true →
        withdrawalMaxEffectiveBalance Preset.minimal .pq v = v.sweepThreshold := by
  refine ⟨by decide +kernel, by decide +kernel, fun v compounding => ?_⟩
  simp only [withdrawalMaxEffectiveBalance, compounding, Bool.and_true]
  rfl

/-- After the upgrade validator 16 holds its threshold of 8,192 ETH, and keeps its balance.

So its PQ cap is 8,192 ETH. -/
theorem pending_upgraded {post : BeaconState Preset.minimal .pq}
    (ok : upgradeToPq config hezePending = .ok post) :
    ∃ w, post.validators.data[16]? = some w ∧ w.activationEpoch = 20 ∧
      w.exitEpoch = FAR_FUTURE_EPOCH ∧
      withdrawalMaxEffectiveBalance Preset.minimal .pq w = 8192000000000 ∧
      actualBalanceAt (⟨.pq, post⟩ : ForkedBeaconState Preset.minimal) 16 = 2100000000000 ∧
      actualBalanceAt hezePendingF 16 = 2100000000000 := by
  obtain ⟨m, -, mergeOk, -, -⟩ := upgradeToPq_merged ok
  -- The merged state and the thresholds come from one registration pass.
  obtain ⟨sweepThresholds, pass⟩ := mergeConsolidationRegistrations_eq_ok.mp mergeOk
  have facts := pendingFacts_hezePending
  rw [pass] at facts
  obtain ⟨found, balance, threshold⟩ := of_decide_eq_true facts
  have named : registrationThresholds (removeUnfinalizedPqRegistrations hezePending) =
      sweepThresholds := by
    unfold registrationThresholds
    rw [pass]
  have registered := registered_of_merge mergeOk (registered_hezePending 16 (by decide) (.inr rfl))
  have upgraded := computeValidators_registered (upgradeToPq_validators ok mergeOk) found
    registered
  rw [named] at upgraded
  refine ⟨_, upgraded, rfl, rfl, ?_, ?_, by decide +kernel⟩
  · -- The upgrade keeps the compounding credentials and writes the threshold of the pass.
    have compounding : hasCompoundingWithdrawalCredential (upgradeSweepThreshold Preset.minimal
        sweepThresholds 16 (upgradePqKeys (upgradePqData m 16)
          (computeRegisteredValidator m pending))) = true :=
      (by decide +kernel : hasCompoundingWithdrawalCredential pending = true)
    rw [pending_caps.2.2 _ compounding]
    exact threshold
  · simp only [actualBalanceAt, upgradeToPq_balances ok mergeOk, balance, Option.map_some,
      Option.getD_some]
    rfl

/-- On `hezePending` every premise of `reservedReplay_upgrades` but `within` holds, and it fails.

The premise that fails is `within : PqUncrossed u.fork v.fork`: the upgrades cross into PQ.

After the upgrade the capped balance of validator 16 is 2,100 ETH, and it holds 2,048 ETH.

Its cap is its threshold of 8,192 ETH, where at Heze it was 2,048 ETH. -/
theorem reservedReplay_upgrades_threshold_fails (checks : SignatureChecks) :
    ∃ (v : ForkedBeaconState Preset.minimal) (crossings : List (BalanceEvent Preset.minimal)),
      processUpgrades config checks hezePendingF = .ok v ∧ .pectra ≤ hezePendingF.fork ∧
      ¬ PqUncrossed hezePendingF.fork v.fork ∧
      upgradeBalanceReplay (config := config) (checks := checks) hezePendingF = .ok crossings ∧
      ReservedFrame (config := config) (checks := checks) hezePendingF 0 (fun _ => 0)
        hezePendingF hezePendingF (getCurrentEpoch hezePendingF.state)
        (getCurrentEpoch hezePendingF.state) [] (owned 17) (owned 17) ∧
      RetiredActivated hezePendingF.state (owned 17).retired ∧
      EndpointCoverAll hezePendingF hezePendingF (owned 17) ∧
      FutureEffectiveCover hezePendingF hezePendingF (owned 17) ∧
      ¬ ∃ (queue' : List TaggedEntry) (calls' : List (IndexedDepartureCall Preset.minimal config))
        (owned' : Ownership),
        ReservedReplay (config := config) (checks := checks) hezePendingF 0 (fun _ => 0)
          hezePendingF (getCurrentEpoch hezePendingF.state) v (getCurrentEpoch v.state)
          0 0 0 crossings [] queue' [] [] calls' (owned 17) owned' ∧
        ReservedFrame (config := config) (checks := checks) hezePendingF 0 (fun _ => 0)
          v v (getCurrentEpoch v.state) (getCurrentEpoch v.state) queue' owned' owned' ∧
        RetiredActivated v.state owned'.retired ∧
        EndpointCoverAll hezePendingF v owned' ∧ FutureEffectiveCover hezePendingF v owned' := by
  obtain ⟨post, ok⟩ := upgradeToPq_hezePending_ok
  obtain ⟨upgrades, replayed⟩ :=
    upgrades_crossing checks (u := hezePendingF) rfl upgradeDue_hezePending ok
  obtain ⟨frame, retired, cover, future⟩ := premises (n := 17) checks (pre := hezePending)
    (by decide +kernel) (by decide +kernel) potential_hezePending
  refine ⟨_, _, upgrades, by decide, (by decide : ¬ PqUncrossed Fork.hegota Fork.pq), replayed,
    frame, retired, cover, future, ?_⟩
  rintro ⟨queue', calls', owned', replay, frameV, -⟩
  -- The registered threshold of 8,192 ETH is in range, and the upgrade stores it in the field.
  --
  -- So the PQ cap of validator 16 is 8,192 ETH (`pending_upgraded`), above its balance.
  obtain ⟨w, found, activation, exit, cap, after, before⟩ := pending_upgraded ok
  -- The crossing gives validator 16 no token, since its balance does not rise.
  obtain ⟨heldLe, -, -⟩ := held_le_of_replay replay rfl 16
  obtain ⟨-, -, -, -, -, -, -, -, reserveV⟩ := frameV
  obtain ⟨-, -, -, -, -, -, -, inactiveCut, -⟩ := reserveV
  have epoch : getCurrentEpoch post = 10 := (epoch_upgraded ok).trans epoch_hezePending
  have cut := inactiveCut 16 w found (by unfold NewReference; decide +kernel) (by decide +kernel)
    (by decide +kernel)
    (.inr (.inl ⟨by rw [epoch, activation]; decide, by rw [epoch, exit]; decide⟩))
  have capped : 2100000000000 ≤
      max (effectiveAt (⟨.pq, post⟩ : ForkedBeaconState Preset.minimal) 16)
        (min (actualBalanceAt (⟨.pq, post⟩ : ForkedBeaconState Preset.minimal) 16)
          (withdrawalMaxEffectiveBalance Preset.minimal .pq w).toNat) := by
    rw [after, cap]
    exact Nat.le_trans (by decide) (Nat.le_max_right _ _)
  have held := (held_owned (n := 17) (i := 16) (by decide)).1
  dsimp only at heldLe
  rw [after, before, held] at heldLe
  dsimp only at cut
  unfold units at heldLe
  omega

#print axioms reservedReplay_upgrades_threshold_fails

end EthLib.Consensus.ReservedCrossingControl
