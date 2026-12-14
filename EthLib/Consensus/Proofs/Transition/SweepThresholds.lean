module

public import EthLib.Consensus.Proofs.Transition.EligibilityAppended
public import EthLib.Consensus.Proofs.Transition.UpgradePq
public import EthLib.Consensus.Proofs.Transition.ValidatorKeys
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.BuilderDebtSlots
import EthLib.Consensus.Proofs.Transition.BuilderDebtBid
import EthLib.Consensus.Proofs.Transition.BuilderRequests
import EthLib.Consensus.Proofs.Transition.EpochDecomposition
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.ParentPayload
import EthLib.Consensus.Proofs.Transition.StateTransition
import EthLib.Consensus.Proofs.Transition.Withdrawals
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: from PQ, every sweep threshold is a whole number of increments in range

From PQ every validator's threshold is in range, as pq/beacon-chain.md:1256–1262 says.

The upgrade writes those of its map, and a new validator takes `MAX_EFFECTIVE_BALANCE_ELECTRA`.

Every other write keeps the key fields, the threshold among them.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The invariant -/

/-- A sweep threshold is a whole number of increments.

It is from `MIN_ACTIVATION_BALANCE` to `MAX_EFFECTIVE_BALANCE_PQ`. -/
def SweepThresholdWithin (preset : Preset) (threshold : Gwei) : Prop :=
  threshold % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
    preset.MIN_ACTIVATION_BALANCE ≤ threshold ∧ threshold ≤ preset.MAX_EFFECTIVE_BALANCE_PQ

/-- Each validator of the registry holds a sweep threshold within range. -/
def SweepThresholdsWithin (state : BeaconState preset fork) : Prop :=
  ∀ validator ∈ state.validators.data, SweepThresholdWithin preset validator.sweepThreshold

/-- A state at PQ or later holds sweep thresholds within range. -/
def ForkedSweepThresholdsWithin (forked : ForkedBeaconState preset) : Prop :=
  .pq ≤ forked.fork → SweepThresholdsWithin forked.state

/-- The default sweep threshold, `MAX_EFFECTIVE_BALANCE_ELECTRA`, is within range.

The preset orders its caps and aligns them. -/
theorem sweepThresholdWithin_electra (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) :
    SweepThresholdWithin preset preset.MAX_EFFECTIVE_BALANCE_ELECTRA :=
  ⟨aligned.2.2.1, caps.compounding, caps.pq⟩

/-- From PQ a new validator takes the sweep threshold `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
theorem getValidatorFromDeposit_sweepThreshold (pq : .pq ≤ fork) (pubkey : BLSPubkey)
    (credentials : Bytes32) (amount : Gwei) (xmssPubkey vrfRoot : Vector UInt8 36) :
    (getValidatorFromDeposit preset fork pubkey credentials amount xmssPubkey
      vrfRoot).sweepThreshold = preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
  simp only [getValidatorFromDeposit, pq, ↓reduceIte]

/-! ## The steps from PQ -/

namespace SweepThresholdsWithin

variable {state after : BeaconState preset fork}

/-- A state with the same validators holds their thresholds. -/
private theorem of_validators (held : SweepThresholdsWithin state)
    (same : after.validators = state.validators) : SweepThresholdsWithin after := by
  intro validator member
  rw [same] at member
  exact held validator member

/-- A registry that keeps the key fields of its validators and adds none keeps their thresholds.
-/
private theorem of_keyFields_prefix (held : SweepThresholdsWithin state)
    (kept : validatorKeyFields state <+: validatorKeyFields after)
    (size : after.validators.data.size ≤ state.validators.data.size) :
    SweepThresholdsWithin after := by
  intro validator member
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  have before : i < state.validators.data.size := Nat.lt_of_lt_of_le inside size
  obtain ⟨current, found, same⟩ := validators_getElem?_of_validatorKeyFields_prefix kept
    (Array.getElem?_eq_getElem before)
  rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found
  subst found
  simp only [Validator.keyFields, Prod.mk.injEq] at same
  rw [same.2.2.2]
  exact held _ (Array.getElem_mem before)

/-- Replacing a validator by one with a threshold in range keeps the thresholds in range. -/
private theorem putValidator {index : Nat} {inside : index < state.validators.data.size}
    {validator : Validator} (held : SweepThresholdsWithin state)
    (new : SweepThresholdWithin preset validator.sweepThreshold) :
    SweepThresholdsWithin (state.putValidator index inside validator) := by
  intro other member
  have member : other ∈ state.validators.data.set index validator inside := member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact held other old
  · exact new

/-- Appending a validator with a threshold in range keeps the thresholds in range. -/
private theorem push {validator : Validator} (held : SweepThresholdsWithin state)
    (added : after.validators.data = state.validators.data.push validator)
    (new : SweepThresholdWithin preset validator.sweepThreshold) : SweepThresholdsWithin after := by
  intro other member
  rw [added, Array.mem_push] at member
  rcases member with old | rfl
  · exact held other old
  · exact new

end SweepThresholdsWithin

/-- A step that keeps the sweep thresholds in range. -/
private def SweepThresholdsKept (state after : BeaconState preset fork) : Prop :=
  SweepThresholdsWithin state → SweepThresholdsWithin after

namespace SweepThresholdsKept

variable {state after : BeaconState preset fork}

private theorem refl (state : BeaconState preset fork) : SweepThresholdsKept state state :=
  fun held => held

private theorem trans {middle : BeaconState preset fork} (one : SweepThresholdsKept state middle)
    (two : SweepThresholdsKept middle after) : SweepThresholdsKept state after :=
  fun held => two (one held)

/-- A write of other fields keeps the thresholds. -/
private theorem of_validators (same : after.validators = state.validators) :
    SweepThresholdsKept state after :=
  fun held => held.of_validators same

end SweepThresholdsKept

/-- From PQ, a pending deposit keeps the sweep thresholds in range.

A new validator takes `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
private theorem sweepThresholdsKept_applyPendingDeposit (pq : .pq ≤ fork) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {state after : BeaconState preset fork}
    {deposit : PendingDeposit} (run : applyPendingDeposit config checks state deposit = .ok after) :
    SweepThresholdsKept state after := by
  have new := getValidatorFromDeposit_sweepThreshold (preset := preset) pq
    (validatorDepositRecordPubkey fork deposit.pubkey deposit.withdrawalCredentials)
    deposit.withdrawalCredentials deposit.amount (depositRecordKeys fork deposit).1
    (depositRecordKeys fork deposit).2
  have within := sweepThresholdWithin_electra caps aligned
  rcases applyPendingDeposit_cases run with rfl | ⟨_, raised⟩ |
    ⟨-, added, add, same | ⟨index, validator, withdrawable, -, position, read, -, written⟩⟩
  · exact .refl _
  · exact .of_validators (increaseBalance_validators raised)
  · subst same
    exact fun held => held.push (addValidatorToRegistry_validators_eq_push add) (new ▸ within)
  · -- A legacy deposit also exits its validator at once, which keeps the threshold.
    exact fun held => held.push (exitAtOnce_spec add position read written).1 (new ▸ within)

/-- The epoch steps other than a new validator keep the sweep thresholds in range. -/
private theorem thresholdsKeptLaws :
    EpochStepLaws (preset := preset) (fork := fork) SweepThresholdsKept where
  refl := .refl
  trans one two := one.trans two
  setValidatorAt set found key _ _ _ := by
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    simp only [Validator.keyFields, Prod.mk.injEq] at key
    exact fun held => held.putValidator
      (key.2.2.2 ▸ held _ (mem_of_getValidatorAt found))
  increaseBalance ok := .of_validators (increaseBalance_validators ok)
  decreaseBalance ok := .of_validators (decreaseBalance_validators ok)
  initiateValidatorExit ok := fun held => held.of_keyFields_prefix
    (frame_initiateValidatorExit ok).keyFieldsPrefix
    (Nat.le_of_eq (sameSizes_initiateValidatorExit ok).1)
  bookConsolidation _ _ _ _ _ _ _ _ _ := .of_validators rfl
  coreEntryBalance _ _ := .of_validators rfl
  attestingSets _ _ := .of_validators rfl
  eth1DataVotes _ _ := .of_validators rfl
  inactivityScores _ _ := .of_validators rfl
  slashings _ _ := .of_validators rfl
  historicalRoots _ _ := .of_validators rfl
  historicalSummaries _ _ := .of_validators rfl
  participationRecords _ := .of_validators rfl
  pendingConsolidations _ _ := .of_validators rfl
  syncCommittees _ _ _ := .of_validators rfl
  ptcWindow _ _ := .of_validators rfl
  randaoMixes _ _ := .of_validators rfl
  proposerLookahead _ _ := .of_validators rfl
  preregistrationExpiry _ _ := .of_validators rfl

/-- From PQ, each stage of an epoch keeps the sweep thresholds in range. -/
private theorem sweepThresholdsKept_stage (pq : .pq ≤ fork) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {k : EpochStage}
    {state after : BeaconState preset fork}
    (action : EpochStage.action config checks k state = .ok after) :
    SweepThresholdsKept state after := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have edge := EpochStage.action_cases.mp action
  by_cases deposits : k = .pendingDeposits
  · subst deposits
    simp only [EpochStage.Edge, electra, ↓reduceDIte, processPendingDepositsAtFork] at edge
    exact processPendingDeposits_of SweepThresholdsKept .refl (fun one two => one.trans two)
      (fun ok => sweepThresholdsKept_applyPendingDeposit pq caps aligned ok)
      (fun _ _ _ => .of_validators rfl) edge
  by_cases ordinary : k ≠ .justification ∧ k ≠ .payments ∧ k ≠ .participation
  · exact thresholdsKeptLaws.epochEdge ⟨ordinary.1, ordinary.2.1, ordinary.2.2, deposits⟩ action
  cases k <;> simp only [EpochStage.Edge, gloas, altair, ↓reduceDIte] at edge
  case justification =>
    exact .of_validators (processJustificationAndFinalization_keeps edge).2.2.2.2.2.1
  case payments =>
    rw [processBuilderPendingPayments_eq edge]
    exact .of_validators rfl
  case participation =>
    subst edge
    exact .of_validators rfl
  all_goals exact absurd ⟨nofun, nofun, nofun⟩ ordinary

/-- From PQ, a slot, with its epoch transition when it ends an epoch, keeps the thresholds. -/
theorem advanceSlot_sweepThresholdsWithin (pq : .pq ≤ fork) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {state after : BeaconState preset fork}
    (computed : advanceSlot config checks state = .ok after) (held : SweepThresholdsWithin state) :
    SweepThresholdsWithin after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cached⟩ := processSlot_ok run.cachedOk
  have first : SweepThresholdsKept state run.cached := .of_validators (by rw [cached])
  refine (first.trans ?_) held
  change SweepThresholdsKept run.cached run.epoched
  rcases epochIfLast_cases run.epochedOk with ⟨_, crossed⟩ | ⟨_, same⟩
  · exact (processEpoch_trace crossed).transport SweepThresholdsKept .refl
      (fun one two => one.trans two) fun _ _ _ _ action =>
        sweepThresholdsKept_stage pq caps aligned action
  · rw [same]
    exact .refl _

/-- From PQ, a block keeps the sweep thresholds.

It keeps the key fields of the validators it has, and appends none. -/
theorem processBlock_sweepThresholdsWithin (pq : .pq ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {state after : BeaconState preset fork}
    (computed : processBlock config checks engine state block = .ok after)
    (held : SweepThresholdsWithin state) : SweepThresholdsWithin after :=
  held.of_keyFields_prefix (frame_processBlock computed).keyFieldsPrefix
    (Nat.le_of_eq (processBlock_validators_size pq computed))

/-! ## The thresholds of the registration pass -/

/-- Each effective balance is a whole number of increments, at most `MAX_EFFECTIVE_BALANCE_PQ`. -/
private def EffectiveWithin (b : BeaconState preset .hegota) : Prop :=
  ∀ v ∈ b.validators.data, v.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
    v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ

private theorem min_aligned {a b : Gwei} (one : a % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (two : b % preset.EFFECTIVE_BALANCE_INCREMENT = 0) :
    min a b % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  rw [UInt64.min_def]
  split
  · exact one
  · exact two

/-- A balance less its remainder is a whole number of increments. -/
private theorem rounded_aligned (b : Gwei) :
    (b - b % preset.EFFECTIVE_BALANCE_INCREMENT) % preset.EFFECTIVE_BALANCE_INCREMENT = 0 := by
  have le : b % preset.EFFECTIVE_BALANCE_INCREMENT ≤ b := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
    exact Nat.mod_le _ _
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod, UInt64.toNat_sub_of_le _ _ le, UInt64.toNat_mod]
  simp [Nat.sub_mod_eq_zero_of_mod_eq]

/-- The larger of a threshold in range and an effective balance within the PQ cap is in range. -/
private theorem max_within {t e : Gwei} (held : SweepThresholdWithin preset t)
    (aligned : e % preset.EFFECTIVE_BALANCE_INCREMENT = 0)
    (le : e ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) : SweepThresholdWithin preset (max t e) := by
  rw [UInt64.max_def]
  split
  · rename_i below
    exact ⟨aligned, UInt64.le_trans held.2.1 below, le⟩
  · exact held

/-- A write of one validator within the bound keeps `EffectiveWithin`. -/
private theorem EffectiveWithin.put {b : BeaconState preset .hegota} {k : Nat}
    {inside : k < b.validators.data.size} {w : Validator} (held : EffectiveWithin b)
    (within : w.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
      w.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) :
    EffectiveWithin (b.putValidator k inside w) := by
  intro u member
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact held u old
  · exact within

/-- A write of the first or third loop keeps `EffectiveWithin`.

It keeps an effective balance or caps it.

Or it sets a target's to its balance in whole increments, capped. -/
private theorem EffectiveWithin.write (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {targets : List ValidatorIndex}
    {registered : Array ValidatorPQRegistration} {b b' : BeaconState preset .hegota}
    {i : ValidatorIndex} {v w : Validator} (held : EffectiveWithin b)
    (vOk : getValidator b i = .ok v) (set : b.setValidator i w = .ok b')
    (written : ThresholdWrite targets registered b i v w) : EffectiveWithin b' := by
  obtain ⟨-, eb, -⟩ := written
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  obtain ⟨vAligned, vLe⟩ := held v (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp vOk))
  refine held.put ?_
  rcases eb with same | ⟨m, mLe, mAligned, (⟨-, capped⟩ | ⟨-, bal, -, target⟩)⟩
  · rw [same]; exact ⟨vAligned, vLe⟩
  · rw [capped]
    exact ⟨min_aligned vAligned (mAligned aligned), UInt64.le_trans Std.min_le_left vLe⟩
  · rw [target]
    exact ⟨min_aligned (rounded_aligned bal) (mAligned aligned),
      UInt64.le_trans Std.min_le_right (mLe ⟨caps.compounding, caps.pq⟩)⟩

/-- A move of the second loop keeps `EffectiveWithin`: the source's effective balance becomes 0. -/
private theorem EffectiveWithin.move {b b1 b2 b' : BeaconState preset .hegota}
    {source target : ValidatorIndex} {d : Gwei} {sv : Validator} {e : Epoch}
    (held : EffectiveWithin b) (inc : increaseBalance b target d = .ok b1)
    (zero : b1.setBalance source 0 = .ok b2)
    (set : b2.setValidator source
      { sv with effectiveBalance := 0, exitEpoch := e, withdrawableEpoch := e } = .ok b') :
    EffectiveWithin b' := by
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
  obtain ⟨_, rfl⟩ := setBalance_ok zero
  obtain ⟨_, rfl⟩ := setValidator_ok set
  exact EffectiveWithin.put (b := (b.putBalance _ _ _).putBalance _ _ _) held
    ⟨by simp, UInt64.zero_le⟩

/-- **The thresholds that `process_validator_pq_registrations` returns are in range.**

This is fork.md :162–203 at 60f972c2b.

Take the Heze effective balances to be whole increments, at most `MAX_EFFECTIVE_BALANCE_PQ`.

Each threshold is a registered one in range, or the Heze maximum.

The upgrade raises it to the effective balance of its validator after the merge.

A merge target's effective balance is its balance in whole increments, capped. -/
theorem processValidatorPqRegistrations_sweepThresholdsWithin (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {pre merged : BeaconState preset .hegota}
    {out : Std.TreeMap Nat Gwei}
    (within : ∀ v ∈ pre.validators.data,
      v.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
        v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ)
    (ok : processValidatorPqRegistrations pre = .ok (merged, out)) :
    ∀ (i : Nat) (t : Gwei), out[i]? = some t → SweepThresholdWithin preset t := by
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, fold⟩ :=
    processValidatorPqRegistrations_ok ok
  obtain ⟨credsWithin, -, good⟩ := upgradeCredentials_invariant (targets := []) EffectiveWithin
    (fun _ _ _ _ _ _ held vOk set written => held.write caps aligned vOk set written)
    within credsOk
  have firstWithin : EffectiveWithin first := (applyUpgradeConsolidations_invariant EffectiveWithin
    (fun _ _ _ _ _ _ _ _ _ _ held _ inc zero _ set => held.move inc zero set)
    credsWithin firstFold).1
  -- The first loop records thresholds in range.
  have recorded : ∀ (j : Nat) (t : Gwei), thresholds[j]? = some t →
      SweepThresholdWithin preset t := by
    intro j t found
    obtain ⟨-, raw, u, tOk⟩ := good j t found
    exact ⟨registrationThreshold_aligned aligned tOk, le_registrationThreshold caps.compounding tOk,
      registrationThreshold_le ⟨caps.compounding, caps.pq⟩ tOk⟩
  unfold raiseThresholds at fold
  refine (foldlM_ok_invariant_of_mem (xs := thresholds.toList)
    (fun st : BeaconState preset .hegota × Std.TreeMap Nat Gwei => EffectiveWithin st.1 ∧
      ∀ (j : Nat) (t : Gwei), st.2[j]? = some t → SweepThresholdWithin preset t)
    ?_ ⟨firstWithin, recorded⟩ fold).2
  rintro ⟨b, th⟩ ⟨i, t⟩ ⟨b', th'⟩ member ⟨held, inRange⟩ written
  have tWithin := recorded i t (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member)
  -- The pass records the larger of `t` and an effective balance within the bound.
  have insert {x : Gwei} (xWithin : SweepThresholdWithin preset x) :
      ∀ (j : Nat) (u : Gwei), (th.insert i x)[j]? = some u → SweepThresholdWithin preset u := by
    intro j u found
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · rw [Option.some.inj found] at xWithin
      exact xWithin
    · exact inRange j u found
  obtain ⟨v, vOk, ⟨-, rfl, rfl⟩ | ⟨-, bal, -, set, rfl⟩⟩ := raiseThresholdStep_ok written
  · obtain ⟨vAligned, vLe⟩ := held v (Array.mem_of_getElem? (getValidator_eq_ok_iff.mp vOk))
    exact ⟨held, insert (max_within tWithin vAligned vLe)⟩
  · have target : (min (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT)
        preset.MAX_EFFECTIVE_BALANCE_PQ) % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
        min (bal - bal % preset.EFFECTIVE_BALANCE_INCREMENT) preset.MAX_EFFECTIVE_BALANCE_PQ ≤
          preset.MAX_EFFECTIVE_BALANCE_PQ :=
      ⟨min_aligned (rounded_aligned bal) aligned.2.2.2, Std.min_le_right⟩
    obtain ⟨_, rfl⟩ := setValidator_ok set
    exact ⟨held.put target, insert (max_within tWithin target.1 target.2)⟩

/-! ## The upgrade to PQ -/

/-- `compute_validators` gives each validator a threshold in range when its map holds only such.

The range of each threshold of the map is the premise `within`, which the caller's map must prove.

An index absent from the map takes `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
theorem computeValidators_sweepThresholdsWithin (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {delay : Epoch}
    {pre : BeaconState preset .hegota} {sweepThresholds : Std.TreeMap Nat Gwei}
    {out : Array Validator}
    (within : ∀ (i : Nat) (threshold : Gwei), sweepThresholds[i]? = some threshold →
      SweepThresholdWithin preset threshold)
    (ok : computeValidators delay pre sweepThresholds = .ok out) :
    ∀ validator ∈ out, SweepThresholdWithin preset validator.sweepThreshold := by
  obtain ⟨size, each⟩ := computeValidators_spec ok
  intro validator member
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  obtain ⟨_, _, eq⟩ := each i (size ▸ inside) inside
  rw [eq, upgradeSweepThreshold_sweepThreshold, Std.TreeMap.getD_eq_getD_getElem?]
  cases found : sweepThresholds[i]? with
  | none => exact sweepThresholdWithin_electra caps aligned
  | some threshold => exact within i threshold found

/-- On a Heze state, an effective balance within its bound is within `MAX_EFFECTIVE_BALANCE_PQ`.

It is whole increments when the invariant holds. -/
private theorem effectiveWithin_heze (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {pre : BeaconState preset .hegota}
    (holds : Invariant pre) (capped : EffectiveBalancesCapped pre) :
    ∀ v ∈ pre.validators.data, v.effectiveBalance % preset.EFFECTIVE_BALANCE_INCREMENT = 0 ∧
      v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
  intro v member
  have electra : capMaxAt preset .hegota = preset.MAX_EFFECTIVE_BALANCE_ELECTRA := by
    have notPq : ¬Fork.pq ≤ Fork.hegota := by decide
    have pectra : Fork.pectra ≤ Fork.hegota := by decide
    simp only [capMaxAt, notPq, pectra, ↓reduceIte]
  refine ⟨holds.aligned aligned v member, UInt64.le_trans (capped v member) ?_⟩
  refine UInt64.le_trans (capBoundAt_le_capMaxAt caps .hegota v) ?_
  rw [electra]
  exact caps.pq

/-- The upgrade to PQ gives each validator a sweep threshold in range.

It reads the Heze state it upgrades.

Its effective balances are whole increments within bounds, by the invariant of that state.

It reads the cap law only on that Heze state, before the upgrade. -/
theorem upgradeToPq_sweepThresholdsWithin (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {pre : BeaconState preset .hegota}
    (holds : Invariant pre) (capped : EffectiveBalancesCapped pre)
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    SweepThresholdsWithin post := by
  obtain ⟨merged, _, mergeOk, upgraded, rfl⟩ := upgradeToPq_merged ok
  obtain ⟨out, pass⟩ := mergeConsolidationRegistrations_eq_ok.mp mergeOk
  have named : registrationThresholds (removeUnfinalizedRegistrations pre) = out := by
    unfold registrationThresholds
    rw [pass]
  rw [named] at upgraded
  exact computeValidators_sweepThresholdsWithin caps aligned
    (processValidatorPqRegistrations_sweepThresholdsWithin
    (pre := removeUnfinalizedRegistrations pre)
      caps aligned (fun v member => effectiveWithin_heze caps aligned holds capped v member) pass)
    (upgradeToPqMerged_validators upgraded)

/-- An upgrade that reaches PQ gives each validator a sweep threshold in range.

It reads the invariant and the cap law of the state before the upgrade. -/
theorem upgradeNext_sweepThresholdsWithin_of_pq (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {pre : ForkedBeaconState preset}
    (holds : Invariant pre.state) (capped : EffectiveBalancesCapped pre.state)
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (late : .pq ≤ post.val.fork) :
    SweepThresholdsWithin post.val.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok <;>
    obtain ⟨_, upgraded, rfl⟩ := ok
  case hegota =>
    exact upgradeToPq_sweepThresholdsWithin caps aligned holds capped upgraded
  all_goals exact absurd late (by dsimp; decide)

/-! ## Along a run -/

/-- A step keeps the sweep thresholds in range from PQ.

A slot may cross into PQ, where the upgrade sets them.

It reads the invariant and the cap law of the state before the step.

It reads them also of each state that the upgrades of the slot reach before PQ. -/
theorem Step.forkedSweepThresholdsWithin (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {before after : ForkedBeaconState preset}
    (step : Step config checks before after) (holds : Invariant before.state)
    (capped : EffectiveBalancesCapped before.state) (held : ForkedSweepThresholdsWithin before) :
    ForkedSweepThresholdsWithin after := by
  cases step with
  | block engine signed _ ok =>
    intro pq
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact processBlock_sweepThresholdsWithin pq run.processedOk (held pq)
  | @slot before after computed =>
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
    -- Before PQ each upgrade of the slot keeps the invariant and the cap law.
    refine (processUpgrades_induction
      (property := fun f => ForkedSweepThresholdsWithin f ∧ Invariant f.state ∧
        (f.fork < .pq → EffectiveBalancesCapped f.state))
      (forked := ⟨before.fork, advanced⟩) ?_ ?_ upgraded).1
    · intro pre next ⟨_, preHolds, preCapped⟩ stepOk
      have early : pre.fork < .pq := fork_lt_pq_of_upgradeNext stepOk
      refine ⟨fun late => upgradeNext_sweepThresholdsWithin_of_pq caps aligned preHolds
          (preCapped early) stepOk late, (upgradeNext_invariant preHolds stepOk).1,
        fun still => upgradeNext_capped caps (fun same => absurd (same ▸ still) (by decide))
          stepOk (preCapped early)⟩
    · exact ⟨fun pq => advanceSlot_sweepThresholdsWithin pq caps aligned advancedOk (held pq),
        (advanceSlot_invariant holds advancedOk).1, fun _ => advanceSlot_capped advancedOk capped⟩

/-- Along a run from genesis, each state holds thresholds in range from PQ.

Each step reads the invariant and the cap law of the state before it, which the run gives. -/
theorem Run.forkedSweepThresholdsWithin (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) {g last : ForkedBeaconState preset}
    (run : Run config checks g last) (genesis : Genesis config checks g) :
    ForkedSweepThresholdsWithin last := by
  induction run with
  | nil =>
    intro late
    have early := genesis.before
    have altair : Fork.altair ≤ g.fork := Nat.le_trans (by decide) late
    exact absurd early (Nat.not_lt_of_ge altair)
  | snoc prefixRun step ih =>
    exact step.forkedSweepThresholdsWithin caps aligned
      (prefixRun.invariant genesis.invariant)
      (prefixRun.effectiveBalance_le_capBoundAt genesis caps) ih

/-- **From PQ, every validator of a state reached from genesis has a sweep threshold in range.**

It is a whole number of increments, from `MIN_ACTIVATION_BALANCE` to `MAX_EFFECTIVE_BALANCE_PQ`.

That is the note of `get_max_effective_balance` (pq/beacon-chain.md:1256–1262 at 60f972c2b).

The preset must order its caps and align them, as mainnet and minimal do. -/
theorem Run.sweepThresholdsWithin {g x : ForkedBeaconState preset} (run : Run config checks g x)
    (genesis : Genesis config checks g) (caps : CapOrder preset)
    (aligned : MaxEffectiveBalancesAligned preset) (pq : .pq ≤ x.fork) :
    SweepThresholdsWithin x.state := by
  exact run.forkedSweepThresholdsWithin caps aligned genesis pq

end EthLib.Consensus
