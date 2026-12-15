module

public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadUpgrades
public import EthLib.Consensus.Proofs.Transition.Totality.RunBounds
import Batteries.Data.UInt
import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts

/-!
# Proofs: the upgrades keep the bounds of a run of slots

An upgrade keeps the slot, so it counts no epoch, and the bounds of a run keep their parameters.

Most upgrades carry the fields that the bounds read.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Two registries that are the same sequence have the same sum of effective balances. -/
private theorem effectiveBalanceSum_eq_of_validators {fork post : Fork}
    {state : BeaconState preset fork} {other : BeaconState preset post}
    (same : other.validators.data = state.validators.data) :
    effectiveBalanceSum other = effectiveBalanceSum state := by
  unfold effectiveBalanceSum
  rw [same]

/-- At the upgrade to PQ, each effective balance and each balance is that of the merged state. -/
private theorem upgradeToPq_reads {config : Config} {pre merged : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (merge : mergeConsolidationRegistrations (removeUnfinalizedPqRegistrations pre) = .ok merged) :
    post.validators.data.size = merged.validators.data.size ∧
      (∀ i : Nat, ((post.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
        ((merged.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) ∧
      post.balances.data = merged.balances.data := by
  have computed := upgradeToPq_validators ok merge
  have size := (computeValidators_spec computed).1
  refine ⟨size, fun i => ?_, upgradeToPq_balances ok merge⟩
  by_cases inside : i < merged.validators.data.size
  · have kept := (computeValidators_kept computed i inside (size ▸ inside)).2.1
    simp [Array.getElem?_eq_getElem inside,
      Array.getElem?_eq_getElem (size ▸ inside : i < post.validators.data.size), kept]
  · have outside : post.validators.data.size ≤ i := by omega
    simp [Array.getElem?_eq_none outside, Array.getElem?_eq_none (Nat.le_of_not_lt inside)]

/-- Two states whose effective balances agree at each position have the same sum. -/
theorem effectiveBalanceSum_eq_of_reads {fork post : Fork}
    {state : BeaconState preset fork} {other : BeaconState preset post}
    (size : other.validators.data.size = state.validators.data.size)
    (reads : ∀ i : Nat, ((other.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0 =
      ((state.validators.data[i]?).map (·.effectiveBalance.toNat)).getD 0) :
    effectiveBalanceSum other = effectiveBalanceSum state := by
  rw [effectiveBalanceSum_eq_sum_range, effectiveBalanceSum_eq_sum_range, size]
  exact congrArg List.sum (List.map_congr_left fun i _ => reads i)

/-- A successful upgrade to PQ carries every field that the bounds of a run read.

It changes the registry and the balances.

The pending deposits keep at most their amounts: the upgrade rewrites keys and removes some.

The merge before it moves pending consolidations to new targets, one for one. -/
private theorem upgradeToPq_carried {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    pendingAmount (post.pendingDeposits (by decide)).data.toList ≤
      pendingAmount (pre.pendingDeposits (by decide)).data.toList ∧
      (post.inactivityScores (by decide)).data = (pre.inactivityScores (by decide)).data ∧
      post.historicalRoots = pre.historicalRoots ∧
      (post.historicalSummaries (by decide)).data = (pre.historicalSummaries (by decide)).data ∧
      post.depositBalanceToConsume (by decide) = pre.depositBalanceToConsume (by decide) ∧
      post.consolidationBalanceToConsume (by decide) =
        pre.consolidationBalanceToConsume (by decide) ∧
      post.earliestConsolidationEpoch (by decide) =
        pre.earliestConsolidationEpoch (by decide) ∧
      (post.pendingConsolidations (by decide)).data.size =
        (pre.pendingConsolidations (by decide)).data.size ∧
      post.slashings = pre.slashings := by
  obtain ⟨merged, mid, merge, mok, rfl⟩ := upgradeToPq_merged ok
  obtain ⟨g, retargeted, -⟩ := mergeConsolidationRegistrations_retarget merge
  have size : (merged.pendingConsolidations (by decide)).data.size =
      (pre.pendingConsolidations (by decide)).data.size := by
    rw [retargeted, Array.size_map]
  -- The upgrade rewrites the key of a pending deposit it keeps, and keeps its amount.
  have amounts : pendingAmount (mid.pendingDeposits (by decide)).data.toList ≤
      pendingAmount (pre.pendingDeposits (by decide)).data.toList := by
    have pending :
        (merged.pendingDeposits (by decide)).data = (pre.pendingDeposits (by decide)).data := by
      obtain ⟨_, _, _, _, _, shape⟩ := mergeConsolidationRegistrations_shape merge
      rw [shape]
    have bound := pendingAmount_le_of_amounts (upgradeToPqMerged_pendingAmounts mok)
    rwa [pending] at bound
  obtain ⟨_, _, _, _, _, rfl⟩ := mergeConsolidationRegistrations_shape merge
  refine ⟨amounts, ?_⟩
  replace mok := upgradeToPqMerged_redraw mok
  obtain ⟨_, _, mok, -, rfl⟩ := mok
  unfold upgradeToPqMergedLookahead at mok
  obtain ⟨_, -, mok⟩ := bind_ok_iff.mp mok
  obtain ⟨_, -, mok⟩ := bind_ok_iff.mp mok
  obtain ⟨_, -, mok⟩ := bind_ok_iff.mp mok
  dsimp only at mok
  split at mok
  case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at mok
  simp only [pure, Except.pure, bind, Except.bind] at mok
  split at mok
  · cases mok
  rename_i sets setsOk
  split at mok
  · cases mok
  simp only [Except.ok.injEq] at mok
  subst mok
  rw [liftAccessor, mapError_ok_iff] at setsOk
  rw [upgradeAttestingSets_frame setsOk]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, size, rfl⟩

private theorem length_le_of_filterMapM_ok {α β ε : Type} {f : α → Except ε (Option β)} :
    ∀ {l : List α} {out : List β}, l.filterMapM f = .ok out → out.length ≤ l.length
  | [], out, mapped => by
    simp only [List.filterMapM_nil, pure, Except.pure, Except.ok.injEq] at mapped
    simp [← mapped]
  | x :: l, out, mapped => by
    rw [List.filterMapM_cons, bind_ok_iff] at mapped
    obtain ⟨image, -, mapped⟩ := mapped
    cases image with
    | none =>
      have := length_le_of_filterMapM_ok mapped
      simp only [List.length_cons]
      omega
    | some z =>
      simp only at mapped
      rw [bind_ok_iff] at mapped
      obtain ⟨tail, tailOk, mapped⟩ := mapped
      simp only [pure, Except.pure, Except.ok.injEq] at mapped
      subst mapped
      have := length_le_of_filterMapM_ok tailOk
      simp only [List.length_cons]
      omega

/-- The merge before the upgrade to PQ moves pending partial withdrawals, one for one. -/
private theorem mergeConsolidationRegistrations_partials {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    (merged.pendingPartialWithdrawals (by decide)).data.size =
      (pre.pendingPartialWithdrawals (by decide)).data.size := by
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, secondFold⟩ :=
    mergeConsolidationRegistrations_ok ok
  obtain ⟨out, secondFold⟩ := secondFold
  -- The consolidations write balances and validators, and the other loops write validators.
  have zero := upgradeCredentials_invariant (targets := [])
    (fun b => b.pendingPartialWithdrawals = pre.pendingPartialWithdrawals)
    (fun _ _ _ _ _ _ held _ set _ => by
      obtain ⟨_, rfl⟩ := setValidator_ok set
      exact held) rfl credsOk
  have one : first.pendingPartialWithdrawals = pre.pendingPartialWithdrawals :=
    (applyUpgradeConsolidations_invariant (fun b => b.pendingPartialWithdrawals =
        pre.pendingPartialWithdrawals)
      (fun _ _ _ _ _ _ _ _ _ _ held _ inc zero _ set => by
        obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
        obtain ⟨_, rfl⟩ := setBalance_ok zero
        obtain ⟨_, rfl⟩ := setValidator_ok set
        exact held) zero.1 firstFold).1
  have two : merged.pendingPartialWithdrawals = first.pendingPartialWithdrawals :=
    (raiseThresholds_invariant zero.2.2 (fun b => b.pendingPartialWithdrawals =
        first.pendingPartialWithdrawals)
      (fun _ _ _ _ _ _ held _ set _ => by
        obtain ⟨_, rfl⟩ := setValidator_ok set
        exact held) rfl secondFold).1
  simp [two, one]

/-- The upgrade to PQ adds at most `2 * SLOTS_PER_EPOCH` builder pending withdrawals.

They come from the payments of two epochs. It keeps the number of builders. -/
theorem upgradeToPq_lists {config : Config} {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post) :
    post.latestBlockHeader.slot = pre.latestBlockHeader.slot ∧
      (post.builders (by decide)).data.size = (pre.builders (by decide)).data.size ∧
      (post.builderPendingWithdrawals (by decide)).data.size ≤
        (pre.builderPendingWithdrawals (by decide)).data.size +
          2 * preset.SLOTS_PER_EPOCH.toNat ∧
      (post.pendingPartialWithdrawals (by decide)).data.size =
        (pre.pendingPartialWithdrawals (by decide)).data.size ∧
      (post.validatorPreregistrations (by decide)).data.size = 0 ∧
      (post.builderPreregistrations (by decide)).data.size = 0 := by
  obtain ⟨merged, mid, merge, mok, rfl⟩ := upgradeToPq_merged ok
  obtain ⟨_, header, builders, -, withdrawals, -⟩ := mergeConsolidationRegistrations_frame merge
  obtain ⟨_, ws, -, -, wOk, -, -, hdr, bld, -, bpw, -, -⟩ := upgradeToPqMerged_steps mok
  have partials := mergeConsolidationRegistrations_partials merge
  -- The queue after the upgrade: the old queue, then at most one withdrawal for each payment.
  have queued : ws.data.size ≤ (merged.builderPendingWithdrawals (by decide)).data.size +
      2 * preset.SLOTS_PER_EPOCH.toNat := by
    unfold computeBuilderPendingWithdrawals at wOk
    obtain ⟨_, -, rest⟩ := bind_ok_iff.mp wOk
    obtain ⟨added, addedOk, done⟩ := bind_ok_iff.mp rest
    simp only [pure, Except.pure, Except.ok.injEq] at done
    subst done
    have := length_le_of_filterMapM_ok addedOk
    simp only [Array.size_append, List.size_toArray]
    simpa using this
  -- The fields that the upgrade writes from the merged state, after the attesting sets.
  have fields : (mid.pendingPartialWithdrawals (by decide)).data.size =
        (merged.pendingPartialWithdrawals (by decide)).data.size ∧
      (mid.validatorPreregistrations (by decide)).data.size = 0 ∧
      (mid.builderPreregistrations (by decide)).data.size = 0 := by
    replace mok := upgradeToPqMerged_redraw mok
    obtain ⟨_, _, mok, -, rfl⟩ := mok
    unfold upgradeToPqMergedLookahead at mok
    obtain ⟨_, -, mok⟩ := bind_ok_iff.mp mok
    obtain ⟨_, -, mok⟩ := bind_ok_iff.mp mok
    obtain ⟨_, -, mok⟩ := bind_ok_iff.mp mok
    dsimp only at mok
    split at mok
    case isFalse => simp [liftSsz, Except.mapError, bind, Except.bind] at mok
    simp only [pure, Except.pure, bind, Except.bind] at mok
    split at mok
    · cases mok
    rename_i sets setsOk
    split at mok
    · cases mok
    simp only [Except.ok.injEq] at mok
    subst mok
    rw [liftAccessor, mapError_ok_iff] at setsOk
    rw [upgradeAttestingSets_frame setsOk]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨by rw [hdr, header], ?_, ?_,
    fields.1.trans partials, fields.2⟩
  · rw [bld]
    unfold computeBuilders
    dsimp only
    rw [Array.size_map, builders]
  · rw [bpw, ← withdrawals]
    exact queued

/-- One pending deposit at the upgrade to Gloas makes at most one builder. -/
private theorem onboardDeposit_builders {checks : SignatureChecks}
    {validatorKeys : List Cryptography.Bls.BLSPubkey}
    {state after : BeaconState preset .glamsterdam} {kept kept' : Array PendingDeposit}
    {deposit : PendingDeposit}
    (computed : onboardDeposit config checks validatorKeys (state, kept) deposit =
      .ok (after, kept')) :
    (after.builders (by decide)).data.size ≤ (state.builders (by decide)).data.size + 1 := by
  dsimp only [onboardDeposit] at computed
  split at computed
  · cases computed
    omega
  split at computed
  · obtain ⟨_, _, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨_, _, rest⟩ := bind_ok_iff.mp computed
    cases rest
    simp [BeaconState.putBuilder]
  obtain ⟨_, _, rest⟩ := bind_ok_iff.mp computed
  split at rest
  · obtain ⟨_, added, rest⟩ := bind_ok_iff.mp rest
    cases rest
    exact (listsRise_addBuilderToRegistry added).builders (by decide)
  · simp only [bind, Except.bind, pure, Except.pure] at rest
    repeat' split at rest
    all_goals first
      | (cases rest; omega)
      | cases rest

/-- The onboarding at the upgrade to Gloas makes at most one builder for each pending deposit. -/
private theorem foldlM_onboardDeposit_builders {checks : SignatureChecks}
    {validatorKeys : List Cryptography.Bls.BLSPubkey} :
    ∀ {deposits : List PendingDeposit} {state after : BeaconState preset .glamsterdam}
      {kept kept' : Array PendingDeposit},
      deposits.foldlM (onboardDeposit config checks validatorKeys) (state, kept) =
          .ok (after, kept') →
      (after.builders (by decide)).data.size ≤
        (state.builders (by decide)).data.size + deposits.length
  | [], _, _, _, _, folded => by
    cases folded
    omega
  | deposit :: rest, state, after, kept, kept', folded => by
    rw [List.foldlM_cons] at folded
    obtain ⟨⟨middle, middleKept⟩, step, folded⟩ := bind_ok_iff.mp folded
    have one := onboardDeposit_builders step
    have two := foldlM_onboardDeposit_builders folded
    simp only [List.length_cons]
    omega

/-- Replacing a validator changes the sum of the effective balances by the difference. -/
private theorem effectiveBalanceSum_putValidator {fork : Fork} {state : BeaconState preset fork}
    {index : Nat} (inside : index < state.validators.data.size) (validator : Validator) :
    effectiveBalanceSum (state.putValidator index inside validator) +
        state.validators.data[index].effectiveBalance.toNat =
      effectiveBalanceSum state + validator.effectiveBalance.toNat := by
  unfold effectiveBalanceSum BeaconState.putValidator
  simp only [Serialization.Ssz.RootedForkList.data_set, Array.toList_set, List.map_set]
  have := sum_set_add (l := state.validators.data.toList.map (·.effectiveBalance.toNat))
    (i := index) (by simpa using inside) validator.effectiveBalance.toNat
  simpa using this

/-- Queueing a validator not yet active never raises the sum of the effective balances. -/
private theorem queuePreActivation_effectiveBalanceSum_le {fork : Fork}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queuePreActivation state electra index = .ok after) :
    effectiveBalanceSum after ≤ effectiveBalanceSum state := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨validator, found, _, -, _, -, _, set₁, _, set₂, rfl⟩ := computed
  obtain ⟨_, rfl⟩ := setBalance_ok set₁
  obtain ⟨inside, rfl⟩ := setValidator_ok set₂
  refine (effectiveBalanceSum_eq_of_validators (state := BeaconState.putValidator _ _ inside _)
    rfl).trans_le ?_
  have zeroed := effectiveBalanceSum_putValidator inside
    { validator with effectiveBalance := 0, activationEligibilityEpoch := FAR_FUTURE_EPOCH }
  have kept := effectiveBalanceSum_eq_of_validators (state := state)
    (other := state.putBalance _ ‹_› 0) rfl
  simp only [UInt64.toNat_zero, Nat.add_zero] at zeroed
  exact (Nat.le_add_right _ _).trans (zeroed.trans kept).le

/-- Queueing an excess balance keeps the registry. -/
private theorem queueCompoundingExcess_validators {fork : Fork}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : Nat}
    (computed : queueCompoundingExcess state electra index = .ok after) :
    after.validators = state.validators := by
  unfold queueCompoundingExcess at computed
  split at computed
  · split at computed
    · obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes (liftAccessor_ok.mp computed)
      rfl
    · cases computed
      rfl
  · cases computed
    rfl

/-- The upgrade to Electra never raises the sum of the effective balances. -/
private theorem upgradeToElectra_effectiveBalanceSum_le {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok after) :
    effectiveBalanceSum after ≤ effectiveBalanceSum pre := by
  simp only [upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  have first := foldlM_ok_invariant
    (fun state : BeaconState preset .pectra => effectiveBalanceSum state ≤ effectiveBalanceSum pre)
    (fun _ _ _ before step => (queuePreActivation_effectiveBalanceSum_le step).trans before)
    (Nat.le_of_eq (effectiveBalanceSum_eq_of_validators rfl)) queued
  exact foldlM_ok_invariant
    (fun state : BeaconState preset .pectra => effectiveBalanceSum state ≤ effectiveBalanceSum pre)
    (fun _ _ _ before step => (effectiveBalanceSum_eq_of_validators
      (by rw [queueCompoundingExcess_validators step])).le.trans before)
    first compounded

/-- Replacing a balance changes the sum of the balances by the difference. -/
private theorem balanceSum_putBalance {fork : Fork} {state : BeaconState preset fork}
    {index : Nat} (inside : index < state.balances.data.size) (balance : Gwei) :
    balanceSum (state.putBalance index inside balance) + state.balances.data[index].toNat =
      balanceSum state + balance.toNat := by
  unfold balanceSum BeaconState.putBalance
  simp only [Array.toList_set, List.map_set]
  have := sum_set_add (l := state.balances.data.toList.map (·.toNat)) (i := index)
    (by simpa using inside) balance.toNat
  simpa using this

/-! ## The merge at the upgrade to PQ keeps each effective balance within its balance -/

/-- A merge of one source keeps each effective balance within a multiple of its balance.

That multiple is the hysteresis multiple.

It does not raise the sum of the balances.

The target gains a balance, and the source ends with no balance and no effective balance. -/
private theorem mergeSource_within {b b1 b2 b3 : BeaconState preset .hegota} {e : Epoch}
    {target source : ValidatorIndex} {d : Gwei} {sv : Validator}
    (balance : getBalance b source = .ok d)
    (inc : increaseBalance b target d = .ok b1) (zero : b1.setBalance source 0 = .ok b2)
    (set : b2.setValidator source
      { sv with effectiveBalance := 0, exitEpoch := e, withdrawableEpoch := e } = .ok b3) :
    (EffectiveWithinBalances b → EffectiveWithinBalances b3) ∧ balanceSum b3 ≤ balanceSum b := by
  have readBalance := getBalance_eq_ok_iff.mp balance
  obtain ⟨insideT, fits, h1⟩ := increaseBalance_eq_ok_iff.mp inc
  obtain ⟨insideS, h2⟩ := setBalance_ok zero
  obtain ⟨insideV, h3⟩ := setValidator_ok set
  have sum1 := balanceSum_putBalance insideT (b.balances.data[target.toNat] + d)
  have sum2 := balanceSum_putBalance insideS (0 : Gwei)
  rw [← h2] at sum2
  rw [← h1] at sum1
  have sum3 : balanceSum b3 = balanceSum b2 := by rw [h3]; rfl
  have v2 : b2.validators = b1.validators := by rw [h2]; rfl
  have v1 : b1.validators = b.validators := by rw [h1]; rfl
  have v12 : b2.validators = b.validators := v2.trans v1
  have bal1 : b1.balances.data = b.balances.data.set target.toNat
      (b.balances.data[target.toNat] + d) insideT := by rw [h1]; rfl
  have bal2 : b2.balances.data = b1.balances.data.set source.toNat 0 insideS := by rw [h2]; rfl
  have bal3 : b3.balances.data = b2.balances.data := by rw [h3]; rfl
  have v3 : b3.validators.data = b2.validators.data.set source.toNat
      { sv with effectiveBalance := 0, exitEpoch := e, withdrawableEpoch := e } insideV := by
    rw [h3]; rfl
  have credit : (b.balances.data[target.toNat] + d).toNat =
      b.balances.data[target.toNat].toNat + d.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  refine ⟨fun held j => ?_, ?_⟩
  · rw [v3, bal3, bal2, Array.getElem?_set, Array.getElem?_set]
    split
    · simp
    rename_i apart
    rw [v12, bal1, Array.getElem?_set]
    refine (held j).trans (Nat.mul_le_mul_right _ ?_)
    split
    · rename_i same
      subst same
      simp only [Array.getElem?_eq_getElem insideT, Option.map_some, Option.getD_some, credit]
      omega
    · exact Nat.le_refl _
  · -- The target gains `d` and the source gives up at least `d`.
    have gave : d.toNat ≤ b1.balances.data[source.toNat].toNat := by
      by_cases same : target.toNat = source.toNat
      · have key : b1.balances.data[source.toNat]? = some (b.balances.data[target.toNat] + d) := by
          rw [bal1, ← same, Array.getElem?_set_self]
        rw [Array.getElem?_eq_getElem insideS, Option.some.injEq] at key
        rw [key, credit]
        omega
      · have key : b1.balances.data[source.toNat]? = some d := by
          rw [bal1, Array.getElem?_set_ne insideT same]
          exact readBalance
        rw [Array.getElem?_eq_getElem insideS, Option.some.injEq] at key
        rw [key]
    simp only [UInt64.toNat_zero, credit] at sum1 sum2
    omega

/-- A merge of one source into a distinct target keeps the sum of the balances.

The target gains the source's balance, and the source keeps none. -/
private theorem mergeSource_sum {b b1 b2 b3 : BeaconState preset .hegota} {e : Epoch}
    {target source : ValidatorIndex} {d : Gwei} {sv : Validator}
    (balance : getBalance b source = .ok d)
    (inc : increaseBalance b target d = .ok b1) (zero : b1.setBalance source 0 = .ok b2)
    (set : b2.setValidator source
      { sv with effectiveBalance := 0, exitEpoch := e, withdrawableEpoch := e } = .ok b3)
    (apart : target.toNat ≠ source.toNat) :
    balanceSum b3 = balanceSum b := by
  have readBalance := getBalance_eq_ok_iff.mp balance
  obtain ⟨insideT, fits, h1⟩ := increaseBalance_eq_ok_iff.mp inc
  obtain ⟨insideS, h2⟩ := setBalance_ok zero
  obtain ⟨insideV, h3⟩ := setValidator_ok set
  have sum1 := balanceSum_putBalance insideT (b.balances.data[target.toNat] + d)
  have sum2 := balanceSum_putBalance insideS (0 : Gwei)
  rw [← h2] at sum2
  rw [← h1] at sum1
  have sum3 : balanceSum b3 = balanceSum b2 := by rw [h3]; rfl
  have bal1 : b1.balances.data = b.balances.data.set target.toNat
      (b.balances.data[target.toNat] + d) insideT := by rw [h1]; rfl
  have credit : (b.balances.data[target.toNat] + d).toNat =
      b.balances.data[target.toNat].toNat + d.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt fits]
  -- The source still holds `d` after the target's credit.
  have key : b1.balances.data[source.toNat]? = some d := by
    rw [bal1, Array.getElem?_set_ne insideT apart]
    exact readBalance
  rw [Array.getElem?_eq_getElem insideS, Option.some.injEq] at key
  rw [key] at sum2
  simp only [UInt64.toNat_zero, credit] at sum1 sum2
  omega

/-- A target's effective balance from its balance is at most that balance. -/
private theorem mergedEffective_le_balance (balance m : Gwei) :
    (min (balance - balance % preset.EFFECTIVE_BALANCE_INCREMENT) m).toNat ≤ balance.toNat := by
  have le : balance % preset.EFFECTIVE_BALANCE_INCREMENT ≤ balance := by
    rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]
    exact Nat.mod_le _ _
  have whole := UInt64.toNat_sub_of_le _ _ le
  rw [UInt64.min_def]
  split
  · omega
  · rename_i above
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp above)
    omega

/-- The write of one registration keeps each effective balance within its balance.

It keeps the balances.

A target's effective balance comes from its balance.

Any other validator's effective balance only falls to its cap, so their sum does not rise. -/
private theorem registrationStep_within {targets : List ValidatorIndex}
    {registered : Array ValidatorPQRegistration}
    {b b' : BeaconState preset .hegota} {i : ValidatorIndex} {v w : Validator}
    (vOk : getValidator b i = .ok v) (set : b.setValidator i w = .ok b')
    (written : ThresholdWrite targets registered b i v w) :
    (EffectiveWithinBalances b → EffectiveWithinBalances b') ∧ b'.balances = b.balances ∧
      (i ∉ targets → effectiveBalanceSum b' ≤ effectiveBalanceSum b) := by
  obtain ⟨-, eb, -⟩ := written
  have read := getValidator_eq_ok_iff.mp vOk
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  have old : b.validators.data[i.toNat] = v :=
    Option.some.inj ((Array.getElem?_eq_getElem inside).symm.trans read)
  refine ⟨fun held j => ?_, rfl, fun notTarget => ?_⟩
  · by_cases same : i.toNat = j
    · subst same
      have before := held i.toNat
      simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set_self, read, Option.map_some, Option.getD_some] at before ⊢
      rcases eb with same | ⟨m, -, -, (⟨-, eq⟩ | ⟨-, bal, balOk, eq⟩)⟩
      · rw [same]; exact before
      · have lower : w.effectiveBalance.toNat ≤ v.effectiveBalance.toNat := by
          rw [eq]; exact UInt64.le_iff_toNat_le.mp Std.min_le_left
        exact (Nat.mul_le_mul_right _ lower).trans before
      · rw [getBalance_eq_ok_iff.mp balOk, Option.map_some, Option.getD_some, eq]
        exact (Nat.mul_le_mul_right _ (mergedEffective_le_balance bal m)).trans
          (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    · simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
        Array.getElem?_set_ne _ same] using held j
  · rcases eb with same | ⟨m, -, -, (⟨-, eq⟩ | ⟨member, -⟩)⟩
    · have sum := effectiveBalanceSum_putValidator inside w
      rw [old, same] at sum
      omega
    · have sum := effectiveBalanceSum_putValidator inside w
      have lower : w.effectiveBalance.toNat ≤ v.effectiveBalance.toNat := by
        rw [eq]; exact UInt64.le_iff_toNat_le.mp Std.min_le_left
      rw [old] at sum
      omega
    · exact absurd member notTarget

/-- Without a consolidation entry the registration pass does not raise the effective balance sum.

It moves no balance and only lowers effective balances. -/
theorem mergeConsolidationRegistrations_effective_le {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged)
    (keys : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data, isConsolidationEntry r = false) :
    effectiveBalanceSum merged ≤ effectiveBalanceSum pre := by
  -- Each pair names a consolidation entry, so there is none.
  have empty : appliedConsolidations pre = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun p member => by
      obtain ⟨r, rIn, entry, -⟩ :=
        getConsolidationTargets_mem rfl p ((appliedConsolidations_sublist pre).subset member)
      rw [keys r rIn] at entry
      cases entry
  refine (mergeConsolidationRegistrations_invariant
    (fun b => effectiveBalanceSum b ≤ effectiveBalanceSum pre)
    (fun _ _ _ _ _ _ held vOk set written =>
      ((registrationStep_within vOk set written).2.2 (by rw [empty]; exact List.not_mem_nil)).trans
        held) ?_ (Nat.le_refl _) ok).1
  intro _ _ _ _ _ _ _ _ member
  rw [empty] at member
  cases member

/-- The merge keeps each effective balance within its balance, and does not raise their sum. -/
theorem mergeConsolidationRegistrations_within {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    (EffectiveWithinBalances pre → EffectiveWithinBalances merged) ∧
      balanceSum merged ≤ balanceSum pre := by
  exact (mergeConsolidationRegistrations_invariant
    (fun b => (EffectiveWithinBalances pre → EffectiveWithinBalances b) ∧
      balanceSum b ≤ balanceSum pre)
    (fun _ _ _ _ _ _ ⟨within, summed⟩ vOk set written =>
      let kept := registrationStep_within vOk set written
      ⟨kept.1 ∘ within, by unfold balanceSum at summed ⊢; rw [kept.2.1]; exact summed⟩)
    (fun _ _ _ _ _ _ _ _ _ _ held balance inc zero _ set =>
      have moved := mergeSource_within balance inc zero set
      ⟨moved.1 ∘ held.1, moved.2.trans held.2⟩)
    ⟨id, Nat.le_refl _⟩ ok).1

/-- The merge keeps the sum of the balances.

Each applied pair moves its source's whole balance to a distinct target. -/
theorem mergeConsolidationRegistrations_balanceSum {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    balanceSum merged = balanceSum pre := by
  exact (mergeConsolidationRegistrations_invariant (fun b => balanceSum b = balanceSum pre)
    (fun _ _ _ _ _ _ summed vOk set written =>
      let kept := registrationStep_within vOk set written
      by unfold balanceSum at summed ⊢; rw [kept.2.1]; exact summed)
    (fun _ source target _ _ _ _ _ member _ held balance inc zero _ set => by
      -- An applied pair comes from a consolidation entry, whose target is another validator.
      obtain ⟨r, -, entry, rSource, rTarget, -⟩ :=
        getConsolidationTargets_mem rfl _ ((appliedConsolidations_sublist _).subset member)
      have apart : target.toNat ≠ source.toNat := fun same => by
        simp only [isConsolidationEntry, bne_iff_ne, ne_eq] at entry
        exact entry (by rw [rTarget, rSource]; exact (UInt64.toNat_inj.mp same))
      exact (mergeSource_sum balance inc zero set apart).trans held)
    rfl ok).1

/-- What each step of the queueing at Electra keeps, and the supply it never raises. -/
private structure ElectraStep {fork : Fork} (state after : BeaconState preset fork) : Prop where
  supply : balanceSum after + pendingDepositSum after ≤ balanceSum state + pendingDepositSum state
  exits : ∀ validator ∈ after.validators.data,
    ∃ old ∈ state.validators.data, old.exitEpoch = validator.exitEpoch
  scores : after.inactivityScores = state.inactivityScores
  roots : after.historicalRoots = state.historicalRoots
  summaries : after.historicalSummaries = state.historicalSummaries
  depositChurn : after.depositBalanceToConsume = state.depositBalanceToConsume
  exitChurn : after.exitBalanceToConsume = state.exitBalanceToConsume
  consolidationChurn : after.consolidationBalanceToConsume = state.consolidationBalanceToConsume
  queue : after.earliestExitEpoch = state.earliestExitEpoch
  consolidations : after.earliestConsolidationEpoch = state.earliestConsolidationEpoch
  slashings : after.slashings = state.slashings

private theorem ElectraStep.refl {fork : Fork} (state : BeaconState preset fork) :
    ElectraStep state state :=
  ⟨Nat.le_refl _, fun validator member => ⟨validator, member, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl⟩

private theorem ElectraStep.trans {fork : Fork} {first second third : BeaconState preset fork}
    (one : ElectraStep first second) (two : ElectraStep second third) :
    ElectraStep first third := by
  refine ⟨two.supply.trans one.supply, fun validator member => ?_, two.scores.trans one.scores,
    two.roots.trans one.roots, two.summaries.trans one.summaries,
    two.depositChurn.trans one.depositChurn, two.exitChurn.trans one.exitChurn,
    two.consolidationChurn.trans one.consolidationChurn, two.queue.trans one.queue,
    two.consolidations.trans one.consolidations,
    two.slashings.trans one.slashings⟩
  obtain ⟨middle, middleMember, same⟩ := two.exits validator member
  obtain ⟨old, oldMember, same'⟩ := one.exits middle middleMember
  exact ⟨old, oldMember, same'.trans same⟩

/-- Queueing a validator not yet active moves its balance into the queue. -/
private theorem electraStep_queuePreActivation {fork : Fork}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queuePreActivation state electra index = .ok after) :
    ElectraStep state after := by
  simp only [queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨validator, found, balance, gotBalance, pending, appended, _, set₁, _, set₂, shape⟩ :=
    computed
  obtain ⟨inside₁, rfl⟩ := setBalance_ok set₁
  obtain ⟨inside₂, rfl⟩ := setValidator_ok set₂
  have balances : after.balances = (state.putBalance _ inside₁ 0).balances := by
    rw [← shape]
    rfl
  have queued : after.pendingDeposits electra = pending := by
    rw [← shape]
  have validators : after.validators.data =
      state.validators.data.set index.toNat
        { validator with effectiveBalance := 0, activationEligibilityEpoch := FAR_FUTURE_EPOCH }
        inside₂ := by
    rw [← shape]
    simp [BeaconState.putValidator, BeaconState.putBalance]
  subst shape
  refine ⟨?_, fun member mem => ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have moved := balanceSum_putBalance inside₁ 0
    rw [(Array.getElem?_eq_some_iff.mp (getBalance_eq_ok_iff.mp gotBalance)).2,
      UInt64.toNat_zero] at moved
    rw [balanceSum_eq_of_balances balances, pendingDepositSum_of_electra electra,
      pendingDepositSum_of_electra electra, queued]
    simp only [appendWithinLimit_data appended, Array.toList_push, pendingAmount, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    omega
  · rw [validators] at mem
    rcases Array.mem_or_eq_of_mem_set mem with old | rfl
    · exact ⟨member, old, rfl⟩
    · exact ⟨validator, mem_of_getValidator found, rfl⟩

/-- Queueing an excess balance moves the excess into the queue. -/
private theorem electraStep_queueCompoundingExcess {fork : Fork}
    {state after : BeaconState preset fork} {electra : .pectra ≤ fork} {index : Nat}
    (computed : queueCompoundingExcess state electra index = .ok after) :
    ElectraStep state after := by
  unfold queueCompoundingExcess at computed
  split at computed
  · split at computed
    · obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps (liftAccessor_ok.mp computed)
      -- The excess that leaves the balance at the index waits as a pending deposit.
      have supply : balanceSum run.result + pendingDepositSum run.result ≤
          balanceSum state + pendingDepositSum state := by
        rw [pendingDepositSum_of_electra electra, pendingDepositSum_of_electra electra,
          run.pendingDeposits_result]
        by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
        · obtain ⟨inside, lowered⟩ := setBalance_ok (run.loweredOk above)
          have balances : run.result.balances =
              (state.putBalance _ inside preset.MIN_ACTIVATION_BALANCE).balances := by
            rw [run.balances_result, ite_eq_left above, lowered]
          have moved := balanceSum_putBalance inside preset.MIN_ACTIVATION_BALANCE
          rw [(Array.getElem?_eq_some_iff.mp (getBalance_eq_ok_iff.mp run.balanceOk)).2] at moved
          rw [balanceSum_eq_of_balances balances, ite_eq_left above]
          simp only [appendWithinLimit_data (run.pendingOk above), Array.toList_push,
            pendingAmount, List.map_append, List.sum_append, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil]
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt above)]
          have := UInt64.lt_iff_toNat_lt.mp above
          omega
        · have balances : run.result.balances = state.balances := by
            rw [run.balances_result, ite_eq_right above]
          rw [balanceSum_eq_of_balances balances, ite_eq_right above]
      rw [run.result_writes] at supply ⊢
      exact ⟨supply, fun member mem => ⟨member, mem, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl⟩
    · cases computed
      exact .refl _
  · cases computed
    exact .refl _

/-- The activation exit churn is within the bound of one exit churn. -/
private theorem getActivationExitChurnLimit_le {fork : Fork} {state : BeaconState preset fork}
    {churn : Gwei} (computed : getActivationExitChurnLimit config state = .ok churn) :
    churn.toNat ≤ exitChurnCeiling config state := by
  simp only [getActivationExitChurnLimit, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at computed
  obtain ⟨_, wholeOk, rfl⟩ := computed
  obtain ⟨total, totalOk, -, rfl⟩ := getBalanceChurnLimit_ok_iff.mp wholeOk
  have totalLe := (getTotalActiveBalance_bounds totalOk).2
  have remainder : ∀ amount : Gwei, amount % preset.EFFECTIVE_BALANCE_INCREMENT ≤ amount :=
    fun amount => Base.Uint64.mod_le _ _
  have share : (total / config.CHURN_LIMIT_QUOTIENT).toNat ≤ total.toNat := by
    rw [UInt64.toNat_div]
    exact Nat.div_le_self _ _
  rw [UInt64.toNat_min, roundToIncrement, UInt64.toNat_sub_of_le _ _ (remainder _), UInt64.max_def]
  unfold exitChurnCeiling
  split <;> omega

/-- The latest exit epoch that is set stays within a bound that covers its start and each one. -/
private theorem foldl_latestExit_le {bound : Nat} :
    ∀ (validators : List Validator) (start : UInt64), start.toNat ≤ bound →
      (∀ validator ∈ validators, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
        validator.exitEpoch.toNat ≤ bound) →
      (validators.foldl (fun latest validator =>
        if validator.exitEpoch = FAR_FUTURE_EPOCH then latest
        else max latest validator.exitEpoch) start).toNat ≤ bound
  | [], _, startLe, _ => startLe
  | validator :: rest, start, startLe, each => by
    rw [List.foldl_cons]
    refine foldl_latestExit_le rest _ ?_ fun other member =>
      each other (List.mem_cons_of_mem _ member)
    split
    · exact startLe
    · rename_i set
      rw [UInt64.toNat_max]
      exact max_le startLe (each validator List.mem_cons_self set)

/-- What the upgrade to Electra keeps or starts, for the bounds of a run. -/
private structure ElectraBounds (config : Config) (pre : BeaconState preset .dencun)
    (after : BeaconState preset .pectra) : Prop where
  /-- The balances plus the pending deposits do not rise. -/
  supply : balanceSum after + pendingDepositSum after ≤ balanceSum pre + pendingDepositSum pre
  /-- Each exit epoch is that of a validator before. -/
  exits : ∀ validator ∈ after.validators.data,
    ∃ old ∈ pre.validators.data, old.exitEpoch = validator.exitEpoch
  /-- The inactivity scores carry over. -/
  scores : (after.inactivityScores (by decide)).data = (pre.inactivityScores (by decide)).data
  /-- The historical roots carry over. -/
  roots : after.historicalRoots = pre.historicalRoots
  /-- The historical summaries carry over. -/
  summaries :
    (after.historicalSummaries (by decide)).data = (pre.historicalSummaries (by decide)).data
  /-- The deposit churn starts at zero. -/
  depositChurn : after.depositBalanceToConsume (by decide) = 0
  /-- The exit churn starts within the bound of one exit churn. -/
  exitChurn : (after.exitBalanceToConsume (by decide)).toNat ≤ exitChurnCeiling config pre
  /-- The consolidation churn starts within the bound of one consolidation churn. -/
  consolidationChurn : (after.consolidationBalanceToConsume (by decide)).toNat ≤
    consolidationChurnCeiling config pre
  /-- The exit queue opens one past any bound on the first activation epoch and on each exit. -/
  queue : ∀ bound : Nat,
    (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ bound →
    (∀ validator ∈ pre.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ bound) →
    (after.earliestExitEpoch (by decide)).toNat ≤ bound + 1
  /-- The consolidation queue opens at the first activation epoch. -/
  consolidations : (after.earliestConsolidationEpoch (by decide)).toNat =
    (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat
  /-- The slashed balances carry over. -/
  slashings : after.slashings = pre.slashings

/-- The upgrade to Electra keeps or starts what the bounds of a run read. -/
private theorem upgradeToElectra_bounds {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok after) :
    ElectraBounds config pre after := by
  simp only [upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨activation, activationOk, earliest, earliestOk, exitChurn, exitOk, consolidationChurn,
    consolidationOk, middle, queued, compounded⟩ := computed
  have first := foldlM_ok_rel ElectraStep ElectraStep.refl ElectraStep.trans
    (fun _ _ _ step => electraStep_queuePreActivation step) queued
  have kept := foldlM_ok_invariant (ElectraStep _)
    (fun _ _ _ before step => before.trans (electraStep_queueCompoundingExcess step))
    first compounded
  simp only [liftAccessor_ok, liftArith, mapError_ok_iff] at activationOk earliestOk
  have activationEq := (computeActivationExitEpoch_ok_iff.mp activationOk).2
  have earliestEq := (Uint64.addChecked_ok_iff.mp earliestOk).2
  refine ⟨?_, fun validator member => ?_, by rw [kept.scores]; rfl, kept.roots,
    by rw [kept.summaries]; rfl, by rw [kept.depositChurn]; rfl, ?_, ?_,
    fun bound early exits => ?_, ?_, kept.slashings⟩
  · refine kept.supply.trans (Nat.le_of_eq ?_)
    rw [balanceSum_eq_of_balances (state := pre) rfl]
    rfl
  · obtain ⟨old, oldMember, same⟩ := kept.exits validator member
    exact ⟨old, oldMember, same⟩
  · rw [kept.exitChurn]
    exact getActivationExitChurnLimit_le (liftAccessor_ok.mp exitOk)
  · rw [kept.consolidationChurn]
    exact getConsolidationChurnLimit_le_ceiling (liftAccessor_ok.mp consolidationOk)
  · rw [kept.queue]
    change earliest.toNat ≤ bound + 1
    have latest := foldl_latestExit_le pre.validators.data.toList activation (by omega)
      fun validator member => exits validator (Array.mem_toList_iff.mp member)
    rw [Array.foldl_toList] at latest
    rw [earliestEq]
    exact Nat.add_le_add latest (Nat.le_refl _)
  · rw [kept.consolidations]
    change activation.toNat = _
    exact activationEq

/-- An upgrade before the one to PQ never raises the sum of the effective balances.

The merge at the upgrade to PQ can raise it. -/
private theorem upgradeNext_effectiveBalanceSum_le {pre : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (notHeze : pre.fork ≠ .hegota) (computed : upgradeNext config checks pre = .ok next) :
    effectiveBalanceSum next.val.state ≤ effectiveBalanceSum pre.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (effectiveBalanceSum_eq_of_validators (upgradeToAltair_spec upgraded).1).le
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact (effectiveBalanceSum_eq_of_validators rfl).le
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact upgradeToElectra_effectiveBalanceSum_le upgraded
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (effectiveBalanceSum_eq_of_validators (upgradeToFulu_spec upgraded).1).le
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (effectiveBalanceSum_eq_of_validators (upgradeToGloas_spec upgraded).1).le
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact (effectiveBalanceSum_eq_of_validators (upgradeHezeFields_lists state).1).le
  case hegota => exact absurd rfl notHeze
  all_goals simp only [upgradeNext] at computed; cases computed

/-- Two lists of balances that are the same sequence have the same sum. -/
private theorem balanceSum_eq_of_data {fork post : Fork} {state : BeaconState preset fork}
    {other : BeaconState preset post} (same : other.balances.data = state.balances.data) :
    balanceSum other = balanceSum state := by
  unfold balanceSum
  rw [same]

variable {start : RunStart} {budget elapsed : Nat}

/-- A state with no more effective balance than another keeps the bound on them. -/
private theorem RunBounded.effective_of_le {fork post : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset post} (holds : RunBounded config start budget elapsed state)
    (le : effectiveBalanceSum after ≤ effectiveBalanceSum state) :
    effectiveBalanceSum after ≤ start.effective ∨
      effectiveBalanceSum after *
          (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
        (start.supply + elapsed * preset.epochIssuanceBeforeAltair budget) *
          preset.HYSTERESIS_QUOTIENT.toNat :=
  holds.effective.imp le.trans (Nat.le_trans (Nat.mul_le_mul_right _ le))

/-- An upgrade before Electra keeps the bounds when it carries what they read.

The inactivity scores and historical summaries it starts must be within their bounds. -/
private theorem RunBounded.of_early {fork post : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset post} (holds : RunBounded config start budget elapsed state)
    (early : post < .pectra) (forward : fork ≤ post)
    (effective : effectiveBalanceSum after ≤ effectiveBalanceSum state)
    (load : registryLoadFactor post * registryLoad after ≤ start.load)
    (validators : after.validators.data = state.validators.data)
    (balances : after.balances.data = state.balances.data)
    (scores : ∀ altair : .altair ≤ post, ∀ score ∈ (after.inactivityScores altair).data,
      score.toNat ≤ start.scores + config.INACTIVITY_SCORE_BIAS.toNat * elapsed)
    (roots : after.historicalRoots = state.historicalRoots)
    (summaries : ∀ capella : .shapella ≤ post,
      (after.historicalSummaries capella).data.size ≤ start.history + elapsed)
    (slashings : after.slashings = state.slashings) :
    RunBounded config start budget elapsed after := by
  have notElectra : ¬ Fork.pectra ≤ post := Nat.not_le_of_lt early
  refine ⟨?_, holds.effective_of_le effective, load, scores, ?_,
    fun electra => absurd electra notElectra, fun electra => absurd electra notElectra,
    by rw [roots]; exact holds.roots, summaries,
    fun electra => absurd electra notElectra, fun electra => absurd electra notElectra,
    fun electra => absurd electra notElectra, fun electra => absurd electra notElectra,
    (slashedBalanceSum_eq_of_slashings slashings).trans_le holds.slashed,
    .of_lt (Nat.lt_trans early (by decide)) _,
    fun gloas => absurd (Nat.le_trans (by decide) gloas) notElectra,
    fun gloas => absurd (Nat.le_trans (by decide) gloas) notElectra,
    fun electra => absurd electra notElectra,
    fun pq => absurd (Nat.le_trans (by decide) pq) notElectra,
    fun pq => absurd (Nat.le_trans (by decide) pq) notElectra⟩
  · rw [balanceSum_eq_of_data balances, pendingDepositSum_of_lt early]
    have := holds.supply
    rw [pendingDepositSum_of_lt (Nat.lt_of_le_of_lt forward early)] at this
    exact this
  · rw [validators]
    exact holds.exits

/-- An upgrade from Electra keeps the bounds when it carries what they read.

It may lower the supply. -/
private theorem RunBounded.of_carried {fork post : Fork} {state : BeaconState preset fork}
    {after : BeaconState preset post} (holds : RunBounded config start budget elapsed state)
    (electra : .pectra ≤ fork)
    (supply : balanceSum after + pendingDepositSum after ≤
      balanceSum state + pendingDepositSum state)
    (effective : effectiveBalanceSum after ≤ effectiveBalanceSum state)
    (load : registryLoadFactor post * registryLoad after ≤ start.load)
    (exits : ∀ validator ∈ after.validators.data, validator.exitEpoch ≠ FAR_FUTURE_EPOCH →
      validator.exitEpoch.toNat ≤ start.ceilingAt preset budget elapsed)
    (scores : ∀ (later : .altair ≤ post) (earlier : .altair ≤ fork),
      (after.inactivityScores later).data = (state.inactivityScores earlier).data)
    (roots : after.historicalRoots = state.historicalRoots)
    (summaries : ∀ (later : .shapella ≤ post) (earlier : .shapella ≤ fork),
      (after.historicalSummaries later).data = (state.historicalSummaries earlier).data)
    (depositChurn : ∀ (later : .pectra ≤ post) (earlier : .pectra ≤ fork),
      after.depositBalanceToConsume later = state.depositBalanceToConsume earlier)
    (exitChurn : ∀ (later : .pectra ≤ post) (earlier : .pectra ≤ fork),
      after.exitBalanceToConsume later = state.exitBalanceToConsume earlier)
    (consolidationChurn : ∀ (later : .pectra ≤ post) (earlier : .pectra ≤ fork),
      after.consolidationBalanceToConsume later = state.consolidationBalanceToConsume earlier)
    (pendingConsolidations : ∀ (later : .pectra ≤ post) (earlier : .pectra ≤ fork),
      (after.pendingConsolidations later).data = (state.pendingConsolidations earlier).data)
    (queue : ∀ (later : .pectra ≤ post) (earlier : .pectra ≤ fork),
      after.earliestExitEpoch later = state.earliestExitEpoch earlier)
    (consolidations : ∀ (later : .pectra ≤ post) (earlier : .pectra ≤ fork),
      after.earliestConsolidationEpoch later = state.earliestConsolidationEpoch earlier)
    (slashings : after.slashings = state.slashings) (before : post < .pq)
    -- The pending partial withdrawals keep their number.
    (partials : ∀ (later : .pectra ≤ post) (earlier : .pectra ≤ fork),
      (after.pendingPartialWithdrawals later).data.size =
        (state.pendingPartialWithdrawals earlier).data.size)
    -- From Gloas the builders and their pending withdrawals keep their bounds.
    (lists : ∀ gloas : .glamsterdam ≤ post,
      (after.builderPendingWithdrawals gloas).data.size ≤ start.builderWithdrawals.toNat +
          elapsed * preset.SLOTS_PER_EPOCH.toNat + (after.latestBlockHeader.slot.toNat + 1) ∧
        (after.builders gloas).data.size ≤ start.builders.toNat + start.load +
          preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat *
            (after.latestBlockHeader.slot.toNat + 1)) :
    RunBounded config start budget elapsed after := by
  have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) electra
  have notPq : ¬ Fork.pq ≤ post := Nat.not_le_of_lt before
  have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) electra
  refine ⟨supply.trans holds.supply, holds.effective_of_le effective, load,
    fun later score member => ?_, exits,
    fun later => by rw [queue later electra]; exact holds.queue electra,
    fun later => by rw [consolidations later electra]; exact holds.consolidations electra,
    by rw [roots]; exact holds.roots,
    fun later => by rw [summaries later capella]; exact holds.summaries capella,
    fun later => by rw [depositChurn later electra]; exact holds.depositChurn electra,
    fun later => by rw [exitChurn later electra]; exact holds.exitChurn electra,
    fun later => by
      rw [consolidationChurn later electra]; exact holds.consolidationChurn electra,
    fun later => by
      rw [pendingConsolidations later electra]; exact holds.consolidationQueue electra,
    (slashedBalanceSum_eq_of_slashings slashings).trans_le holds.slashed, .of_lt before _,
    fun gloas => by simpa [notPq] using (lists gloas).1, fun gloas => (lists gloas).2,
    fun later => by rw [partials later electra]; exact holds.partialWithdrawals electra,
    fun pq => absurd pq notPq, fun pq => absurd pq notPq⟩
  rw [scores later altair] at member
  exact holds.scores altair score member

/-- The upgrade to Altair keeps the bounds, with its inactivity scores at zero. -/
private theorem RunBounded.of_upgradeToAltair {pre : BeaconState preset .phase0}
    {after : BeaconState preset .altair} (holds : RunBounded config start budget elapsed pre)
    (effective : effectiveBalanceSum after ≤ effectiveBalanceSum pre)
    (load : registryLoadFactor .altair * registryLoad after ≤ start.load)
    (computed : upgradeToAltair config pre = .ok after) :
    RunBounded config start budget elapsed after := by
  obtain ⟨validators, balances, -⟩ := upgradeToAltair_spec computed
  obtain ⟨middle, folded, committee, shape⟩ := upgradeToAltair_ok computed
  obtain ⟨participation, rfl, -⟩ := foldlM_translateAttestation folded
  have scores : (after.inactivityScores (by decide)).data =
      Array.replicate pre.validators.data.size 0 := by
    subst shape
    rfl
  refine holds.of_early (by decide) (by decide) effective load validators balances
    (fun _ score member => ?_) (by subst shape; rfl) (fun capella => absurd capella (by decide))
    (by subst shape; rfl)
  rw [scores, Array.mem_replicate] at member
  rw [member.2]
  exact Nat.zero_le _

/-- A carry-over before Electra keeps the bounds, with any new score at zero. -/
private theorem RunBounded.of_carryFields {fork post : Fork} {pre : BeaconState preset fork}
    (holds : RunBounded config start budget elapsed pre) (upgrade : fork < post)
    (before : post < .glamsterdam) (early : post < .pectra)
    (load : registryLoadFactor post * registryLoad (carryFields config post pre upgrade before) ≤
      start.load) :
    RunBounded config start budget elapsed (carryFields config post pre upgrade before) := by
  refine holds.of_early early (Nat.le_of_lt upgrade) (effectiveBalanceSum_eq_of_validators rfl).le
    load rfl rfl (fun later score member => ?_) rfl (fun later => ?_) rfl
  · by_cases altair : Fork.altair ≤ fork
    · simp only [carryFields, altair, ↓reduceDIte, carryList] at member
      exact holds.scores altair score member
    · simp only [carryFields, altair, ↓reduceDIte, zeroPerValidator, Array.mem_replicate] at member
      rw [member.2]
      exact Nat.zero_le _
  · by_cases capella : Fork.shapella ≤ fork
    · simp only [carryFields, capella, ↓reduceDIte]
      exact holds.summaries capella
    · simp only [carryFields, capella, ↓reduceDIte]
      exact Nat.zero_le _

/-- The upgrade to Electra keeps the bounds, under the conditions of one upgrade. -/
private theorem RunBounded.of_upgradeToElectra {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (holds : RunBounded config start budget elapsed pre)
    (budgeted : effectiveBalanceSum pre ≤ budget)
    (first : (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      start.ceilingAt preset budget elapsed)
    (effective : effectiveBalanceSum after ≤ effectiveBalanceSum pre)
    (load : registryLoadFactor .pectra * registryLoad after ≤ start.load)
    (computed : upgradeToElectra config pre = .ok after) :
    RunBounded config start budget elapsed after := by
  obtain ⟨supply, exits, scores, roots, summaries, depositChurn, exitChurn, consolidationChurn,
    queue, consolidations, slashings⟩ := upgradeToElectra_bounds computed
  refine ⟨supply.trans holds.supply, holds.effective_of_le effective, load,
    fun _ score member => ?_, fun validator member set => ?_,
    fun _ => queue _ first holds.exits, fun _ => by rw [consolidations]; omega,
    by rw [roots]; exact holds.roots,
    fun _ => by rw [summaries]; exact holds.summaries (by decide),
    fun _ => by rw [depositChurn]; exact Nat.zero_le _, fun _ => ?_,
    fun _ => consolidationChurn.trans
      ((consolidationChurnCeiling_le_bound budgeted).trans (le_max_right _ _)),
    QueueCapped.of_lt_gloas after (by decide),
    (slashedBalanceSum_eq_of_slashings slashings).trans_le holds.slashed, .of_lt (by decide) _,
    fun gloas => absurd gloas (by decide), fun gloas => absurd gloas (by decide),
    fun electra => (after.pendingPartialWithdrawals electra).bound (by decide),
    fun pq => absurd pq (by decide), fun pq => absurd pq (by decide)⟩
  · rw [scores] at member
    exact holds.scores (by decide) score member
  · obtain ⟨old, oldMember, same⟩ := exits validator member
    rw [← same] at set ⊢
    exact holds.exits old oldMember set
  · refine exitChurn.trans (le_max_of_le_right ?_)
    unfold exitChurnCeiling exitChurnBound
    omega

/-- The upgrade to Fulu keeps the bounds, since it carries what they read. -/
private theorem RunBounded.of_upgradeToFulu {pre : BeaconState preset .pectra}
    {after : BeaconState preset .fusaka} (holds : RunBounded config start budget elapsed pre)
    (effective : effectiveBalanceSum after ≤ effectiveBalanceSum pre)
    (load : registryLoadFactor .fusaka * registryLoad after ≤ start.load)
    (computed : upgradeToFulu config pre = .ok after) :
    RunBounded config start budget elapsed after := by
  simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
  obtain ⟨_, -, rfl⟩ := computed
  exact holds.of_carried (by decide) (Nat.le_of_eq rfl) effective load holds.exits
    (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (by decide) (fun _ _ => rfl)
    (fun gloas => absurd gloas (by decide))

/-- The upgrade to Gloas keeps the bounds, since its onboarding only removes pending deposits. -/
private theorem RunBounded.of_upgradeToGloas {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam} (holds : RunBounded config start budget elapsed pre)
    (effective : effectiveBalanceSum after ≤ effectiveBalanceSum pre)
    (load : registryLoadFactor .glamsterdam * registryLoad after ≤ start.load)
    (computed : upgradeToGloas config checks pre = .ok after) :
    RunBounded config start budget elapsed after := by
  unfold upgradeToGloas at computed
  obtain ⟨root, -, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
  -- The builders are made from the pending deposits, at most one from each.
  have made : (after.builders (by decide)).data.size ≤
      (pre.pendingDeposits (by decide)).data.size := by
    have folding := onboarded
    unfold onboardBuildersFromPendingDeposits at folding
    obtain ⟨⟨folded, kept⟩, foldedOk, done⟩ := bind_ok_iff.mp folding
    cases done
    rw [← Array.foldlM_toList] at foldedOk
    have := foldlM_onboardDeposit_builders foldedOk
    simpa [upgradeFields, toGloasList] using this
  obtain ⟨⟨builders, pending, rfl⟩, funded⟩ := onboardBuildersFromPendingDeposits_spec onboarded
  have empty : builderBalanceSum { upgradeFields config pre root with
      ptcWindow := fun _ => window } (by decide) = 0 := rfl
  have supply : balanceSum pre + pendingAmount (pending (by decide)).data.toList ≤
      balanceSum pre + pendingDepositSum pre := by
    rw [pendingDepositSum_of_electra (by decide)]
    have := Nat.le_trans (Nat.le_add_left _ _) funded
    rw [empty, Nat.zero_add] at this
    exact Nat.add_le_add_left this _
  have counted : (pre.pendingDeposits (by decide)).data.size ≤ start.load := by
    have := holds.load
    unfold registryLoad at this
    simp only [show Fork.pectra ≤ Fork.fusaka from by decide, ↓reduceDIte] at this
    have := Nat.le_mul_of_pos_left _ (one_le_registryLoadFactor Fork.fusaka) |>.trans this
    omega
  exact holds.of_carried (by decide)
    (by rw [pendingDepositSum_of_electra (by decide)]; exact supply) effective load holds.exits
    (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (by decide) (fun _ _ => rfl)
    (fun _ => ⟨by simp [upgradeFields], by
      have := Nat.zero_le (preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD.toNat *
        (pre.latestBlockHeader.slot.toNat + 1))
      have := Nat.zero_le start.builders.toNat
      simp only at made ⊢
      omega⟩)

/-- The exit churn of a state is at most its ceiling:

the sum of the least churn, the effective balances and one increment. -/
private theorem getExitChurnLimit_le {fork : Fork} {state : BeaconState preset fork}
    {churn : Gwei} (computed : getExitChurnLimit config state = .ok churn) :
    churn.toNat ≤ exitChurnCeiling config state := by
  obtain ⟨total, totalOk, -, rfl⟩ := getExitChurnLimit_ok_iff.mp computed
  have totalLe := (getTotalActiveBalance_bounds totalOk).2
  have remainder : ∀ amount : Gwei, amount % preset.EFFECTIVE_BALANCE_INCREMENT ≤ amount :=
    fun amount => Base.Uint64.mod_le _ _
  have share : (total / config.CHURN_LIMIT_QUOTIENT_GLOAS).toNat ≤ total.toNat := by
    rw [UInt64.toNat_div]
    exact Nat.div_le_self _ _
  rw [roundToIncrement, UInt64.toNat_sub_of_le _ _ (remainder _), UInt64.max_def]
  unfold exitChurnCeiling
  split <;> omega

/-- A Heze state with a consolidation entry must meet two conditions:

- each effective balance within the hysteresis multiple of its balance;
- a balance for each validator.

The merge at the upgrade to PQ moves balances to targets.

It sets their effective balances from them, so this bounds the effective balances after it.

Without a consolidation entry the merge changes nothing.

A state outside Heze satisfies it with nothing to check. -/
def MergeRatio (forked : ForkedBeaconState preset) : Prop :=
  ∀ pre : BeaconState preset .hegota, forked = ⟨.hegota, pre⟩ →
    (∃ r ∈ (pre.validatorPqRegistrations (by decide)).data, isConsolidationEntry r = true) →
      EffectiveWithinBalances pre ∧ BalancesMatch pre

/-- An upgrade gives a state that satisfies `MergeRatio`.

Only the upgrade to Heze gives a Heze state, and it has no registration. -/
theorem upgradeNext_mergeRatio {pre : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok next) : MergeRatio next.val := by
  intro state same
  obtain ⟨fork, before⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at computed
  case glamsterdam =>
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    cases same
    rintro ⟨r, member, -⟩
    simp [upgradeHezeFields] at member
  all_goals obtain ⟨_, -, rfl⟩ := computed; cases same

/-- The upgrade to PQ keeps the bounds of a run.

The merge raises no balance sum.

With a consolidation entry, each effective balance afterwards is within a multiple of its balance.

That multiple is the hysteresis multiple.

Without one the merge changes nothing.

An exit that the upgrade sets is at most the upgrade epoch, within the ceiling.

The exit and consolidation queues carry their Heze values, so their bounds carry. -/
private theorem RunBounded.of_upgradeToPq {start : RunStart} {budget elapsed : Nat}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (holds : RunBounded config start budget elapsed pre)
    (covered : ∀ {f : Fork} (s : BeaconState preset f),
      (effectiveBalanceSum s ≤ start.effective ∨
        effectiveBalanceSum s *
            (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
          (start.supply + elapsed * preset.epochIssuanceBeforeAltair budget) *
            preset.HYSTERESIS_QUOTIENT.toNat) →
      effectiveBalanceSum s ≤ budget)
    (first : (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      start.ceilingAt preset budget elapsed)
    (load : registryLoadFactor .pq * registryLoad post ≤ start.load)
    (ratio : MergeRatio (⟨.hegota, pre⟩ : ForkedBeaconState preset))
    (ok : upgradeToPq config pre = .ok post) :
    RunBounded config start budget elapsed post := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
  -- The filter of the upgrade keeps every field but the registrations.
  have epochEq : (getCurrentEpoch (removeUnfinalizedPqRegistrations pre)).toNat =
      (getCurrentEpoch pre).toNat := rfl
  have balanceEq : balanceSum (removeUnfinalizedPqRegistrations pre) = balanceSum pre := rfl
  obtain ⟨size, reads, balances⟩ := upgradeToPq_reads ok merge
  obtain ⟨pending, scores, roots, summaries, deposit, consolidationChurn, consolidations,
    queueSize, slashings⟩ := upgradeToPq_carried ok
  have positions := mergeConsolidationRegistrations_positions merge
  have pendingSum : pendingDepositSum post ≤ pendingDepositSum pre := by
    rw [pendingDepositSum_of_electra (fork := Fork.pq) (by decide),
      pendingDepositSum_of_electra (fork := Fork.hegota) (by decide)]
    exact pending
  have postBalances : balanceSum post = balanceSum merged := by
    unfold balanceSum
    rw [balances]
  have supplied := holds.supply
  -- The merge raises no balance sum, and keeps the effective balances within the bound.
  obtain ⟨balanceLe, effective⟩ : balanceSum post ≤ balanceSum pre ∧
      (effectiveBalanceSum post ≤ start.effective ∨
        effectiveBalanceSum post *
            (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
          (start.supply + elapsed * preset.epochIssuanceBeforeAltair budget) *
            preset.HYSTERESIS_QUOTIENT.toNat) := by
    by_cases entry : ∃ r ∈ ((removeUnfinalizedPqRegistrations pre).validatorPqRegistrations
        (by decide)).data, isConsolidationEntry r = true
    · obtain ⟨r, member, flag⟩ := entry
      obtain ⟨within, matched⟩ := ratio pre rfl ⟨r, (Array.mem_filter.mp member).1, flag⟩
      obtain ⟨mergedWithin, mergedLe⟩ := mergeConsolidationRegistrations_within merge
      replace mergedWithin := mergedWithin within
      have postWithin : EffectiveWithinBalances post := fun i => by
        rw [reads i, balances]
        exact mergedWithin i
      have postMatched : BalancesMatch post := by
        unfold BalancesMatch at matched ⊢
        rw [balances, size, positions.2.1, positions.1, matched]
      have bound := postWithin.effectiveBalanceSum_le postMatched
      refine ⟨postBalances ▸ mergedLe, .inr (bound.trans (Nat.mul_le_mul_right _ ?_))⟩
      rw [postBalances]
      omega
    · -- Without a consolidation entry the pass moves no balance and raises no effective balance.
      have keys : ∀ r ∈ ((removeUnfinalizedPqRegistrations pre).validatorPqRegistrations
          (by decide)).data, isConsolidationEntry r = false := fun r member => by
        cases flag : isConsolidationEntry r
        · rfl
        · exact absurd ⟨r, member, flag⟩ entry
      have lower := mergeConsolidationRegistrations_effective_le merge keys
      exact ⟨postBalances ▸ (mergeConsolidationRegistrations_within merge).2,
        holds.effective_of_le ((effectiveBalanceSum_eq_of_reads size reads).le.trans lower)⟩
  have budgeted := covered post effective
  have lists := upgradeToPq_lists ok
  obtain ⟨exitChurn, earliest, -, -⟩ := upgradeToPq_departureQueues ok
  refine ⟨?_, effective, load, fun _ score member => ?_, ?_, fun _ => ?_, fun _ => ?_, ?_,
    fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, ?_,
    upgradeToPq_coreEntryWithin ok,
    -- The upgrade adds at most twice `SLOTS_PER_EPOCH` builder pending withdrawals.
    fun _ => by
      have bound := holds.builderWithdrawals (by decide)
      have grown := lists.2.2.1
      rw [lists.1]
      simp only [show Fork.pq ≤ Fork.pq from Nat.le_refl _, show ¬ Fork.pq ≤ Fork.hegota from
        by decide, ↓reduceIte] at bound ⊢
      omega,
    fun _ => by rw [lists.2.1, lists.1]; exact holds.builders (by decide),
    fun _ => by rw [lists.2.2.2.1]; exact holds.partialWithdrawals (by decide),
    fun _ => by rw [lists.2.2.2.2.1]; exact Nat.zero_le _,
    fun _ => by rw [lists.2.2.2.2.2]; exact Nat.zero_le _⟩
  · omega
  · rw [scores] at member
    exact holds.scores (by decide) score member
  -- An exit is its old one, the current epoch from the merge, or at most the current epoch.
  · intro w member set
    obtain ⟨i, found⟩ := Array.mem_iff_getElem?.mp member
    obtain ⟨v, mergedFound, -, -, -, -, same⟩ := upgradeToPq_validator_bounds ok merge found
    rcases same with same | low
    · rw [same] at set ⊢
      have inside : i < pre.validators.data.size := by
        rw [← positions.1]
        exact (Array.getElem?_eq_some_iff.mp mergedFound).1
      obtain ⟨u, keep, kept⟩ := positions.2.2 i _ (Array.getElem?_eq_getElem inside)
      rw [mergedFound, Option.some.injEq] at keep
      subst keep
      rcases kept.2.2.2.2.2.1 with ⟨exit, -⟩ | ⟨exit, -⟩
      · rw [exit] at set ⊢
        exact holds.exits _ (Array.getElem_mem inside) set
      · rw [exit]
        omega
    · omega
  · rw [earliest]
    exact holds.queue (by decide)
  · have := holds.consolidations (by decide)
    rw [consolidations]
    exact this
  · rw [roots]
    exact holds.roots
  · rw [summaries]
    exact holds.summaries (by decide)
  · rw [deposit]
    exact holds.depositChurn (by decide)
  · rw [exitChurn]
    exact holds.exitChurn (by decide)
  · rw [consolidationChurn]
    exact holds.consolidationChurn (by decide)
  · rw [queueSize]
    exact holds.consolidationQueue (by decide)
  · exact (slashedBalanceSum_eq_of_slashings slashings).trans_le holds.slashed

/-- An upgrade keeps the bounds of a run, with the same number of epochs.

The budget must cover the sum of the effective balances.

The current epoch plus one plus the seed lookahead must be at most the exit ceiling.

The upgrade to Electra needs both, to bound the exit churn and the end of the exit queue. -/
theorem RunBounded.of_upgradeNext {start : RunStart} {budget elapsed : Nat}
    {pre : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : RunBounded config start budget elapsed pre.state)
    -- The budget covers each sum of effective balances within the bound of a run.
    (covered : ∀ {f : Fork} (s : BeaconState preset f),
      (effectiveBalanceSum s ≤ start.effective ∨
        effectiveBalanceSum s *
            (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
          (start.supply + elapsed * preset.epochIssuanceBeforeAltair budget) *
            preset.HYSTERESIS_QUOTIENT.toNat) →
      effectiveBalanceSum s ≤ budget)
    (first : (getCurrentEpoch pre.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      start.ceilingAt preset budget elapsed)
    -- A Heze state with a consolidation entry has its effective balances within its balances.
    (ratio : MergeRatio pre)
    (computed : upgradeNext config checks pre = .ok next) :
    RunBounded config start budget elapsed next.val.state := by
  have budgeted := covered pre.state holds.effective
  have effective := fun notHeze : pre.fork ≠ .hegota =>
    upgradeNext_effectiveBalanceSum_le notHeze computed
  have load := (upgradeNext_weightedRegistryLoad_le computed).trans holds.load
  obtain ⟨fork, state⟩ := pre
  cases fork
  -- The upgrade to Altair starts the inactivity scores at zero.
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact holds.of_upgradeToAltair (effective (by dsimp only; decide)) load upgraded
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact holds.of_carryFields _ (by dsimp only; decide) (by dsimp only; decide) load
  -- The upgrade to Electra moves balances to pending deposits, and zeroes some effective balances.
  --
  -- So the supply stays.
  --
  -- The sum of the effective balances can only fall.
  --
  -- The upgrade opens the exit queue one past the latest exit and the first activation epoch.
  --
  -- The exit ceiling allows that when it covers the first activation epoch.
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact holds.of_upgradeToElectra budgeted first (effective (by dsimp only; decide)) load upgraded
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact holds.of_upgradeToFulu (effective (by dsimp only; decide)) load upgraded
  -- The upgrade to Gloas can only remove pending deposits, when it funds builders from them.
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact holds.of_upgradeToGloas (effective (by dsimp only; decide)) load upgraded
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact holds.of_carried (by dsimp only; decide) (Nat.le_of_eq rfl) (effective (by dsimp only; decide)) load holds.exits
      (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (by dsimp only; decide)
      (fun _ _ => rfl) (fun gloas => by
        simp only [upgradeHezeFields]
        have bound := holds.builderWithdrawals (Nat.le_refl _)
        simp only [show ¬ Fork.pq ≤ Fork.glamsterdam from by decide, ↓reduceIte,
          Nat.add_zero] at bound
        exact ⟨bound,
          holds.builders (Nat.le_refl _)⟩)
  -- The merge moves balances and caps effective balances; the exit queue carries over.
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact holds.of_upgradeToPq covered first load ratio upgraded
  all_goals simp only [upgradeNext] at computed; cases computed

/-- The upgrades due at a slot keep the bounds of a run, with the same number of epochs.

The conditions are those of one upgrade, on the state before the upgrades.

Each upgrade keeps the slot, and gives a state that satisfies `MergeRatio`. -/
theorem RunBounded.of_processUpgrades {start : RunStart} {budget elapsed : Nat}
    {forked after : ForkedBeaconState preset}
    (holds : RunBounded config start budget elapsed forked.state)
    (covered : ∀ {f : Fork} (s : BeaconState preset f),
      (effectiveBalanceSum s ≤ start.effective ∨
        effectiveBalanceSum s *
            (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
          (start.supply + elapsed * preset.epochIssuanceBeforeAltair budget) *
            preset.HYSTERESIS_QUOTIENT.toNat) →
      effectiveBalanceSum s ≤ budget)
    (first : (getCurrentEpoch forked.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      start.ceilingAt preset budget elapsed)
    (ratio : MergeRatio forked)
    (computed : processUpgrades config checks forked = .ok after) :
    RunBounded config start budget elapsed after.state := by
  refine (processUpgrades_induction
    (property := fun state => RunBounded config start budget elapsed state.state ∧
      MergeRatio state ∧ state.state.slot = forked.state.slot)
    (fun {pre _} ⟨bounded, held, slot⟩ stepOk => ⟨?_, upgradeNext_mergeRatio stepOk,
      (upgradeFrame_upgradeNext stepOk).slot.trans slot⟩)
    ⟨holds, ratio, rfl⟩ computed).1
  have epoch : getCurrentEpoch pre.state = getCurrentEpoch forked.state := by
    unfold getCurrentEpoch
    rw [slot]
  exact bounded.of_upgradeNext covered (by rw [epoch]; exact first) held stepOk

/-- An upgrade does not raise the balances plus the pending deposits, and keeps the slashings. -/
theorem upgradeNext_supply_le {pre : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok next) :
    balanceSum next.val.state + pendingDepositSum next.val.state ≤
        balanceSum pre.state + pendingDepositSum pre.state ∧
      slashedBalanceSum next.val.state = slashedBalanceSum pre.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  -- The upgrade to Altair carries the balances and the slashings, with no pending deposit.
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨-, balances, -⟩ := upgradeToAltair_spec upgraded
    obtain ⟨middle, folded, committee, shape⟩ := upgradeToAltair_ok upgraded
    obtain ⟨participation, rfl, -⟩ := foldlM_translateAttestation folded
    refine ⟨?_, slashedBalanceSum_eq_of_slashings (by subst shape; rfl)⟩
    rw [balanceSum_eq_of_data balances,
      pendingDepositSum_of_lt (show Fork.altair < .pectra by decide),
      pendingDepositSum_of_lt (show Fork.phase0 < .pectra by decide)]
  case altair =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    refine ⟨?_, slashedBalanceSum_eq_of_slashings rfl⟩
    rw [pendingDepositSum_of_lt (show Fork.bellatrix < .pectra by decide),
      pendingDepositSum_of_lt (show Fork.altair < .pectra by decide)]
    exact Nat.add_le_add_right (Nat.le_of_eq (balanceSum_eq_of_data rfl)) 0
  case bellatrix =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    refine ⟨?_, slashedBalanceSum_eq_of_slashings rfl⟩
    rw [pendingDepositSum_of_lt (show Fork.shapella < .pectra by decide),
      pendingDepositSum_of_lt (show Fork.bellatrix < .pectra by decide)]
    exact Nat.add_le_add_right (Nat.le_of_eq (balanceSum_eq_of_data rfl)) 0
  case shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    refine ⟨?_, slashedBalanceSum_eq_of_slashings rfl⟩
    rw [pendingDepositSum_of_lt (show Fork.dencun < .pectra by decide),
      pendingDepositSum_of_lt (show Fork.shapella < .pectra by decide)]
    exact Nat.add_le_add_right (Nat.le_of_eq (balanceSum_eq_of_data rfl)) 0
  -- The upgrade to Electra moves balances to pending deposits, so the supply stays.
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨supply, -, -, -, -, -, -, -, -, -, slashings⟩ := upgradeToElectra_bounds upgraded
    exact ⟨supply, slashedBalanceSum_eq_of_slashings slashings⟩
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, -, rfl⟩ := upgraded
    exact ⟨Nat.le_of_eq rfl, rfl⟩
  -- The upgrade to Gloas can only remove pending deposits, when it funds builders from them.
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    unfold upgradeToGloas at upgraded
    obtain ⟨root, -, rest⟩ := bind_ok_iff.mp upgraded
    obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨builders, pending, rfl⟩, funded⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    have empty : builderBalanceSum { upgradeFields config state root with
        ptcWindow := fun _ => window } (by decide) = 0 := rfl
    refine ⟨?_, rfl⟩
    rw [pendingDepositSum_of_electra (show Fork.pectra ≤ .glamsterdam by decide),
      pendingDepositSum_of_electra (show Fork.pectra ≤ .fusaka by decide)]
    have := Nat.le_trans (Nat.le_add_left _ _) funded
    rw [empty, Nat.zero_add] at this
    exact Nat.add_le_add_left this _
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact ⟨Nat.le_of_eq rfl, rfl⟩
  -- The merge before the upgrade to PQ raises no balance sum, and the upgrade carries the rest.
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged upgraded
    obtain ⟨-, -, balances⟩ := upgradeToPq_reads upgraded merge
    obtain ⟨pending, -, -, -, -, -, -, -, slashings⟩ := upgradeToPq_carried upgraded
    have lowered := (mergeConsolidationRegistrations_within merge).2
    -- The filter of the upgrade keeps the balances.
    have balanceEq : balanceSum (removeUnfinalizedPqRegistrations state) = balanceSum state := rfl
    refine ⟨?_, slashedBalanceSum_eq_of_slashings slashings⟩
    dsimp only
    rw [balanceSum_eq_of_data balances, pendingDepositSum_of_electra (fork := Fork.pq) (by decide),
      pendingDepositSum_of_electra (fork := Fork.hegota) (by decide)]
    omega
  all_goals simp only [upgradeNext] at computed; cases computed

/-- The upgrades due at a slot do not raise the balances plus the pending deposits.

They keep the slashed balances. -/
theorem processUpgrades_supply_le {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    balanceSum after.state + pendingDepositSum after.state ≤
        balanceSum forked.state + pendingDepositSum forked.state ∧
      slashedBalanceSum after.state = slashedBalanceSum forked.state :=
  processUpgrades_induction
    (property := fun state => balanceSum state.state + pendingDepositSum state.state ≤
        balanceSum forked.state + pendingDepositSum forked.state ∧
      slashedBalanceSum state.state = slashedBalanceSum forked.state)
    (fun ⟨supplied, slashed⟩ stepOk =>
      ⟨(upgradeNext_supply_le stepOk).1.trans supplied,
        (upgradeNext_supply_le stepOk).2.trans slashed⟩)
    ⟨Nat.le_refl _, rfl⟩ computed

end EthLib.Consensus
