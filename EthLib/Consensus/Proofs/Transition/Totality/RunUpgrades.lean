module

public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadUpgrades
public import EthLib.Consensus.Proofs.Transition.Totality.RunBounds
import Batteries.Data.UInt
import EthLib.Base.Proofs.FilterM
import EthLib.Base.Proofs.Toolchain.ListControl
import EthLib.Consensus.Proofs.Transition.IzarConsolidations
import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance
import EthLib.Consensus.Proofs.Transition.IzarValidators
import EthLib.Consensus.Proofs.Transition.LegacyValidatorExits
import EthLib.Consensus.Proofs.Transition.PendingConsolidations
import EthLib.Consensus.Proofs.Transition.UpgradePq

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

private theorem length_le_of_filterAuxM_ok {α ε : Type} {f : α → Except ε Bool} :
    ∀ {l kept out : List α}, List.filterAuxM f l kept = .ok out →
      out.length ≤ l.length + kept.length
  | [], kept, out, ok => by
    simp only [Toolchain.List.filterAuxM_nil, pure, Except.pure, Except.ok.injEq] at ok
    simp [← ok]
  | x :: l, kept, out, ok => by
    simp only [Toolchain.List.filterAuxM_cons, bind_ok_iff] at ok
    obtain ⟨keep, -, ok⟩ := ok
    have := length_le_of_filterAuxM_ok ok
    cases keep <;> simp only [Bool.cond_true, Bool.cond_false, List.length_cons] at this ⊢ <;> omega

/-- A filter that a computation runs does not lengthen an array. -/
private theorem size_le_of_filterM_ok {α ε : Type} {f : α → Except ε Bool} {xs ys : Array α}
    (ok : xs.filterM f = .ok ys) : ys.size ≤ xs.size := by
  rw [← Array.toArray_toList (xs := xs), List.filterM_toArray] at ok
  obtain ⟨out, filtered, rfl⟩ := map_ok_iff.mp ok
  simp only [Toolchain.List.filterM_eq, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at filtered
  obtain ⟨reversed, filtered, rfl⟩ := filtered
  simpa using length_le_of_filterAuxM_ok filtered

/-- The consolidations of the upgrade to Izar move balance between validators and add none. -/
private theorem processConsolidations_balances {pre : BeaconState preset .hegota} {epoch : Epoch}
    {party : BeaconState preset .pq → ValidatorIndex → Except AccessorError ConsolidationParty}
    {cap : BeaconState preset .pq → ValidatorIndex → Except AccessorError Gwei}
    {s t : BeaconState preset .pq} (ok : processConsolidations pre epoch party cap s = .ok t) :
    t = { s with balances := t.balances } ∧ t.balances.data.size = s.balances.data.size ∧
      balanceSum t = balanceSum s := by
  unfold processConsolidations at ok
  obtain ⟨_, -, fold⟩ := bind_ok_iff.mp ok
  unfold processConsolidationsWith at fold
  refine foldlM_ok_invariant (fun a : BeaconState preset .pq =>
    a = { s with balances := a.balances } ∧ a.balances.data.size = s.balances.data.size ∧
      balanceSum a = balanceSum s) ?_ ⟨rfl, rfl, rfl⟩ fold
  rintro a ⟨source, target⟩ b ⟨same, size, sum⟩ step
  have swap : ∀ bs, { a with balances := bs } = { s with balances := bs } := by
    intro bs
    rw [same]
  simp only [bind_ok_iff] at step
  obtain ⟨_, -, _, -, applied⟩ := step
  split at applied
  · unfold applyConsolidation at applied
    obtain ⟨_, -, applied⟩ := bind_ok_iff.mp applied
    obtain ⟨_, -, applied⟩ := bind_ok_iff.mp applied
    obtain ⟨held, read, applied⟩ := bind_ok_iff.mp applied
    obtain ⟨locked, -, applied⟩ := bind_ok_iff.mp applied
    obtain ⟨lowered, down, up⟩ := bind_ok_iff.mp applied
    -- What moves is at most the balance of the source.
    have fell := balanceSum_decreaseBalance read (by
      have low : (Uint64.saturatingSub held locked).toNat ≤ held.toNat := by
        rw [Uint64.toNat_saturatingSub]
        exact Nat.sub_le _ _
      rw [UInt64.le_iff_toNat_le, UInt64.min_def]
      split
      · rename_i le
        exact (UInt64.le_iff_toNat_le.mp le).trans low
      · exact low) down
    have rose := balanceSum_increaseBalance up
    have total : balanceSum b = balanceSum s := by omega
    clear fell rose
    obtain ⟨_, set⟩ := decreaseBalance_ok down
    obtain ⟨_, rfl⟩ := setBalance_eq_ok set
    obtain ⟨_, set⟩ := increaseBalance_ok up
    obtain ⟨_, rfl⟩ := setBalance_eq_ok set
    exact ⟨swap _, by simp [BeaconState.putBalance, size], total⟩
  · cases applied
    exact ⟨same, size, sum⟩

/-- The deposits that the upgrade to Izar keeps have at most the amounts it reads. -/
private theorem izarDeposits_le {pre : BeaconState preset .hegota} {validators : Array Validator}
    {kept : Array PendingDeposit} (ok : IzarUpgrade.deposits pre validators = .ok kept) :
    pendingAmount kept.toList ≤ pendingAmount (pre.pendingDeposits (by decide)).data.toList := by
  unfold IzarUpgrade.deposits at ok
  dsimp only at ok
  rw [← Array.toArray_toList (xs := (pre.pendingDeposits (by decide)).data),
    List.filterMapM_toArray] at ok
  obtain ⟨out, mapped, rfl⟩ := map_ok_iff.mp ok
  suffices ∀ {f : PendingDeposit → Except TransitionError (Option PendingDeposit)}
      {l out : List PendingDeposit},
      (∀ d y, f d = .ok (some y) → y.amount = d.amount) → l.filterMapM f = .ok out →
      pendingAmount out ≤ pendingAmount l by
    refine this ?_ mapped
    intro d y step
    split at step
    · split at step <;> cases step
      rfl
    · split at step
      · cases step
        rfl
      · cases step
  intro f l
  induction l with
  | nil =>
    intro out _ mapped
    simp only [List.filterMapM_nil, pure, Except.pure, Except.ok.injEq] at mapped
    simp [← mapped]
  | cons d l ih =>
    intro out same mapped
    rw [List.filterMapM_cons, bind_ok_iff] at mapped
    obtain ⟨image, first, mapped⟩ := mapped
    cases image with
    | none =>
      have := ih same mapped
      simp only [pendingAmount, List.map_cons, List.sum_cons] at this ⊢
      omega
    | some z =>
      simp only at mapped
      rw [bind_ok_iff] at mapped
      obtain ⟨tail, tailOk, mapped⟩ := mapped
      simp only [pure, Except.pure, Except.ok.injEq] at mapped
      subst mapped
      have := ih same tailOk
      have amount := same d z first
      simp only [pendingAmount, List.map_cons, List.sum_cons, amount]
        at this ⊢
      omega

/-- A loop whose steps each append at most one entry appends at most one for each step. -/
private theorem size_le_of_forIn'_ok {α β ε : Type} :
    ∀ {xs : List Nat} {f : (a : Nat) → a ∈ xs → Array α × β → Except ε (ForInStep (Array α × β))}
      {init out : Array α × β},
      (∀ a member s r, f a member s = .ok r →
        ∃ s', r = .yield s' ∧ s'.1.size ≤ s.1.size + 1) →
      forIn' xs init f = .ok out → out.1.size ≤ init.1.size + xs.length
  | [], _, _, _, _, ok => by
    simp only [List.forIn'_nil, pure, Except.pure, Except.ok.injEq] at ok
    simp [ok]
  | x :: xs, f, init, out, step, ok => by
    rw [List.forIn'_cons, bind_ok_iff] at ok
    obtain ⟨_, first, rest⟩ := ok
    obtain ⟨s, rfl, grown⟩ := step x _ init _ first
    have := size_le_of_forIn'_ok (fun a member => step a (List.mem_cons_of_mem _ member)) rest
    simp only [List.length_cons]
    omega

/-- The upgrade to Izar keeps the number of builders.

It adds at most one builder pending withdrawal for each payment of the last two epochs. -/
private theorem buildersAndPayments_sizes {pre : BeaconState preset .hegota} {bs ps ws}
    (ok : IzarUpgrade.buildersAndPayments pre = .ok (bs, ps, ws)) :
    bs.data.size = (pre.builders (by decide)).data.size ∧
      ws.data.size ≤ (pre.builderPendingWithdrawals (by decide)).data.size +
        2 * preset.SLOTS_PER_EPOCH.toNat := by
  unfold IzarUpgrade.buildersAndPayments at ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨payments, withdrawals⟩, looped, result⟩ := bind_ok_iff.mp ok
  simp only [pure, Except.pure, Except.ok.injEq] at result
  cases result
  refine ⟨by simp only [Array.size_map], ?_⟩
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range'] at looped
  have grown := size_le_of_forIn'_ok (fun a member s r step => ?_) looped
  · simpa [Std.Legacy.Range.size] using grown
  dsimp only at step
  split at step
  · obtain ⟨_, -, step⟩ := bind_ok_iff.mp step
    split at step
    · split at step <;> cases step
      · exact ⟨_, rfl, by simp⟩
      · exact ⟨_, rfl, Nat.le_succ _⟩
    · cases step
      exact ⟨_, rfl, Nat.le_succ _⟩
  · cases step
    exact ⟨_, rfl, Nat.le_succ _⟩

/-- An exit that the upgrade to Izar sets is at most the upgrade epoch.

The registry keeps its length, and each effective balance is the old one. -/
private theorem izarExits_fields {pre : BeaconState preset .hegota} {vs : Array IzarValidator}
    {threshold : Validator → ValidatorPQRegistration → Gwei}
    {epoch delay : Epoch} {out : Array Validator}
    (converted : upgradeValidatorsToIzar LegacyKeccak.computeLegacyXmssPubkey
      LegacyKeccak.computeLegacyVrfRoot threshold pre = .ok vs)
    (exits : initiateLegacyValidatorExits IzarUpgrade.legacy epoch delay pre.validators.data
      (vs.map IzarUpgrade.record) = .ok out) :
    out.size = pre.validators.data.size ∧
      ∀ v ∈ out, ∃ old ∈ pre.validators.data, v.effectiveBalance = old.effectiveBalance ∧
        (v.exitEpoch = old.exitEpoch ∨ v.exitEpoch ≤ epoch) := by
  unfold initiateLegacyValidatorExits at exits
  obtain ⟨_, -, written⟩ := bind_ok_iff.mp exits
  obtain ⟨size, each⟩ := legacyValidatorExitsWith_ok_iff.mp written
  have sizes : out.size = pre.validators.data.size := by
    rw [size, Array.size_map, upgradeValidatorsToIzar_size converted]
  refine ⟨sizes, fun v member => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem member
  have ho : i < pre.validators.data.size := by omega
  have hv : i < vs.size := by rw [upgradeValidatorsToIzar_size converted]; exact ho
  obtain ⟨old, found, keep, change⟩ := each i (by omega)
  rw [Array.getElem?_eq_getElem ho, Option.some.injEq] at found
  subst old
  obtain ⟨-, -, balance, -, -, -, exit, -⟩ := upgradeValidatorsToIzar_fields converted
    (Array.getElem?_eq_getElem ho) (Array.getElem?_eq_getElem hv)
  refine ⟨_, Array.getElem_mem ho, ?_⟩
  cases h : IzarUpgrade.legacy pre.validators.data[i] (vs.map IzarUpgrade.record)[i] with
  | false =>
    rw [keep h, Array.getElem_map]
    exact ⟨balance, .inl exit⟩
  | true =>
    rw [change h, Array.getElem_map]
    unfold legacyValidatorExit
    split
    · exact ⟨balance, .inl exit⟩
    split
    · exact ⟨balance, .inl exit⟩
    split
    · exact ⟨balance, .inr (UInt64.le_refl _)⟩
    · refine ⟨balance, .inr ?_⟩
      dsimp only
      rw [UInt64.min_def]
      split
      · assumption
      · exact UInt64.le_refl _

/-- What the direct upgrade from Heze to Izar does to the fields that the bounds of a run read. -/
structure IzarUpgradeCarried (pre : BeaconState preset .hegota) (post : BeaconState preset .pq) :
    Prop where
  /-- The consolidations move balance and add none. -/
  balances : balanceSum post = balanceSum pre
  /-- The pending deposits keep at most their amounts. -/
  deposits : pendingDepositSum post ≤ pendingDepositSum pre
  -- One update sets the effective balances, at Izar's larger cap, so their sum can rise.
  /-- The effective balances are within the hysteresis multiple of the balances. -/
  effective : BalancesMatch pre → EffectiveBalancesAligned pre →
    effectiveBalanceSum post *
        (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
      balanceSum post * preset.HYSTERESIS_QUOTIENT.toNat
  /-- An exit is an old one, or at most the upgrade epoch. -/
  exits : ∀ v ∈ post.validators.data, (∃ old ∈ pre.validators.data, v.exitEpoch = old.exitEpoch) ∨
    v.exitEpoch ≤ getCurrentEpoch pre
  /-- The queue of consolidations is empty. -/
  consolidations : (post.pendingConsolidations (by decide)).data.size = 0
  /-- The pending partial withdrawals do not grow in number. -/
  partials : (post.pendingPartialWithdrawals (by decide)).data.size ≤
    (pre.pendingPartialWithdrawals (by decide)).data.size
  /-- The builders keep their number. -/
  builders : (post.builders (by decide)).data.size = (pre.builders (by decide)).data.size
  /-- Each payment of the last two epochs adds at most one builder pending withdrawal. -/
  withdrawals : (post.builderPendingWithdrawals (by decide)).data.size ≤
    (pre.builderPendingWithdrawals (by decide)).data.size + 2 * preset.SLOTS_PER_EPOCH.toNat
  /-- The core entry budget starts at zero. -/
  coreEntry : post.coreEntryBalance (by decide) = 0
  -- The upgrade carries the other fields.
  scores : (post.inactivityScores (by decide)).data = (pre.inactivityScores (by decide)).data
  roots : post.historicalRoots = pre.historicalRoots
  summaries : post.historicalSummaries (by decide) = pre.historicalSummaries (by decide)
  slashings : post.slashings = pre.slashings
  header : post.latestBlockHeader = pre.latestBlockHeader
  depositChurn : post.depositBalanceToConsume (by decide) = pre.depositBalanceToConsume (by decide)
  exitChurn : post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide)
  consolidationChurn : post.consolidationBalanceToConsume (by decide) =
    pre.consolidationBalanceToConsume (by decide)
  exitQueue : post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide)
  consolidationQueue : post.earliestConsolidationEpoch (by decide) =
    pre.earliestConsolidationEpoch (by decide)

/-- A successful direct upgrade from Heze to Izar keeps what the bounds of a run read. -/
theorem IzarUpgradeCarried.of_ok {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToIzar1880 config pre = .ok post) : IzarUpgradeCarried pre post := by
  unfold upgradeToIzar1880 at ok
  obtain ⟨epoch, epochOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨vs, converted, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨builders, payments, withdrawals⟩, paid, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨start, built, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨moved, transfers, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨pending, depositsOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨partials, filtered, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨out, exits, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨updated, balances, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨sets, drawn, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, result⟩ := bind_ok_iff.mp ok
  cases result
  -- The epoch that the upgrade computes is the current one.
  have epochIs : epoch = getCurrentEpoch pre := by
    unfold Uint64.divChecked at epochOk
    split at epochOk
    · cases epochOk
    · cases epochOk
      rfl
  subst epochIs
  obtain ⟨movedFrame, count, total⟩ := processConsolidations_balances (mapError_ok_iff.mp transfers)
  have finalFields := processEffectiveBalanceUpdates_frame balances
  have drawnFrame := upgradeAttestingSets_frame (mapError_ok_iff.mp drawn)
  unfold IzarUpgrade.initial at built
  dsimp only at built
  split at built
  case isFalse => contradiction
  cases built
  have registry : moved.validators.data = vs.map IzarUpgrade.record := by
    rw [movedFrame]
    rfl
  replace exits := mapError_ok_iff.mp exits
  rw [registry] at exits
  obtain ⟨size, each⟩ := izarExits_fields converted exits
  have finalSize := (sameSizes_processEffectiveBalanceUpdates balances).1.trans size
  have amounts := izarDeposits_le depositsOk
  obtain ⟨builderSize, withdrawalSize⟩ := buildersAndPayments_sizes paid
  have finalBalances : balanceSum updated = balanceSum pre := by
    rw [finalFields]
    exact total
  -- The registry before the last update keeps each old effective balance, so it stays aligned.
  have ratio : BalancesMatch pre → EffectiveBalancesAligned pre → _ := fun matched aligned =>
    processEffectiveBalanceUpdates_effectiveBalanceSum_le (by
      unfold BalancesMatch at matched ⊢
      change moved.balances.data.size = out.size
      rw [count, size]
      exact matched) (by
      intro v member
      obtain ⟨old, inside, same, -⟩ := each v member
      rw [same]
      exact aligned old inside) balances
  have dates : ∀ v ∈ updated.validators.data,
      (∃ old ∈ pre.validators.data, v.exitEpoch = old.exitEpoch) ∨
        v.exitEpoch ≤ getCurrentEpoch pre := by
    intro v member
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem member
    have ho : i < out.size := by rw [size, ← finalSize]; exact hi
    obtain ⟨_, r, _, _, -, found, -⟩ :=
      (IzarEffectiveBalance.processEffectiveBalanceUpdates_ok balances).2 i out[i]
        (Array.getElem?_eq_getElem ho)
    rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at found
    rw [found]
    obtain ⟨old, inside, -, same | early⟩ := each _ (Array.getElem_mem ho)
    · exact .inl ⟨old, inside, same⟩
    · exact .inr early
  have queued : pendingDepositSum updated ≤ pendingDepositSum pre := by
    rw [pendingDepositSum_of_electra (fork := Fork.pq) (by decide),
      pendingDepositSum_of_electra (fork := Fork.hegota) (by decide), finalFields]
    exact amounts
  -- After the last update, only the attesting sets, the payments and the two lookaheads change.
  refine {
    balances := ?_, deposits := ?_, effective := ?_, exits := ?_, consolidations := ?_
    partials := ?_, builders := ?_, withdrawals := ?_, coreEntry := ?_, scores := ?_
    roots := ?_, summaries := ?_, slashings := ?_, header := ?_, depositChurn := ?_
    exitChurn := ?_, consolidationChurn := ?_, exitQueue := ?_, consolidationQueue := ?_ }
  case refine_1 => rw [drawnFrame]; exact finalBalances
  case refine_2 => rw [drawnFrame]; exact queued
  case refine_3 => rw [drawnFrame]; exact ratio
  case refine_4 => rw [drawnFrame]; exact dates
  case refine_6 => rw [drawnFrame, finalFields]; exact size_le_of_filterM_ok filtered
  case refine_7 => rw [drawnFrame, finalFields, movedFrame]; exact builderSize
  case refine_8 => rw [drawnFrame]; exact withdrawalSize
  case refine_5 => rw [drawnFrame, finalFields, movedFrame]; rfl
  case refine_10 => rw [drawnFrame, finalFields, movedFrame]; rfl
  all_goals rw [drawnFrame, finalFields, movedFrame]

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

/-- An upgrade other than the one to Izar never raises the sum of the effective balances.

The upgrade to Izar updates them at a larger cap, so it can. -/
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
    fun electra => absurd electra notElectra⟩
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
    (slashings : after.slashings = state.slashings) (before : post < .izar)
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
  have notPq : ¬ Fork.izar ≤ post := Nat.not_le_of_lt before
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
    (slashedBalanceSum_eq_of_slashings slashings).trans_le holds.slashed,
    .of_lt (Nat.lt_trans before (by decide)) _,
    fun gloas => by simpa [notPq] using (lists gloas).1, fun gloas => (lists gloas).2,
    fun later => by rw [partials later electra]; exact holds.partialWithdrawals electra⟩
  rw [scores later altair] at member
  exact holds.scores altair score member

/-- A Heze state with other fork versions keeps the bounds of a run. -/
theorem RunBounded.withVersions {state : BeaconState preset .hegota} (versions : ForkVersions)
    (holds : RunBounded config start budget elapsed state) :
    RunBounded config start budget elapsed { state with forkVersions := versions } :=
  holds.of_carried (by decide) (Nat.le_of_eq rfl) (Nat.le_of_eq rfl) holds.load holds.exits
    (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (by decide)
    (fun _ _ => rfl) (fun _ => by
      have bound := holds.builderWithdrawals (show Fork.glamsterdam ≤ .hegota by decide)
      simp only [show ¬ Fork.izar ≤ Fork.hegota from by decide, ↓reduceIte, Nat.add_zero] at bound
      exact ⟨bound, holds.builders (show Fork.glamsterdam ≤ .hegota by decide)⟩)

/-- A Heze state keeps the bounds of a run when it does with other fork versions. -/
theorem RunBounded.ofVersions {state : BeaconState preset .hegota} {versions : ForkVersions}
    (holds : RunBounded config start budget elapsed { state with forkVersions := versions }) :
    RunBounded config start budget elapsed state :=
  holds.of_carried (by decide) (Nat.le_of_eq rfl) (Nat.le_of_eq rfl) holds.load holds.exits
    (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (by decide)
    (fun _ _ => rfl) (fun _ => by
      have bound := holds.builderWithdrawals (show Fork.glamsterdam ≤ .hegota by decide)
      simp only [show ¬ Fork.izar ≤ Fork.hegota from by decide, ↓reduceIte, Nat.add_zero] at bound
      exact ⟨bound, holds.builders (show Fork.glamsterdam ≤ .hegota by decide)⟩)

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
    fun electra => (after.pendingPartialWithdrawals electra).bound (by decide)⟩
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

/-- The upgrade to Izar keeps the bounds of a run.

It moves balance between validators and adds none, and it can only remove pending deposits.

It updates the effective balances at Izar's larger cap, so their sum can rise.

The hysteresis multiple of the balances then bounds that sum.

An exit that the upgrade sets is at most the upgrade epoch, within the ceiling. -/
private theorem RunBounded.of_upgradeToIzar {start : RunStart} {budget elapsed : Nat}
    {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (holds : RunBounded config start budget elapsed pre)
    -- The effective balances before the upgrade must be whole numbers of increments.
    (matched : BalancesMatch pre) (aligned : EffectiveBalancesAligned pre)
    (first : (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      start.ceilingAt preset budget elapsed)
    (load : registryLoadFactor .pq * registryLoad post ≤ start.load)
    (ok : upgradeToIzar1880 config pre = .ok post) :
    RunBounded config start budget elapsed post := by
  have kept := IzarUpgradeCarried.of_ok ok
  have supplied := holds.supply
  have deposits := kept.deposits
  have balances := kept.balances
  refine ⟨by omega, .inr ((kept.effective matched aligned).trans
      (Nat.mul_le_mul_right _ (by omega))), load, fun _ score member => ?_, ?_,
    fun _ => by rw [kept.exitQueue]; exact holds.queue (by decide),
    fun _ => by rw [kept.consolidationQueue]; exact holds.consolidations (by decide),
    by rw [kept.roots]; exact holds.roots,
    fun _ => by rw [kept.summaries]; exact holds.summaries (by decide),
    fun _ => by rw [kept.depositChurn]; exact holds.depositChurn (by decide),
    fun _ => by rw [kept.exitChurn]; exact holds.exitChurn (by decide),
    fun _ => by rw [kept.consolidationChurn]; exact holds.consolidationChurn (by decide),
    fun _ => by rw [kept.consolidations]; exact Nat.zero_le _,
    (slashedBalanceSum_eq_of_slashings kept.slashings).trans_le holds.slashed,
    fun _ => .inr (by rw [kept.coreEntry]; rfl),
    -- The upgrade adds at most twice `SLOTS_PER_EPOCH` builder pending withdrawals.
    fun _ => by
      have bound := holds.builderWithdrawals (by decide)
      have grown := kept.withdrawals
      rw [kept.header]
      simp only [show Fork.izar ≤ Fork.pq from by decide, show ¬ Fork.izar ≤ Fork.hegota from
        by decide, ↓reduceIte] at bound ⊢
      omega,
    fun _ => by rw [kept.builders, kept.header]; exact holds.builders (by decide),
    fun _ => kept.partials.trans (holds.partialWithdrawals (by decide))⟩
  · rw [kept.scores] at member
    exact holds.scores (by decide) score member
  · intro v member set
    rcases kept.exits v member with ⟨old, inside, same⟩ | early
    · rw [same] at set ⊢
      exact holds.exits old inside set
    · have := UInt64.le_iff_toNat_le.mp early
      omega

/-- An upgrade keeps the bounds of a run, with the same number of epochs.

The budget must cover the sum of the effective balances.

The current epoch plus one plus the seed lookahead must be at most the exit ceiling.

The upgrade to Electra needs both, to bound the exit churn and the end of the exit queue. -/
theorem RunBounded.of_upgradeNext {start : RunStart} {budget elapsed : Nat}
    {pre : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : RunBounded config start budget elapsed pre.state)
    -- The state keeps the invariant, and the largest effective balances are whole increments.
    --
    -- The upgrade to Izar reads both, to bound the effective balances that it updates.
    (invariant : Invariant pre.state) (aligned : MaxEffectiveBalancesAligned preset)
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
    exact holds.of_carried (by dsimp only; decide) (Nat.le_of_eq rfl)
      (effective (by dsimp only; decide)) load holds.exits
      (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) rfl (by dsimp only; decide)
      (fun _ _ => rfl) (fun gloas => by
        simp only [upgradeHezeFields]
        have bound := holds.builderWithdrawals (Nat.le_refl _)
        simp only [show ¬ Fork.izar ≤ Fork.glamsterdam from by decide, ↓reduceIte,
          Nat.add_zero] at bound
        exact ⟨bound,
          holds.builders (Nat.le_refl _)⟩)
  -- The upgrade to Izar rewrites the registry and carries both departure queues.
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    -- At Heze, the alignment of Izar's cap says nothing.
    exact holds.of_upgradeToIzar invariant.balancesMatch
      (invariant.aligned aligned fun izar => absurd izar (by decide)).1 first load upgraded
  all_goals simp only [upgradeNext] at computed; cases computed

/-- The upgrades due at a slot keep the bounds of a run, with the same number of epochs.

The conditions are those of one upgrade, on the state before the upgrades.

Each upgrade keeps the slot. -/
theorem RunBounded.of_processUpgrades {start : RunStart} {budget elapsed : Nat}
    {forked after : ForkedBeaconState preset}
    (holds : RunBounded config start budget elapsed forked.state)
    (invariant : Invariant forked.state) (aligned : MaxEffectiveBalancesAligned preset)
    (covered : ∀ {f : Fork} (s : BeaconState preset f),
      (effectiveBalanceSum s ≤ start.effective ∨
        effectiveBalanceSum s *
            (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
          (start.supply + elapsed * preset.epochIssuanceBeforeAltair budget) *
            preset.HYSTERESIS_QUOTIENT.toNat) →
      effectiveBalanceSum s ≤ budget)
    (first : (getCurrentEpoch forked.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
      start.ceilingAt preset budget elapsed)
    (computed : processUpgrades config checks forked = .ok after) :
    RunBounded config start budget elapsed after.state := by
  refine (processUpgrades_induction
    (property := fun state => RunBounded config start budget elapsed state.state ∧
      Invariant state.state ∧ state.state.slot = forked.state.slot)
    (fun {pre _} ⟨bounded, kept, slot⟩ stepOk => ⟨?_, (upgradeNext_invariant kept stepOk).1,
      (upgradeFrame_upgradeNext stepOk).slot.trans slot⟩)
    ⟨holds, invariant, rfl⟩ computed).1
  have epoch : getCurrentEpoch pre.state = getCurrentEpoch forked.state := by
    unfold getCurrentEpoch
    rw [slot]
  exact bounded.of_upgradeNext kept aligned covered (by rw [epoch]; exact first) stepOk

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
  -- The upgrade to Izar moves balance between validators, and can only remove pending deposits.
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    have kept := IzarUpgradeCarried.of_ok upgraded
    exact ⟨Nat.add_le_add (Nat.le_of_eq kept.balances) kept.deposits,
      slashedBalanceSum_eq_of_slashings kept.slashings⟩
  all_goals simp only [upgradeNext] at computed; cases computed

/-- An upgrade keeps the slashed balances, entry by entry. -/
theorem upgradeNext_slashings {pre : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok next) :
    next.val.state.slashings = pre.state.slashings := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨middle, folded, committee, shape⟩ := upgradeToAltair_ok upgraded
    obtain ⟨participation, rfl, -⟩ := foldlM_translateAttestation folded
    subst shape
    rfl
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    rfl
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (upgradeToElectra_bounds upgraded).slashings
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    simp only [upgradeToFulu, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
    obtain ⟨_, -, rfl⟩ := upgraded
    rfl
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    unfold upgradeToGloas at upgraded
    obtain ⟨root, -, rest⟩ := bind_ok_iff.mp upgraded
    obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
    obtain ⟨⟨builders, pending, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    rfl
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    rfl
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact (IzarUpgradeCarried.of_ok upgraded).slashings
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
