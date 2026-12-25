module

public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoad
public import EthLib.Consensus.Proofs.Transition.Totality.Supply
public import EthLib.Consensus.Proofs.Transition.Upgrade
import EthLib.Base.Proofs.FilterM
import EthLib.Base.Proofs.Toolchain.ListControl
import EthLib.Consensus.Proofs.Transition.IzarConsolidations
import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance
import EthLib.Consensus.Proofs.Transition.IzarValidators
import EthLib.Consensus.Proofs.Transition.LegacyValidatorExits
import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Proofs: the upgrades raise the validators plus the pending deposits only at Electra

An upgrade between forks keeps the size of the registry.

Only the upgrades to Electra and to Gloas change the pending deposits.

So a slot across forks raises the count only when it crosses Electra, and then at most doubles it.

Before Electra the count is the size of the registry, so the rise is at most that size.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## What the direct upgrade to Izar does -/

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
    -- Each party reads the slashed flag of its own validator.
    (flag : ∀ s i p, party s i = .ok p →
      ∃ v, s.validators.data[i.toNat]? = some v ∧ p.slashed = v.slashed)
    {s t : BeaconState preset .pq} (ok : processConsolidations pre epoch party cap s = .ok t) :
    t = { s with balances := t.balances } ∧ t.balances.data.size = s.balances.data.size ∧
      balanceSum t = balanceSum s ∧
      -- A slashed validator is no source, so its balance does not fall.
      ∀ (j : Nat) (v : Validator), s.validators.data[j]? = some v → v.slashed = true →
        ((s.balances.data[j]?).map (·.toNat)).getD 0 ≤
          ((t.balances.data[j]?).map (·.toNat)).getD 0 := by
  unfold processConsolidations at ok
  obtain ⟨_, -, fold⟩ := bind_ok_iff.mp ok
  unfold processConsolidationsWith at fold
  refine foldlM_ok_invariant (fun a : BeaconState preset .pq =>
    a = { s with balances := a.balances } ∧ a.balances.data.size = s.balances.data.size ∧
      balanceSum a = balanceSum s ∧
      ∀ (j : Nat) (v : Validator), s.validators.data[j]? = some v → v.slashed = true →
        ((s.balances.data[j]?).map (·.toNat)).getD 0 ≤
          ((a.balances.data[j]?).map (·.toNat)).getD 0)
    ?_ ⟨rfl, rfl, rfl, fun _ _ _ _ => Nat.le_refl _⟩ fold
  rintro a ⟨source, target⟩ b ⟨same, size, sum, safe⟩ step
  have swap : ∀ bs, { a with balances := bs } = { s with balances := bs } := by
    intro bs
    rw [same]
  simp only [bind_ok_iff] at step
  obtain ⟨from', fromOk, _, -, applied⟩ := step
  split at applied
  · rename_i valid
    -- The source is not slashed.
    obtain ⟨owner, owned, flagged⟩ := flag _ _ _ fromOk
    have clean : owner.slashed = false := by
      rw [← flagged]
      simp only [isValidConsolidation, Bool.and_eq_true, Bool.not_eq_true'] at valid
      exact valid.1.1.2
    unfold applyConsolidation at applied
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
    obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp down
    obtain ⟨room, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp up
    refine ⟨swap _, by simp [BeaconState.putBalance, size], total, fun j v found slashed => ?_⟩
    refine (safe j v found slashed).trans ?_
    -- The source is not this validator, and the target only gains.
    have other : source.toNat ≠ j := by
      rintro rfl
      rw [same] at owned
      rw [owned, Option.some.injEq] at found
      rw [← found, clean] at slashed
      cases slashed
    simp only [BeaconState.putBalance, Array.getElem?_set] at fits ⊢
    by_cases at' : target.toNat = j
    · subst at'
      have inside : target.toNat < a.balances.data.size := by
        simpa [BeaconState.putBalance] using room
      simp only [↓reduceIte, Option.map_some, Option.getD_some, Array.getElem?_eq_getElem inside,
        UInt64.toNat_add] at fits ⊢
      rw [Nat.mod_eq_of_lt fits, Array.getElem_set_ne (h := other)]
      exact Nat.le_add_right _ _
    · rw [ite_eq_right at', ite_eq_right other]
  · cases applied
    exact ⟨same, size, sum, safe⟩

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
      (∀ v ∈ out, ∃ old ∈ pre.validators.data, v.effectiveBalance = old.effectiveBalance ∧
        (v.exitEpoch = old.exitEpoch ∨ v.exitEpoch ≤ epoch)) ∧
      ∀ (i : Nat) (hi : i < out.size) (ho : i < pre.validators.data.size)
        (hv : i < (vs.map IzarUpgrade.record).size),
        out[i].slashed = pre.validators.data[i].slashed ∧
          (vs.map IzarUpgrade.record)[i].slashed = pre.validators.data[i].slashed := by
  unfold initiateLegacyValidatorExits at exits
  obtain ⟨_, -, written⟩ := bind_ok_iff.mp exits
  obtain ⟨size, each⟩ := legacyValidatorExitsWith_ok_iff.mp written
  have sizes : out.size = pre.validators.data.size := by
    rw [size, Array.size_map, upgradeValidatorsToIzar_size converted]
  refine ⟨sizes, ?_, fun i hi ho hv => ?_⟩
  rotate_left
  · have hv' : i < vs.size := by simpa using hv
    obtain ⟨old, found, keep, change⟩ := each i (by omega)
    rw [Array.getElem?_eq_getElem ho, Option.some.injEq] at found
    subst old
    obtain ⟨-, -, -, slashed, -⟩ := upgradeValidatorsToIzar_fields converted
      (Array.getElem?_eq_getElem ho) (Array.getElem?_eq_getElem hv')
    have recorded : (vs.map IzarUpgrade.record)[i].slashed = pre.validators.data[i].slashed := by
      rw [Array.getElem_map]
      exact slashed
    refine ⟨?_, recorded⟩
    cases h : IzarUpgrade.legacy pre.validators.data[i] (vs.map IzarUpgrade.record)[i] with
    | false => rw [keep h]; exact recorded
    | true =>
      rw [change h, ← recorded]
      unfold legacyValidatorExit
      split_ifs <;> rfl
  intro v member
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
  /-- The balances take at most the amounts of the queue, and the consolidations add none. -/
  supply : BalancesMatch pre → balanceSum post + pendingDepositSum post ≤
    balanceSum pre + pendingDepositSum pre
  /-- The registry never shrinks. -/
  registry : pre.validators.data.size ≤ post.validators.data.size
  /-- Each new validator takes the place of a pending deposit. -/
  load : post.validators.data.size + (post.pendingDeposits (by decide)).data.size ≤
    pre.validators.data.size + (pre.pendingDeposits (by decide)).data.size
  -- One update sets the effective balances, at Izar's larger cap, so their sum can rise.
  /-- The effective balances are within the hysteresis multiple of the balances. -/
  effective : BalancesMatch pre → EffectiveBalancesAligned pre →
    effectiveBalanceSum post *
        (preset.HYSTERESIS_QUOTIENT.toNat - preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat) ≤
      balanceSum post * preset.HYSTERESIS_QUOTIENT.toNat
  /-- Each old validator keeps its slashed flag, and a slashed one does not lose balance.

  Its effective balance is at most its balance and the downward hysteresis band. -/
  positions : ∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
    ∃ w b, post.validators.data[i]? = some w ∧ post.balances.data[i]? = some b ∧
      w.slashed = v.slashed ∧
      (v.slashed = true → ((pre.balances.data[i]?).map (·.toNat)).getD 0 ≤ b.toNat) ∧
      w.effectiveBalance.toNat ≤ b.toNat +
        (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
          preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat
  /-- Each new validator is not slashed, and has an effective balance at most its balance. -/
  added : ∀ (i : Nat) (w : Validator), pre.validators.data.size ≤ i →
    post.validators.data[i]? = some w → w.slashed = false ∧
      w.effectiveBalance.toNat ≤ ((post.balances.data[i]?).map (·.toNat)).getD 0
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
  /-- Each old validator keeps its score, and each new one starts at zero. -/
  scores : Appended pre.validators.data.size post.validators.data.size
    (pre.inactivityScores (by decide)).data (post.inactivityScores (by decide)).data
  /-- Izar's deposits take no churn. -/
  depositChurn : post.depositBalanceToConsume (by decide) = 0
  -- The upgrade carries the other fields.
  roots : post.historicalRoots = pre.historicalRoots
  summaries : post.historicalSummaries (by decide) = pre.historicalSummaries (by decide)
  slashings : post.slashings = pre.slashings
  header : post.latestBlockHeader = pre.latestBlockHeader
  exitChurn : post.exitBalanceToConsume (by decide) = pre.exitBalanceToConsume (by decide)
  consolidationChurn : post.consolidationBalanceToConsume (by decide) =
    pre.consolidationBalanceToConsume (by decide)
  exitQueue : post.earliestExitEpoch (by decide) = pre.earliestExitEpoch (by decide)
  consolidationQueue : post.earliestConsolidationEpoch (by decide) =
    pre.earliestConsolidationEpoch (by decide)

/-- A successful direct upgrade from Heze to Izar keeps what the bounds of a run read. -/
theorem IzarUpgradeCarried.of_ok {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToIzar1880 config pre = .ok post) : IzarUpgradeCarried pre post := by
  obtain ⟨grows, few⟩ := upgradeToIzar1880_validators_size ok
  have empty := upgradeToIzar1880_pendingDeposits ok
  have sum := fun matched => upgradeToIzar1880_balanceSum matched ok
  have fresh := fun {i v} new found => upgradeToIzar1880_new (i := i) (v := v) ok new found
  have effective := upgradeToIzar1880_effective_le ok
  unfold upgradeToIzar1880 at ok
  obtain ⟨epoch, epochOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨vs, converted, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨⟨builders, payments, withdrawals⟩, paid, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨start, built, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨moved, transfers, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨partials, filtered, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨out, exits, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨applied, leftovers, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨updated, balances, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨sets, drawn, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, result⟩ := bind_ok_iff.mp ok
  replace result := (Except.ok.inj result).symm
  -- The epoch that the upgrade computes is the current one.
  have epochIs : epoch = getCurrentEpoch pre := by
    unfold Uint64.divChecked at epochOk
    split at epochOk
    · cases epochOk
    · cases epochOk
      rfl
  subst epochIs
  obtain ⟨movedFrame, count, total, spared⟩ := processConsolidations_balances
    (fun s i p read => by
      obtain ⟨v, found, read⟩ := bind_ok_iff.mp read
      obtain ⟨_, -, read⟩ := bind_ok_iff.mp read
      cases read
      exact ⟨v, getValidator_eq_ok_iff.mp found, rfl⟩) (mapError_ok_iff.mp transfers)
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
  obtain ⟨size, each, flags⟩ := izarExits_fields converted exits
  -- The leftover deposits keep each validator of the first registry, and lower no balance there.
  have appended := IzarUpgrade.processLegacyDeposits_frame leftovers
  have settled : ∀ (i : Nat) (hi : i < out.size), applied.validators.data[i]? = some out[i] :=
    fun i hi => (appended.getElem? hi).trans (Array.getElem?_eq_getElem hi)
  obtain ⟨builderSize, withdrawalSize⟩ := buildersAndPayments_sizes paid
  -- Before the last update each old validator keeps its effective balance, which stays aligned.
  --
  -- Each new one has an effective balance at most its balance.
  have ratio : BalancesMatch pre → EffectiveBalancesAligned pre → _ := fun matched aligned =>
    processEffectiveBalanceUpdates_effectiveBalanceSum_le_of (appended.balancesSize (by
      change moved.balances.data.size = out.size
      rw [count, size]
      exact matched)) (by
      intro i v b found held
      by_cases hi : i < out.size
      · obtain rfl := Option.some.inj ((settled i hi).symm.trans found)
        obtain ⟨old, inside, same, -⟩ := each _ (Array.getElem_mem hi)
        rw [same]
        exact .inl (aligned old inside)
      · obtain ⟨c, read, low⟩ := appended.funded i (Nat.le_of_not_lt hi) v found
        obtain rfl := Option.some.inj (held.symm.trans read)
        exact .inr low) balances
  have places : ∀ (i : Nat) (v : Validator), pre.validators.data[i]? = some v →
      ∃ w b, updated.validators.data[i]? = some w ∧ updated.balances.data[i]? = some b ∧
        w.slashed = v.slashed ∧
        (v.slashed = true → ((pre.balances.data[i]?).map (·.toNat)).getD 0 ≤ b.toNat) ∧
        w.effectiveBalance.toNat ≤ b.toNat +
          (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
            preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat := by
    intro i v found
    obtain ⟨ho, rfl⟩ := Array.getElem?_eq_some_iff.mp found
    have hi : i < out.size := by omega
    have hv : i < (vs.map IzarUpgrade.record).size := by
      rw [Array.size_map, upgradeValidatorsToIzar_size converted]
      exact ho
    obtain ⟨kept, recorded⟩ := flags i hi ho hv
    obtain ⟨b, r, down, up, read, wrote, downIs, -, value⟩ :=
      (IzarEffectiveBalance.processEffectiveBalanceUpdates_ok balances).2 i out[i] (settled i hi)
    have readFinal : updated.balances.data[i]? = some b := by
      rw [finalFields]
      exact read
    refine ⟨_, b, wrote, readFinal, kept, fun slashed => ?_, ?_⟩
    · have := spared i _ (Array.getElem?_eq_getElem hv) (recorded.trans slashed)
      change _ ≤ ((moved.balances.data[i]?).map (·.toNat)).getD 0 at this
      refine this.trans ?_
      cases held : moved.balances.data[i]? with
      | none => exact Nat.zero_le _
      | some a =>
        obtain ⟨c, found, le⟩ := appended.balances i hi a held
        obtain rfl := Option.some.inj (read.symm.trans found)
        exact UInt64.le_iff_toNat_le.mp le
    · dsimp only
      rw [value, ← downIs]
      unfold ConsolidationRounding.updated
      split
      · exact ((Nat.min_le_left _ _).trans (Nat.sub_le _ _)).trans (Nat.le_add_right _ _)
      · omega
  have dates : ∀ v ∈ updated.validators.data,
      (∃ old ∈ pre.validators.data, v.exitEpoch = old.exitEpoch) ∨
        v.exitEpoch ≤ getCurrentEpoch pre := by
    intro v member
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem member
    by_cases ho : i < out.size
    case neg =>
      -- A new validator has exited at the upgrade epoch.
      have read : post.validators.data[i]? = some updated.validators.data[i] := by
        rw [result, drawnFrame]
        exact Array.getElem?_eq_getElem hi
      obtain ⟨_, _, _, -, -, same⟩ := fresh (by omega) read
      exact .inr (by rw [same]; exact UInt64.le_refl _)
    obtain ⟨_, r, _, _, -, found, -⟩ :=
      (IzarEffectiveBalance.processEffectiveBalanceUpdates_ok balances).2 i out[i] (settled i ho)
    rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at found
    rw [found]
    obtain ⟨old, inside, -, same | early⟩ := each _ (Array.getElem_mem ho)
    · exact .inl ⟨old, inside, same⟩
    · exact .inr early
  -- After the last update, only the attesting sets, the payments and the two lookaheads change.
  refine {
    supply := ?_, registry := grows, load := ?_
    effective := ?_, positions := ?_, added := ?_, exits := ?_, consolidations := ?_
    partials := ?_, builders := ?_, withdrawals := ?_, coreEntry := ?_, scores := ?_
    roots := ?_, summaries := ?_, slashings := ?_, header := ?_, depositChurn := ?_
    exitChurn := ?_, consolidationChurn := ?_, exitQueue := ?_, consolidationQueue := ?_ }
  case refine_1 =>
    intro matched
    rw [pendingDepositSum_of_electra (fork := Fork.pq) (by decide), empty,
      pendingDepositSum_of_electra (fork := Fork.hegota) (by decide)]
    have := sum matched
    rw [show pendingAmount (#[] : Array PendingDeposit).toList = 0 from rfl]
    omega
  case refine_2 => rw [empty]; exact few
  case refine_3 => rw [result, drawnFrame]; exact ratio
  case refine_4 => rw [result, drawnFrame]; exact places
  case refine_5 =>
    intro i w new found
    obtain ⟨_, _, _, -, -, same⟩ := fresh new found
    refine ⟨by rw [same]; rfl, ?_⟩
    have := effective i
    rw [found, Array.getElem?_eq_none new] at this
    simpa using this
  case refine_6 => rw [result, drawnFrame]; exact dates
  case refine_7 => rw [result, drawnFrame, finalFields, appended.rest, movedFrame]; rfl
  case refine_8 =>
    rw [result, drawnFrame, finalFields, appended.rest]; exact size_le_of_filterM_ok filtered
  case refine_9 =>
    rw [result, drawnFrame, finalFields, appended.rest, movedFrame]; exact builderSize
  case refine_10 => rw [result, drawnFrame]; exact withdrawalSize
  case refine_12 =>
    have same : (moved.inactivityScores (by decide)).data =
        (pre.inactivityScores (by decide)).data := by
      rw [movedFrame]
      rfl
    have grown := appended.scores
    rw [result, drawnFrame]
    dsimp only
    rw [(sameSizes_processEffectiveBalanceUpdates balances).1, finalFields, ← size, ← same]
    exact grown
  all_goals rw [result, drawnFrame, finalFields, appended.rest, movedFrame]

/-! ## The validators plus the pending deposits -/

/-- The number of positions in a range whose balance is above the activation balance. -/
private def excessCount (preset : Preset) (count : Nat) (balances : Array Gwei) : Nat :=
  (List.range count).countP fun j => preset.MIN_ACTIVATION_BALANCE < balances[j]?.getD 0

/-- A predicate that drops one member of a list and agrees elsewhere counts at least one fewer. -/
private theorem countP_add_one_le {l : List Nat} {p q : Nat → Bool} {k : Nat} (mem : k ∈ l)
    (was : p k = true) (gone : q k = false) (same : ∀ j, j ≠ k → q j = p j) :
    l.countP q + 1 ≤ l.countP p := by
  induction l with
  | nil => cases mem
  | cons head tail ih =>
    by_cases at_head : head = k
    · subst at_head
      have mono : tail.countP q ≤ tail.countP p := List.countP_mono_left fun j _ holds => by
        by_cases here : j = head
        · subst here
          simp_all
        · rwa [← same j here]
      simp only [List.countP_cons, was, gone, ite_true, Bool.false_eq_true, ite_false]
      omega
    · have inTail := (List.mem_cons.mp mem).resolve_left (Ne.symm at_head)
      have := ih inTail
      rw [List.countP_cons, List.countP_cons, same head at_head]
      split <;> omega

/-- The index of a validator that a read finds lies within the registry. -/
private theorem lt_of_getValidator {fork : Fork} {state : BeaconState preset fork}
    {index : ValidatorIndex} {validator : Validator}
    (found : getValidator state index = .ok validator) :
    index.toNat < state.validators.data.size := by
  unfold getValidator at found
  split at found
  · rename_i read
    exact (Array.getElem?_eq_some_iff.mp read).1
  · cases found

/-- A balance that a read finds sits at its index. -/
private theorem getElem?_of_getBalance {fork : Fork} {state : BeaconState preset fork}
    {index : ValidatorIndex} {balance : Gwei}
    (found : getBalance state index = .ok balance) :
    state.balances.data[index.toNat]? = some balance := by
  unfold getBalance at found
  split at found
  · rename_i read
    cases found
    exact read
  · cases found

/-- Lowering one balance to the activation balance from above lowers the count by one. -/
private theorem excessCount_set {count k : Nat} {balances : Array Gwei} {balance : Gwei}
    (inside : k < balances.size) (inRange : k < count) (read : balances[k]? = some balance)
    (above : preset.MIN_ACTIVATION_BALANCE < balance) :
    excessCount preset count (balances.set k preset.MIN_ACTIVATION_BALANCE inside) + 1 ≤
      excessCount preset count balances := by
  unfold excessCount
  refine countP_add_one_le (List.mem_range.mpr inRange) ?_ ?_ ?_
  · simp [read, above]
  · simp
  · intro j other
    simp [Ne.symm other]

/-- Queueing a validator not yet active adds one deposit and keeps the registry size.

Only its balance becomes zero. -/
private theorem queuePreActivation_load {fork : Fork} {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (computed : queuePreActivation state electra index = .ok after) :
    (after.pendingDeposits electra).data.size = (state.pendingDeposits electra).data.size + 1 ∧
      after.validators.data.size = state.validators.data.size ∧
      ∀ j, after.balances.data[j]? =
        if j = index.toNat then some 0 else state.balances.data[j]? := by
  obtain ⟨_, _, _, inside₁, _, -, -, appended, set₂, rfl⟩ := queuePreActivation_steps computed
  obtain ⟨inside₂, rfl⟩ := setValidator_ok set₂
  refine ⟨by simp [appendWithinLimit_data appended],
    (sameSizes_putValidator _ inside₂ _).1, fun j => ?_⟩
  simp only [BeaconState.putValidator, BeaconState.putBalance, Array.getElem?_set]
  split <;> simp_all [eq_comm]

/-- The queueing of the validators not yet active adds one deposit for each. -/
private theorem foldlM_queuePreActivation_load
    -- A fork from Electra.
    {fork : Fork} {electra : .pectra ≤ fork} :
    -- For a list of indices and two states.
    ∀ (indices : List ValidatorIndex) {state after : BeaconState preset fork},
      -- Queueing the validator at each index, in order, takes `state` to `after`.
      indices.foldlM (fun state index => queuePreActivation state electra index) state =
          .ok after →
        -- The pending deposits grow by one for each index.
        (after.pendingDeposits electra).data.size =
            (state.pendingDeposits electra).data.size + indices.length ∧
          -- The registry size stays.
          after.validators.data.size = state.validators.data.size ∧
          -- A zero balance stays zero.
          (∀ j : Nat, state.balances.data[j]? = some 0 → after.balances.data[j]? = some 0) ∧
          -- Each queued balance is zero.
          ∀ index ∈ indices, after.balances.data[index.toNat]? = some 0 := by
  intro indices
  induction indices with
  | nil =>
    intro state after computed
    simp only [List.foldlM, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    simp
  | cons head rest ih =>
    intro state after computed
    rw [List.foldlM_cons] at computed
    obtain ⟨middle, first, tail⟩ := bind_ok_iff.mp computed
    obtain ⟨pending, sized, balances⟩ := queuePreActivation_load first
    obtain ⟨pending', sized', kept, zeroed⟩ := ih tail
    refine ⟨by simp only [List.length_cons]; omega, sized'.trans sized, fun j zero => ?_,
      fun index mem => ?_⟩
    · apply kept
      rw [balances j]
      split <;> simp_all
    · rcases List.mem_cons.mp mem with rfl | inRest
      · apply kept
        simp [balances]
      · exact zeroed index inRest

/-- Queueing one excess balance keeps the registry size.

It never raises the pending deposits plus the balances above the activation balance. -/
private theorem queueCompoundingExcess_load {fork : Fork} {state after : BeaconState preset fork}
    {electra : .pectra ≤ fork} {index count : Nat} (sized : state.validators.data.size = count)
    (computed : queueCompoundingExcess state electra index = .ok after) :
    after.validators.data.size = count ∧
      (after.pendingDeposits electra).data.size + excessCount preset count after.balances.data ≤
        (state.pendingDeposits electra).data.size +
          excessCount preset count state.balances.data := by
  have sizes := (electraKept_queueCompoundingExcess computed).1.1
  refine ⟨sizes.trans sized, ?_⟩
  rcases queueCompoundingExcess_cases computed with rfl | ⟨_, -, -, queueOk⟩
  · exact Nat.le_refl _
  · obtain ⟨run, rfl⟩ := queueExcessActiveBalance_steps queueOk
    rw [run.balances_result, run.pendingDeposits_result]
    by_cases above : preset.MIN_ACTIVATION_BALANCE < run.balance
    -- With an excess one more deposit waits, and one fewer balance has an excess.
    · obtain ⟨inside, lowered⟩ := setBalance_ok (run.loweredOk above)
      have within := lt_of_getValidator (run.validatorOk above)
      have read := getElem?_of_getBalance run.balanceOk
      have fewer := excessCount_set (preset := preset) inside (sized ▸ within) read above
      simp only [above, ↓reduceIte, lowered, BeaconState.putBalance,
        appendWithinLimit_data (run.pendingOk above), Array.size_push]
      omega
    · simp only [above, ↓reduceIte]
      exact Nat.le_refl _

/-- The queueing of the excess balances never raises the pending deposits. -/
private theorem foldlM_queueCompoundingExcess_load
    -- A fork from Electra, and the size of the registry.
    {fork : Fork} {electra : .pectra ≤ fork}
    {count : Nat} :
    -- For a list of positions and two states.
    ∀ (indices : List Nat) {state after : BeaconState preset fork},
      -- The registry of `state` has `count` validators.
      state.validators.data.size = count →
      -- Queueing the excess at each position, in order, takes `state` to `after`.
      indices.foldlM (fun state index => queueCompoundingExcess state electra index) state =
          .ok after →
        -- The count of pending deposits and of balances above the activation balance does not grow.
        (after.pendingDeposits electra).data.size +
            excessCount preset count after.balances.data ≤
          (state.pendingDeposits electra).data.size +
            excessCount preset count state.balances.data := by
  intro indices state after sized computed
  -- Each step keeps the size, and the bound composes by transitivity.
  exact (foldlM_ok_invariant
    (fun b : BeaconState preset fork => b.validators.data.size = count ∧
      (b.pendingDeposits electra).data.size + excessCount preset count b.balances.data ≤
        (state.pendingDeposits electra).data.size +
          excessCount preset count state.balances.data)
    (fun _ _ _ held ok =>
      let ⟨sized', step⟩ := queueCompoundingExcess_load held.1 ok
      ⟨sized', step.trans held.2⟩)
    ⟨sized, Nat.le_refl _⟩ computed).2

/-- The positions of some indexed entries of a list, once sorted, are distinct and in range. -/
private theorem sortedPositions_nodup {α : Type} {xs : List α} (small : xs.length < 2 ^ 64)
    {l : List (α × Nat)} (sub : l.Sublist xs.zipIdx) {le : α × Nat → α × Nat → Bool} :
    (((l.mergeSort le).map fun x => x.2.toUInt64).map UInt64.toNat).Nodup ∧
      ∀ j ∈ ((l.mergeSort le).map fun x => x.2.toUInt64).map UInt64.toNat, j < xs.length := by
  have perm := List.mergeSort_perm l le
  have inside : ∀ x ∈ l.mergeSort le, x.2 < xs.length := fun x mem => by
    have := List.snd_lt_of_mem_zipIdx (sub.subset (perm.subset mem))
    omega
  have positions : ((l.mergeSort le).map fun x => x.2.toUInt64).map UInt64.toNat =
      (l.mergeSort le).map Prod.snd := by
    rw [List.map_map]
    refine List.map_congr_left fun x mem => ?_
    have := inside x mem
    simp only [Function.comp_apply, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)
  rw [positions]
  refine ⟨(perm.map Prod.snd).nodup_iff.mpr
    (List.Nodup.sublist (sub.map _) ?_), fun j mem => ?_⟩
  · rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  · obtain ⟨x, found, rfl⟩ := List.mem_map.mp mem
    exact inside x found

/-- The validators not yet active are distinct positions of the registry. -/
private theorem preActivationIndices_nodup {fork : Fork} (state : BeaconState preset fork)
    (small : state.validators.data.size < 2 ^ 64) :
    ((preActivationIndices state).map UInt64.toNat).Nodup ∧
      ∀ j ∈ (preActivationIndices state).map UInt64.toNat, j < state.validators.data.size := by
  unfold preActivationIndices
  dsimp only
  rw [← Array.length_toList]
  exact sortedPositions_nodup (by rwa [Array.length_toList]) List.filter_sublist

/-- Zero balances at distinct positions of a range leave only the other positions to count. -/
private theorem excessCount_le {count : Nat} {balances : Array Gwei} {zeroed : List Nat}
    (distinct : zeroed.Nodup) (inside : ∀ j ∈ zeroed, j < count)
    (zero : ∀ j ∈ zeroed, balances[j]? = some 0) :
    excessCount preset count balances + zeroed.length ≤ count := by
  have sub : zeroed.Subperm (List.range count) :=
    List.subperm_of_subset distinct fun j mem => List.mem_range.mpr (inside j mem)
  have covered : zeroed.length ≤ (List.range count).countP (fun j => decide (j ∈ zeroed)) := by
    have := sub.countP_le (fun j => decide (j ∈ zeroed))
    rwa [List.countP_eq_length.mpr (by simp)] at this
  have rest : excessCount preset count balances ≤
      (List.range count).countP (fun j => !decide (j ∈ zeroed)) := by
    refine List.countP_mono_left fun j _ above => ?_
    by_cases mem : j ∈ zeroed
    · simp [zero j mem] at above
    · simp [mem]
  have split := List.length_eq_countP_add_countP (fun j => decide (j ∈ zeroed))
    (l := List.range count)
  simp only [List.length_range, decide_not, decide_eq_true_eq] at split rest
  omega

/-- A bound by the count stays a bound when the count is kept or doubled. -/
private theorem le_ite_mul {a b : Nat} (P : Prop) [Decidable P] (le : a ≤ b) :
    a ≤ (if P then 2 else 1) * b := by
  split <;> omega

/-- The onboarding keeps at most one pending deposit for each that it reads. -/
private theorem foldlM_onboardDeposit_size {validatorKeys : List Cryptography.Bls.BLSPubkey} :
    ∀ {deposits : List PendingDeposit} {state after : BeaconState preset .glamsterdam}
      {kept kept' : Array PendingDeposit},
      deposits.foldlM (onboardDeposit config checks validatorKeys) (state, kept) =
          .ok (after, kept') →
      kept'.size ≤ kept.size + deposits.length := by
  intro deposits state after kept kept' folded
  -- Each step keeps at most one more deposit, for a weight of one per deposit read.
  have bound := foldlM_ok_le_add_sum
    (fun pair : BeaconState preset .glamsterdam × Array PendingDeposit => pair.2.size) (fun _ => 1)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ step => by
      rcases onboardDeposit_cases step with ⟨-, rfl⟩ | ⟨rfl, -⟩ | ⟨-, rfl, -⟩ <;>
        simp only [Array.size_push] <;> omega)
    folded
  simpa using bound

/-- The onboarding of builders never raises the validators plus the pending deposits. -/
private theorem onboardBuilders_registryLoad_le {state after : BeaconState preset .glamsterdam}
    (computed : onboardBuildersFromPendingDeposits config checks state = .ok after) :
    registryLoad after ≤ registryLoad state := by
  unfold onboardBuildersFromPendingDeposits at computed
  obtain ⟨⟨folded, kept⟩, foldedOk, rest⟩ := bind_ok_iff.mp computed
  cases rest
  rw [← Array.foldlM_toList] at foldedOk
  have bound := foldlM_onboardDeposit_size foldedOk
  obtain ⟨⟨builders, rfl⟩, -⟩ := foldlM_onboardDeposit foldedOk
  clear computed foldedOk
  simp only [registryLoad, Array.length_toList, Array.size_empty] at bound ⊢
  rw [dite_eq_left (by decide), dite_eq_left (by decide)]
  omega

/-- The upgrade to Electra adds at most one pending deposit for each validator.

[EIP-7251] introduces the pending deposits and the compounding credentials.

[EIP-7251]: https://eips.ethereum.org/EIPS/eip-7251#consensus-layer-1 -/
theorem upgradeToElectra_registryLoad_le {pre : BeaconState preset .dencun}
    {after : BeaconState preset .pectra} (computed : upgradeToElectra config pre = .ok after) :
    registryLoad after ≤ registryLoad pre + pre.validators.data.size := by
  -- The upgrade creates the queue of pending deposits.
  --
  -- Before Electra the count is the size of the registry alone, so the upgrade at most doubles it.
  have sizes := (upgradeToElectra_spec computed).1
  simp only [upgradeToElectra, bind_ok_iff] at computed
  obtain ⟨_, -, _, -, _, -, _, -, middle, queued, compounded⟩ := computed
  have small : pre.validators.data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (pre.validators.size_le (by decide)) (UInt64.toNat_lt _)
  -- Each validator not yet active waits as a pending deposit of its whole balance.
  --
  -- Its balance becomes zero, so it has no balance above the activation balance to queue too.
  obtain ⟨added, sized, -, zeroed⟩ := foldlM_queuePreActivation_load _ queued
  obtain ⟨distinct, inside⟩ := preActivationIndices_nodup _ small
  have fewer := excessCount_le (preset := preset) distinct inside fun j mem => by
    obtain ⟨index, found, rfl⟩ := List.mem_map.mp mem
    exact zeroed index found
  -- Each other validator with compounding credentials queues at most one deposit of its excess.
  --
  -- So each validator adds at most one pending deposit.
  have queuedExcess := foldlM_queueCompoundingExcess_load _ rfl compounded
  have sized' : middle.validators.data.size = pre.validators.data.size := sized
  rw [sized'] at queuedExcess
  rw [List.length_map] at fewer
  obtain ⟨queued, queuedSize, rest⟩ : ∃ queued : Nat,
      (middle.pendingDeposits (by decide)).data.size = queued ∧
        excessCount preset pre.validators.data.size middle.balances.data + queued ≤
          pre.validators.data.size :=
    ⟨_, added.trans (Nat.zero_add _), fewer⟩
  clear added fewer zeroed inside distinct compounded
  unfold registryLoad
  rw [dite_eq_left (by decide), dite_eq_right (by decide), sizes]
  omega

/-- The upgrade to Gloas never raises the validators plus the pending deposits.

[EIP-7732] specifies the onboarding of builders at the fork, and [EIP-8282] keeps it.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#fork-transition
[EIP-8282]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-8282.md#fork-transition-onboarding -/
theorem upgradeToGloas_registryLoad_le {pre : BeaconState preset .fusaka}
    {after : BeaconState preset .glamsterdam}
    (computed : upgradeToGloas config checks pre = .ok after) :
    registryLoad after ≤ registryLoad pre := by
  unfold upgradeToGloas at computed
  obtain ⟨root, -, rest⟩ := bind_ok_iff.mp computed
  obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp rest
  -- It moves the pending deposits of builders to the builders, or drops them.
  --
  -- That only removes pending deposits.
  refine Nat.le_trans (onboardBuilders_registryLoad_le onboarded) (Nat.le_of_eq ?_)
  unfold registryLoad
  rw [dite_eq_left (by decide), dite_eq_left (by decide)]
  rfl

/-- The upgrade to Izar never raises the validators plus the pending deposits.

It empties the queue, and adds at most one validator for each deposit there. -/
theorem upgradeToIzar1880_registryLoad_le {pre : BeaconState preset .hegota}
    {after : BeaconState preset .pq} (computed : upgradeToIzar1880 config pre = .ok after) :
    registryLoad after ≤ registryLoad pre := by
  have kept := IzarUpgradeCarried.of_ok computed
  unfold registryLoad
  rw [dite_eq_left (by decide), dite_eq_left (by decide)]
  exact kept.load

/-- The upgrade to Heze never raises the validators plus the pending deposits. -/
theorem upgradeToHeze_registryLoad_le {pre : BeaconState preset .glamsterdam}
    {after : BeaconState preset .hegota} (computed : upgradeToHeze config pre = .ok after) :
    registryLoad after ≤ registryLoad pre := by
  -- The upgrade to Heze carries the queue over unchanged.
  obtain rfl := upgradeToHeze_ok_iff.mp computed
  unfold registryLoad
  rw [dite_eq_left (by decide), dite_eq_left (by decide)]
  exact Nat.le_refl _

/-- One upgrade at most doubles the count when it leads to Electra.

It never raises the count otherwise. -/
private theorem upgradeNext_registryLoad_le_double {pre : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok next) :
    registryLoad next.val.state ≤
      (if pre.fork < .pectra ∧ .pectra ≤ next.val.fork then 2 else 1) * registryLoad pre.state := by
  obtain ⟨fork, state⟩ := pre
  cases fork
  case phase0 =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    refine le_ite_mul _ (Nat.le_of_eq ?_)
    unfold registryLoad
    rw [dite_eq_right (by dsimp only; decide), dite_eq_right (by dsimp only; decide),
      (upgradeToAltair_spec upgraded).1]
  case altair | bellatrix | shapella =>
    simp only [upgradeNext, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    refine le_ite_mul _ (Nat.le_of_eq ?_)
    unfold registryLoad
    rw [dite_eq_right (by dsimp only; decide), dite_eq_right (by dsimp only; decide)]
    rfl
  case dencun =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    have doubled := upgradeToElectra_registryLoad_le upgraded
    have registry : state.validators.data.size ≤ registryLoad state := Nat.le_add_right _ _
    rw [ite_eq_left ⟨by dsimp only; decide, by dsimp only; decide⟩]
    dsimp only
    omega
  case pectra =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    refine le_ite_mul _ (Nat.le_of_eq ?_)
    simp only [upgradeToFulu, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
      Except.ok.injEq] at upgraded
    obtain ⟨_, -, rfl⟩ := upgraded
    unfold registryLoad
    rw [dite_eq_left (by dsimp only; decide), dite_eq_left (by dsimp only; decide)]
    rfl
  case fusaka =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact le_ite_mul _ (upgradeToGloas_registryLoad_le upgraded)
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact le_ite_mul _ (upgradeToHeze_registryLoad_le upgraded)
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    exact le_ite_mul _ (upgradeToIzar1880_registryLoad_le upgraded)
  all_goals simp only [upgradeNext] at computed; cases computed

/-- The upgrades due at a slot at most double the count when they cross Electra.

They never raise it otherwise. -/
private theorem processUpgrades_registryLoad_le_double {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    registryLoad after.state ≤
      (if forked.fork < .pectra ∧ .pectra ≤ after.fork then 2 else 1) *
        registryLoad forked.state := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked _ more =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp computed
    have first := upgradeNext_registryLoad_le_double nextOk
    have second := more next rest
    have later : forked.fork.ctorIdx < next.val.fork.ctorIdx := next.property
    have ordered : next.val.fork.ctorIdx ≤ after.fork.ctorIdx := processUpgrades_fork_le rest
    change registryLoad after.state ≤
      (if forked.fork.ctorIdx < Fork.pectra.ctorIdx ∧ Fork.pectra.ctorIdx ≤ after.fork.ctorIdx
        then 2 else 1) * registryLoad forked.state
    change registryLoad next.val.state ≤
      (if forked.fork.ctorIdx < Fork.pectra.ctorIdx ∧ Fork.pectra.ctorIdx ≤ next.val.fork.ctorIdx
        then 2 else 1) * registryLoad forked.state at first
    change registryLoad after.state ≤
      (if next.val.fork.ctorIdx < Fork.pectra.ctorIdx ∧ Fork.pectra.ctorIdx ≤ after.fork.ctorIdx
        then 2 else 1) * registryLoad next.val.state at second
    split at first <;> split at second <;> split <;> omega
  | case2 forked _ =>
    cases computed
    rw [ite_eq_right fun both => absurd (Nat.lt_of_lt_of_le both.1 both.2) (Nat.lt_irrefl _)]
    omega

/-- A slot with the upgrades due at it at most doubles the count when it crosses Electra.

It never raises the count otherwise. -/
private theorem advanceSlotAcross_registryLoad_le_double {forked after : ForkedBeaconState preset}
    (computed : advanceSlotAcross config checks forked = .ok after) :
    registryLoad after.state ≤
      (if forked.fork < .pectra ∧ .pectra ≤ after.fork then 2 else 1) *
        registryLoad forked.state := by
  obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp computed
  exact Nat.le_trans (processUpgrades_registryLoad_le_double upgrades)
    (Nat.mul_le_mul_left _ (advanceSlot_registryLoad_le slotOk))


/-- Before Electra, the count is the size of the registry. -/
private theorem registryLoad_of_not_electra {fork : Fork} {state : BeaconState preset fork}
    (early : ¬ .pectra ≤ fork) : registryLoad state = state.validators.data.size := by
  simp [registryLoad, early]

/-- A bound that at most doubles a count of a state before Electra adds at most its registry. -/
private theorem additive_of_double {fork post : Fork} {state : BeaconState preset fork}
    {count : Nat}
    (bound : count ≤ (if fork < .pectra ∧ .pectra ≤ post then 2 else 1) * registryLoad state) :
    count ≤ registryLoad state +
      if fork < .pectra ∧ .pectra ≤ post then state.validators.data.size else 0 := by
  split at bound
  · rename_i crossed
    have early : ¬ Fork.pectra ≤ fork := fun later => absurd (Nat.lt_of_lt_of_le crossed.1 later)
      (Nat.lt_irrefl _)
    rw [ite_eq_left crossed, ← registryLoad_of_not_electra early]
    omega
  · rw [ite_eq_right ‹_›]
    omega

/-- One upgrade adds at most the size of the registry to the count when it leads to Electra.

It never raises the count otherwise. -/
theorem upgradeNext_registryLoad_le {pre : ForkedBeaconState preset}
    {next : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok next) :
    registryLoad next.val.state ≤ registryLoad pre.state +
      if pre.fork < .pectra ∧ .pectra ≤ next.val.fork then pre.state.validators.data.size
      else 0 :=
  additive_of_double (upgradeNext_registryLoad_le_double computed)

/-- The upgrades due at a slot add at most the size of the registry when they cross Electra.

They never raise the count otherwise. -/
theorem processUpgrades_registryLoad_le {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) :
    registryLoad after.state ≤ registryLoad forked.state +
      if forked.fork < .pectra ∧ .pectra ≤ after.fork then forked.state.validators.data.size
      else 0 :=
  additive_of_double (processUpgrades_registryLoad_le_double computed)

/-- A slot with the upgrades due at it adds at most the registry size when it crosses Electra.

It never raises the count otherwise.

The registry size is that of the state before the slot. -/
theorem advanceSlotAcross_registryLoad_le {forked after : ForkedBeaconState preset}
    (computed : advanceSlotAcross config checks forked = .ok after) :
    registryLoad after.state ≤ registryLoad forked.state +
      if forked.fork < .pectra ∧ .pectra ≤ after.fork then forked.state.validators.data.size
      else 0 :=
  additive_of_double (advanceSlotAcross_registryLoad_le_double computed)

end EthLib.Consensus
