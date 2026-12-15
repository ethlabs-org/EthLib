module

public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.UpgradePq
import Std.Data.TreeMap.Lemmas

/-!
# The merge of consolidation entries succeeds

`mergeConsolidationRegistrations` is PQ `process_validator_pq_registrations` at spec 50179bbb9.

It fails only where the specification fails:

- on a generic preset, with `SLOTS_PER_EPOCH = 0` when a source moves;
- on a generic preset, with a zero increment;
- on a generic preset, with a maximum whose count of increments needs more than 16 bits;
- on a generic preset, with a sweep threshold or maximum whose Gwei amount overflows 64 bits;
- at a registration that names no validator;
- or when a balance moved to a target overflows.

A move never raises the sum of the balances.

So a sum below `2^63` keeps every move below `2^64`, even for a source that is its own target.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset}

/-- Let each step from a state with an invariant succeed and keep it.

Then a fold succeeds and keeps the invariant. -/
private theorem foldlM_exists_ok_and {α σ ε : Type} {g : σ → α → Except ε σ} (P : σ → Prop) :
    ∀ {xs : List α}, (∀ acc, ∀ x ∈ xs, P acc → ∃ r, g acc x = .ok r ∧ P r) →
      ∀ init, P init → ∃ out, xs.foldlM g init = .ok out ∧ P out
  | [], _, init, holds => ⟨init, rfl, holds⟩
  | x :: rest, step, init, holds => by
    obtain ⟨mid, first, kept⟩ := step init x List.mem_cons_self holds
    obtain ⟨out, folded, final⟩ := foldlM_exists_ok_and P (xs := rest)
      (fun acc y member => step acc y (List.mem_cons_of_mem _ member)) mid kept
    exact ⟨out, by simp only [List.foldlM_cons, first, bind, Except.bind, folded], final⟩

/-- A validator inside the registry is read. -/
private theorem getValidator_inside {s : BeaconState preset .hegota} {i : ValidatorIndex}
    (inside : i.toNat < s.validators.data.size) :
    getValidator s i = .ok s.validators.data[i.toNat] := by
  simp [getValidator, inside]

/-- A balance inside the balances is read. -/
private theorem getBalance_inside {s : BeaconState preset .hegota} {i : ValidatorIndex}
    (inside : i.toNat < s.balances.data.size) :
    getBalance s i = .ok s.balances.data[i.toNat] := by
  simp [getBalance, inside]

/-- A member of a list of natural numbers is at most its sum. -/
private theorem le_sum_of_mem_nat : ∀ {l : List Nat} {a : Nat}, a ∈ l → a ≤ l.sum
  | _ :: _, _, .head _ => by simp
  | _ :: _, _, .tail _ member => by
    have := le_sum_of_mem_nat member
    simp only [List.sum_cons]
    omega

/-- Each balance is at most the sum of the balances. -/
private theorem balance_le_balanceSum {s : BeaconState preset .hegota} {i : Nat}
    (inside : i < s.balances.data.size) : s.balances.data[i].toNat ≤ balanceSum s := by
  unfold balanceSum
  apply le_sum_of_mem_nat
  simp only [List.mem_map, Array.mem_toList_iff]
  exact ⟨_, Array.getElem_mem inside, rfl⟩

/-- Replacing a balance changes the sum of the balances by the difference. -/
private theorem balanceSum_putBalance' {s : BeaconState preset .hegota} {i : Nat}
    (inside : i < s.balances.data.size) (x : Gwei) :
    balanceSum (s.putBalance i inside x) + s.balances.data[i].toNat = balanceSum s + x.toNat := by
  unfold balanceSum BeaconState.putBalance
  simp only [Array.toList_set, List.map_set]
  have := sum_set_add (l := s.balances.data.toList.map (·.toNat)) (i := i)
    (by simpa using inside) x.toNat
  simpa using this

/-- Replacing a validator keeps the sum of the balances. -/
private theorem balanceSum_putValidator {s : BeaconState preset .hegota} {i : Nat}
    (inside : i < s.validators.data.size) (v : Validator) :
    balanceSum (s.putValidator i inside v) = balanceSum s := rfl

/-- What the moves of the merge keep:

The sizes of the registry and of the balances, and a sum of balances at most the start's. -/
def MergeKept (pre b : BeaconState preset .hegota) : Prop :=
  b.validators.data.size = pre.validators.data.size ∧
    b.balances.data.size = pre.validators.data.size ∧ balanceSum b ≤ balanceSum pre

/-- The order of the caps that the threshold pass reads.

`MIN_ACTIVATION_BALANCE` is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.

That is at most `MAX_EFFECTIVE_BALANCE_PQ`. -/
abbrev MergeCapsOrdered (preset : Preset) : Prop :=
  preset.MIN_ACTIVATION_BALANCE ≤ preset.MAX_EFFECTIVE_BALANCE_ELECTRA ∧
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_PQ

private theorem uint64_min_le_right (a b : UInt64) : min a b ≤ b := by
  rw [UInt64.min_def]
  split
  · assumption
  · exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)

/-- A pass of the third loop succeeds at a recorded position of the registry.

It keeps the sizes and the balances. -/
private theorem raiseThresholdStep_exists_ok (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (targets : List ValidatorIndex) {b : BeaconState preset .hegota}
    {th : Std.TreeMap Nat Gwei} {i : Nat} (t : Gwei)
    (vIn : i.toUInt64.toNat < b.validators.data.size)
    (bIn : i.toUInt64.toNat < b.balances.data.size) :
    ∃ out, raiseThresholdStep targets (b, th) (i, t) = .ok out ∧
      out.1.validators.data.size = b.validators.data.size ∧ out.1.balances = b.balances := by
  unfold raiseThresholdStep
  simp only [getValidator_inside vIn, bind, Except.bind]
  split
  · simp only [getBalance_inside bIn, BeaconState.setValidator, vIn, ↓reduceDIte, pure,
      Except.pure]
    exact ⟨_, rfl, by simp [BeaconState.putValidator], rfl⟩
  · exact ⟨_, rfl, rfl, rfl⟩

/-- A pass of the first loop succeeds at a registration whose validator is in the registry.

It keeps the sizes, the balances and the registrations.

It records thresholds at most `MAX_EFFECTIVE_BALANCE_PQ`. -/
private theorem upgradeCredentialsStep_exists_ok
    (room : 2 ^ 17 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64)
    {b : BeaconState preset .hegota} {th : Std.TreeMap Nat Gwei} {r : ValidatorPQRegistration}
    (vIn : r.validatorIndex.toNat < b.validators.data.size) :
    ∃ out, upgradeCredentialsStep (b, th) r = .ok out ∧
      out.1.validators.data.size = b.validators.data.size ∧ out.1.balances = b.balances ∧
      out.1.validatorPqRegistrations = b.validatorPqRegistrations ∧
      ((∀ (j : Nat) (t : Gwei), th[j]? = some t → j < b.validators.data.size) →
        ∀ (j : Nat) (t : Gwei), out.2[j]? = some t → j < b.validators.data.size) := by
  have pow16 : (2 : Nat) ^ 16 = 65536 := rfl
  have pow17 : (2 : Nat) ^ 17 = 131072 := rfl
  -- The threshold in Gwei fits: at most `2^16` increments, and `2^17` increments fit.
  have prod : r.sweepThreshold.toUInt64.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 ^ 64 := by
    have small : r.sweepThreshold.toUInt64.toNat ≤ 65536 := by
      have := r.sweepThreshold.toNat_lt
      simp only [UInt16.toNat_toUInt64]
      omega
    have := Nat.mul_le_mul_right preset.EFFECTIVE_BALANCE_INCREMENT.toNat small
    omega
  have first : ∃ t, registrationThreshold preset r.sweepThreshold
      b.validators.data[r.validatorIndex.toNat] = .ok t := by
    unfold registrationThreshold
    simp only [liftArith, Uint64.mulChecked_of_lt prod, Except.mapError, bind, Except.bind]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨t, tOk⟩ := first
  have inserted : (∀ (j : Nat) (t : Gwei), th[j]? = some t → j < b.validators.data.size) →
      ∀ (j : Nat) (u : Gwei), (th.insert r.validatorIndex.toNat t)[j]? = some u →
        j < b.validators.data.size := by
    intro held j u found
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · rename_i same
      have same : r.validatorIndex.toNat = j := by simpa using same
      exact same ▸ vIn
    · exact held j u found
  unfold upgradeCredentialsStep
  simp only [getValidator_inside vIn, tOk, bind, Except.bind]
  split
  · refine ⟨_, rfl, rfl, rfl, rfl, ?_⟩
    exact id
  split
  · simp only [BeaconState.setValidator, vIn, ↓reduceDIte]
    split
    · refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · simp [BeaconState.putValidator]
      · rfl
      · rfl
      · exact inserted
    · refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · simp [BeaconState.putValidator]
      · rfl
      · rfl
      · exact id
  · simp only [pure, Except.pure]
    split
    · refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · rfl
      · rfl
      · rfl
      · exact inserted
    · refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · rfl
      · rfl
      · rfl
      · exact id

/-- `mergeConsolidationRegistrations` succeeds where the specification does.

It also needs room for `2^17` increments, where the first loop computes a threshold.

From b2ac52cef the second loop moves at most a source's balance to its target.

`supply` keeps the target's new balance below `2^64`.

`_stored` is no longer read: it bounded the old check's `MAX_EFFECTIVE_BALANCE_PQ + INC`, which
b2ac52cef removes. It stays so that the callers' bundles of premises keep their form. -/
theorem mergeConsolidationRegistrations_exists_ok {pre : BeaconState preset .hegota}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (_stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16)
    (room : 2 ^ 17 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64)
    (matched : BalancesMatch pre)
    (registered : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat < pre.validators.data.size)
    (supply : 2 * balanceSum pre < 2 ^ 64) :
    ∃ merged, mergeConsolidationRegistrations pre = .ok merged := by
  -- Each pair names a source and a target that are registered, so inside the registry.
  have kept : ∀ t ∈ upgradeValidatorRegistrations pre,
      t ∈ (pre.validatorPqRegistrations (by decide)).data := by
    intro t member
    rw [upgradeValidatorRegistrations_eq_filter] at member
    exact (Array.mem_filter.mp member).1
  have inside : ∀ p ∈ getConsolidationTargets pre, p.1.toNat < pre.validators.data.size ∧
      p.2.toNat < pre.validators.data.size := by
    intro p member
    obtain ⟨r, rIn, -, source, -, t, tIn, target⟩ := getConsolidationTargets_mem rfl p member
    exact ⟨source ▸ registered r rIn, target ▸ registered t (kept t tIn)⟩
  -- Each pass of the first loop succeeds and keeps the sizes, balances and registrations.
  have step0 : ∀ st : BeaconState preset .hegota × Std.TreeMap Nat Gwei,
      ∀ r ∈ (upgradeValidatorRegistrations pre).toList,
      (st.1.validators.data.size = pre.validators.data.size ∧ st.1.balances = pre.balances ∧
        st.1.validatorPqRegistrations = pre.validatorPqRegistrations ∧
        ∀ (j : Nat) (t : Gwei), st.2[j]? = some t → j < pre.validators.data.size) →
      ∃ out, upgradeCredentialsStep st r = .ok out ∧
        (out.1.validators.data.size = pre.validators.data.size ∧ out.1.balances = pre.balances ∧
          out.1.validatorPqRegistrations = pre.validatorPqRegistrations ∧
          ∀ (j : Nat) (t : Gwei), out.2[j]? = some t → j < pre.validators.data.size) := by
    rintro ⟨b, th⟩ r member ⟨vs, bs, regs, le⟩
    have within := registered r (kept r (Array.mem_toList_iff.mp member))
    dsimp only at vs
    obtain ⟨out, ok, ovs, obs, oregs, ole⟩ := upgradeCredentialsStep_exists_ok room
      (b := b) (th := th) (r := r) (by omega)
    exact ⟨out, ok, ovs.trans vs, obs.trans bs, oregs.trans regs,
      fun j t found => vs ▸ ole (fun j t found => vs.symm ▸ le j t found) j t found⟩
  obtain ⟨⟨creds, thresholds⟩, credsOk, cvs, cbs, -, thresholdsLe⟩ :=
    foldlM_exists_ok_and _ step0 (pre, ∅)
      ⟨rfl, rfl, rfl, fun j t found => by rw [Std.TreeMap.getElem?_emptyc] at found; cases found⟩
  have credsOk' : upgradeCredentials pre = .ok (creds, thresholds) := by
    unfold upgradeCredentials
    rw [← Array.foldlM_toList]
    exact credsOk
  have frame := upgradeCredentials_frame credsOk'
  generalize hT : getConsolidationTargets pre = targetOf at inside
  -- Each transfer of at most the source's balance succeeds and keeps `MergeKept`.
  have step1 : ∀ b, ∀ p ∈ targetOf, MergeKept pre b → ∀ (a : Gwei)
      (sB : p.1.toNat < b.balances.data.size), a.toNat ≤ (b.balances.data[p.1.toNat]'sB).toNat →
      ∃ out, applyUpgradeConsolidation b p.1 p.2 a = .ok out ∧ MergeKept pre out := by
    rintro b ⟨source, target⟩ member ⟨vs, bs, sum⟩ a sB small
    obtain ⟨src, pos⟩ := inside _ member
    dsimp only at src pos sB small ⊢
    have sIn : source.toNat < b.validators.data.size := vs ▸ src
    -- The target gains at most the sum, below `2^63`, so its balance fits.
    have tB : target.toNat < b.balances.data.size := by rw [bs]; exact pos
    have le1 := balance_le_balanceSum tB
    have le2 := balance_le_balanceSum sB
    have lt : (b.balances.data[target.toNat]'tB).toNat + a.toNat < 2 ^ 64 := by omega
    have inc := (increaseBalance_eq_ok_iff (after := b.putBalance target.toNat tB
      ((b.balances.data[target.toNat]'tB) + a))).mpr ⟨tB, lt, rfl⟩
    have sum1 := balanceSum_increaseBalance inc
    generalize hb1 : b.putBalance target.toNat tB ((b.balances.data[target.toNat]'tB) + a) = b1
      at inc sum1
    -- The source still holds at least `a` after the target's gain.
    have sB1 : source.toNat < b1.balances.data.size := by
      subst hb1; simpa [BeaconState.putBalance] using sB
    have grew : (b.balances.data[source.toNat]'sB).toNat ≤ (b1.balances.data[source.toNat]'sB1).toNat := by
      subst hb1
      simp only [BeaconState.putBalance, Array.getElem_set]
      split
      · rename_i same
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simpa [same] using lt)]
        simp only [same]
        omega
      · exact Nat.le_refl _
    have dec : decreaseBalance b1 source a = .ok (b1.putBalance _ sB1
        (Uint64.saturatingSub (b1.balances.data[source.toNat]'sB1) a)) := by
      simp [decreaseBalance, getBalance_inside sB1, BeaconState.setBalance, sB1, bind,
        Except.bind]
    have sum2 := balanceSum_putBalance' sB1
      (Uint64.saturatingSub (b1.balances.data[source.toNat]'sB1) a)
    rw [Uint64.toNat_saturatingSub] at sum2
    generalize hb2 : b1.putBalance _ sB1
      (Uint64.saturatingSub (b1.balances.data[source.toNat]'sB1) a) = b2 at dec sum2
    have sV : source.toNat < b2.validators.data.size := by
      subst hb2 hb1; simpa [BeaconState.putBalance] using sIn
    have sB2 : source.toNat < b2.balances.data.size := by
      subst hb2; simpa [BeaconState.putBalance] using sB1
    unfold applyUpgradeConsolidation
    simp only [inc, dec, getValidator_inside sV, getBalance_inside sB2, increment, ↓reduceIte,
      bind, Except.bind]
    have kept : ∀ v, MergeKept pre (b2.putValidator source.toNat sV v) := by
      intro v
      refine ⟨?_, ?_, ?_⟩
      · subst hb2 hb1; simpa [BeaconState.putValidator, BeaconState.putBalance] using vs
      · subst hb2 hb1; simpa [BeaconState.putValidator, BeaconState.putBalance] using bs
      · rw [balanceSum_putValidator]
        omega
    split
    · simp only [liftArith, divChecked, slots, ite_false, Except.mapError,
        BeaconState.setValidator, sV, ↓reduceDIte]
      exact ⟨_, rfl, kept _⟩
    · simp only [BeaconState.setValidator, sV, ↓reduceDIte]
      exact ⟨_, rfl, kept _⟩
  -- Each pass of the second loop succeeds: it reads both balances, then skips or moves.
  have capped : ∀ st : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex × Gwei),
      ∀ p ∈ targetOf, MergeKept pre st.1 →
        ∃ out, applyCappedConsolidation thresholds st p = .ok out ∧ MergeKept pre out.1 := by
    rintro ⟨b, acc⟩ ⟨source, target⟩ member kept
    obtain ⟨src, pos⟩ := inside _ member
    obtain ⟨vs, bs, sum⟩ := kept
    dsimp only at src pos vs bs sum ⊢
    by_cases contains : thresholds.contains target.toNat = true
    case neg =>
      have no : thresholds.contains target.toNat = false := Bool.eq_false_iff.mpr contains
      unfold applyCappedConsolidation
      simp only [no, Bool.not_false, ↓reduceIte, pure, Except.pure]
      exact ⟨_, rfl, vs, bs, sum⟩
    have sB : source.toNat < b.balances.data.size := by rw [bs]; exact src
    have tB : target.toNat < b.balances.data.size := by rw [bs]; exact pos
    have sV : source.toNat < b.validators.data.size := by rw [vs]; exact src
    have tV : target.toNat < b.validators.data.size := by rw [vs]; exact pos
    -- A pair with an inactive end is skipped (fe6624861).
    by_cases sActive : isActiveValidator b.validators.data[source.toNat] (getCurrentEpoch b) = true
    case neg =>
      have no := Bool.eq_false_iff.mpr sActive
      unfold applyCappedConsolidation
      simp only [contains, Bool.not_true, Bool.false_eq_true, ↓reduceIte, getValidator_inside sV,
        no, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl, vs, bs, sum⟩
    by_cases tActive : isActiveValidator b.validators.data[target.toNat] (getCurrentEpoch b) = true
    case neg =>
      have no := Bool.eq_false_iff.mpr tActive
      unfold applyCappedConsolidation
      simp only [contains, Bool.not_true, Bool.false_eq_true, ↓reduceIte, getValidator_inside sV,
        getValidator_inside tV, sActive, no, bind, Except.bind, pure, Except.pure]
      exact ⟨_, rfl, vs, bs, sum⟩
    unfold applyCappedConsolidation
    simp only [contains, Bool.not_true, Bool.false_eq_true, ↓reduceIte, getValidator_inside sV,
      getValidator_inside tV, sActive, tActive, getBalance_inside tB, bind, Except.bind]
    split
    · exact ⟨_, rfl, vs, bs, sum⟩
    · -- The amount is at most the source's balance.
      simp only [getBalance_inside sB]
      have small : (min (b.balances.data[source.toNat]'sB)
          (preset.MAX_EFFECTIVE_BALANCE_PQ - b.balances.data[target.toNat]'tB)).toNat ≤
          (b.balances.data[source.toNat]'sB).toNat :=
        UInt64.le_iff_toNat_le.mp Std.min_le_left
      obtain ⟨out, moved, kept⟩ := step1 b (source, target) member ⟨vs, bs, sum⟩ _ sB small
      simp only [moved, pure, Except.pure]
      exact ⟨_, rfl, kept⟩
  have credsKept : MergeKept pre creds := ⟨cvs, by rw [cbs]; exact matched, by
    unfold balanceSum; rw [cbs]; exact Nat.le_refl _⟩
  obtain ⟨⟨first, applied⟩, cappedFold, vs, bs, -⟩ :=
    foldlM_exists_ok_and (fun st => MergeKept pre st.1) (fun st p member => capped st p member)
      (creds, []) (show MergeKept pre creds from credsKept)
  obtain ⟨applied', -, -, -, moved⟩ := foldlM_applyCappedConsolidation_ok cappedFold
  -- Each pass of the third loop succeeds at a recorded position, inside the registry.
  have step : ∀ st : BeaconState preset .hegota × Std.TreeMap Nat Gwei,
      ∀ e ∈ thresholds.toList,
      (st.1.validators.data.size = pre.validators.data.size ∧
        st.1.balances.data.size = pre.validators.data.size) →
      ∃ out, raiseThresholdStep (applied.map (·.2.1)) st e = .ok out ∧
        (out.1.validators.data.size = pre.validators.data.size ∧
          out.1.balances.data.size = pre.validators.data.size) := by
    rintro ⟨b, th⟩ ⟨i, t⟩ member ⟨bvs, bbs⟩
    have recorded := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp member
    have inRange := thresholdsLe i t recorded
    dsimp only at bvs bbs
    have index : i.toUInt64.toNat ≤ i := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      exact Nat.mod_le _ _
    obtain ⟨out, ok, ovs, obs⟩ := raiseThresholdStep_exists_ok increment (applied.map (·.2.1)) t
      (b := b) (th := th) (i := i) (by omega) (by omega)
    exact ⟨out, ok, by omega, by rw [obs]; exact bbs⟩
  obtain ⟨⟨second, out⟩, settled, -⟩ := foldlM_exists_ok_and _ step (first, thresholds) ⟨vs, bs⟩
  refine ⟨second, mergeConsolidationRegistrations_eq_ok.mpr ⟨out, ?_⟩⟩
  unfold processValidatorPqRegistrations raiseThresholds
  simp only [credsOk', frame.2.2.1, hT, cappedFold, bind, Except.bind]
  exact settled

/-! ## What the merge keeps -/

/-- Two Heze states with registries of one size and the same registrations.

The effective balances of the second keep a bound when those of the first do. -/
def MergeKeeps (cap : Gwei) (a b : BeaconState preset .hegota) : Prop :=
  a.validators.data.size = b.validators.data.size ∧
    a.validatorPqRegistrations = b.validatorPqRegistrations ∧
    ((∀ v ∈ b.validators.data, v.effectiveBalance ≤ cap) →
      ∀ v ∈ a.validators.data, v.effectiveBalance ≤ cap)

private theorem mergeKeeps_trans {cap : Gwei} {a b c : BeaconState preset .hegota}
    (first : MergeKeeps cap a b) (second : MergeKeeps cap b c) : MergeKeeps cap a c :=
  ⟨first.1.trans second.1, first.2.1.trans second.2.1, fun capped => first.2.2 (second.2.2 capped)⟩

private theorem mergeKeeps_setBalance {cap : Gwei} {s t : BeaconState preset .hegota}
    {i : ValidatorIndex} {x : Gwei} (set : s.setBalance i x = .ok t) : MergeKeeps cap t s := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact ⟨rfl, rfl, id⟩

private theorem mergeKeeps_increaseBalance {cap : Gwei} {s t : BeaconState preset .hegota}
    {i : ValidatorIndex} {x : Gwei} (computed : increaseBalance s i x = .ok t) :
    MergeKeeps cap t s := by
  obtain ⟨_, set⟩ := increaseBalance_ok computed
  exact mergeKeeps_setBalance set

private theorem mergeKeeps_decreaseBalance {cap : Gwei} {s t : BeaconState preset .hegota}
    {i : ValidatorIndex} {x : Gwei} (computed : decreaseBalance s i x = .ok t) :
    MergeKeeps cap t s := by
  unfold decreaseBalance at computed
  simp only [bind_ok_iff] at computed
  obtain ⟨_, -, set⟩ := computed
  exact mergeKeeps_setBalance set

/-- Writing a validator keeps `MergeKeeps` when its effective balance is within the bound.

It also does when that is at most the effective balance of the validator it replaces. -/
private theorem mergeKeeps_setValidator {cap : Gwei} {s t : BeaconState preset .hegota}
    {i : ValidatorIndex} {v w : Validator} (found : s.validators.data[i.toNat]? = some v)
    (set : s.setValidator i w = .ok t)
    (within : w.effectiveBalance ≤ cap ∨ w.effectiveBalance ≤ v.effectiveBalance) :
    MergeKeeps cap t s := by
  obtain ⟨_, rfl⟩ := setValidator_ok set
  refine ⟨by simp [BeaconState.putValidator], rfl, fun capped u member => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact capped u old
  · rcases within with le | le
    · exact le
    · exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp le)
        (UInt64.le_iff_toNat_le.mp (capped v (Array.mem_of_getElem? found))))

/-- The merge keeps the size of the registry and the registrations (spec 50179bbb9).

Take the caps ordered and every effective balance of `pre` at most `MAX_EFFECTIVE_BALANCE_PQ`.

Then every one of the merged state is too.

A source's falls to at most its remainder in whole increments, and any other registered
validator's is lowered.

A target's is its balance in whole increments, capped by a maximum of at most the PQ cap. -/
theorem mergeConsolidationRegistrations_keeps (ordered : MergeCapsOrdered preset)
    {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    merged.validators.data.size = pre.validators.data.size ∧
      (merged.validatorPqRegistrations (by decide)).data =
        (pre.validatorPqRegistrations (by decide)).data ∧
      ((∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) →
        ∀ v ∈ merged.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) := by
  obtain ⟨creds, thresholds, first, credsOk, -, firstFold, secondFold⟩ :=
    mergeConsolidationRegistrations_ok ok
  -- A write of the first or third loop keeps the bound.
  have write : ∀ {base : BeaconState preset .hegota} {targets : List ValidatorIndex}
      {registered : Array ValidatorPQRegistration} (b : BeaconState preset .hegota) i v w b',
      MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ b base → getValidator b i = .ok v →
      b.setValidator i w = .ok b' → ThresholdWrite targets registered b i v w →
      MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ b' base := by
    rintro base targets registered b i v w b' kept vOk set ⟨-, eb, -⟩
    refine mergeKeeps_trans (mergeKeeps_setValidator (getValidator_eq_ok_iff.mp vOk) set ?_) kept
    rcases eb with same | ⟨m, mLe, -, (⟨-, capped⟩ | ⟨_, _, _, target⟩)⟩
    · exact .inr (by rw [same]; exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _))
    · exact .inr (by rw [capped]; exact Std.min_le_left)
    · exact .inl (by rw [target]; exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans
        (UInt64.le_iff_toNat_le.mp (uint64_min_le_right _ _))
        (UInt64.le_iff_toNat_le.mp (mLe ordered))))
  have zero := upgradeCredentials_invariant (targets := [])
    (fun b => MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ b pre)
    (fun b i v w b' _ kept vOk set written => write b i v w b' kept vOk set written)
    ⟨rfl, rfl, id⟩ credsOk
  have one : MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ first pre :=
    (applyUpgradeConsolidations_invariant
      (fun b => MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ b pre)
      (fun _ _ _ _ _ _ sv bal _ _ _ kept inc dec found _ _ set =>
        -- A source's effective balance only falls.
        mergeKeeps_trans (mergeKeeps_setValidator (getValidator_eq_ok_iff.mp found) set
          (.inr (by unfold sourceRecord; split <;> exact Std.min_le_left)))
          (mergeKeeps_trans (mergeKeeps_decreaseBalance dec)
            (mergeKeeps_trans (mergeKeeps_increaseBalance inc) kept)))
      zero.1 firstFold).1
  obtain ⟨out, secondFold⟩ := secondFold
  have two : MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ merged first :=
    (raiseThresholds_invariant zero.2.2
      (fun b => MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ b first)
      (fun b i v w b' _ kept vOk set written => write b i v w b' kept vOk set written)
      (⟨rfl, rfl, id⟩ : MergeKeeps _ first first) secondFold).1
  obtain ⟨size, regs, capped⟩ := mergeKeeps_trans two one
  refine ⟨size, ?_, capped⟩
  simp only [regs]

end EthLib.Consensus
