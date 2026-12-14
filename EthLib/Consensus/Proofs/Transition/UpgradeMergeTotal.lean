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

/-- The count of increments of a cap at most `MAX_EFFECTIVE_BALANCE_PQ` fits 16 bits. -/
private theorem count_lt_of_le
    (stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16)
    {m : Gwei} (le : m.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat) :
    ¬ 2 ^ 16 ≤ (m / preset.EFFECTIVE_BALANCE_INCREMENT).toNat := by
  have pq := UInt64.lt_iff_toNat_lt.mp stored
  have h65 : ((2 : UInt64) ^ 16).toNat = 65536 := by decide
  rw [UInt64.toNat_div, h65] at pq
  rw [UInt64.toNat_div]
  have := Nat.div_le_div_right (c := preset.EFFECTIVE_BALANCE_INCREMENT.toNat) le
  have p16 : (2 : Nat) ^ 16 = 65536 := rfl
  omega

/-- Storing a cap at most `MAX_EFFECTIVE_BALANCE_PQ` succeeds. -/
private theorem storeUpgradeMaxEffectiveBalance_exists_ok
    (stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0) (v : Validator) {m : Gwei}
    (le : m.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat) :
    ∃ c, storeUpgradeMaxEffectiveBalance preset v m = .ok c := by
  have small := count_lt_of_le stored le
  rw [UInt64.toNat_div] at small
  unfold storeUpgradeMaxEffectiveBalance
  simp [increment, small, pure, Except.pure]

/-- A pass of the third loop succeeds at a position of the registry.

It keeps the sizes and the balances. -/
private theorem upgradeValidatorStep_exists_ok
    (stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (limitLt : preset.MAX_EFFECTIVE_BALANCE_PQ.toNat + preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 ^ 64)
    (targets : List ValidatorIndex) {thresholds : Std.TreeMap Nat Gwei}
    (thresholdsLe : ∀ (j : Nat) (t : Gwei), thresholds[j]? = some t → t.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat)
    {b : BeaconState preset .hegota} {i : Nat}
    (vIn : i.toUInt64.toNat < b.validators.data.size)
    (bIn : i.toUInt64.toNat < b.balances.data.size) :
    ∃ out, upgradeValidatorStep targets thresholds b i = .ok out ∧
      out.validators.data.size = b.validators.data.size ∧ out.balances = b.balances := by
  have zeroLe : (0 : Gwei).toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := Nat.zero_le _
  obtain ⟨c0, c0Ok⟩ := storeUpgradeMaxEffectiveBalance_exists_ok stored increment
    b.validators.data[i.toUInt64.toNat] zeroLe
  unfold upgradeValidatorStep
  simp only [getValidator_inside vIn, bind, Except.bind]
  split
  · exact ⟨_, rfl, rfl, rfl⟩
  split
  · simp only [c0Ok, BeaconState.setValidator, vIn, ↓reduceDIte]
    exact ⟨_, rfl, by simp [BeaconState.putValidator], rfl⟩
  rename_i t found
  have tLe := thresholdsLe _ t found
  have sumLt : t.toNat + preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64 := by omega
  simp only [getBalance_inside bIn, liftArith, Uint64.addChecked_of_lt sumLt, Except.mapError]
  have raisedLe : (if t + preset.EFFECTIVE_BALANCE_INCREMENT < b.balances.data[i.toUInt64.toNat] then
      min (b.balances.data[i.toUInt64.toNat] - b.balances.data[i.toUInt64.toNat] %
        preset.EFFECTIVE_BALANCE_INCREMENT) preset.MAX_EFFECTIVE_BALANCE_PQ else t).toNat ≤
      preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
    split
    · exact UInt64.le_iff_toNat_le.mp (by rw [UInt64.min_def]; split <;> first | assumption |
        exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _))
    · exact tLe
  obtain ⟨c, cOk⟩ := storeUpgradeMaxEffectiveBalance_exists_ok stored increment
    b.validators.data[i.toUInt64.toNat] raisedLe
  simp only [cOk, BeaconState.setValidator, vIn, ↓reduceDIte]
  exact ⟨_, rfl, by simp [BeaconState.putValidator], rfl⟩

/-- A pass of the first loop succeeds at a registration whose validator is in the registry.

It keeps the sizes, the balances and the registrations, and records thresholds at most
`MAX_EFFECTIVE_BALANCE_PQ`. -/
private theorem upgradeCredentialsStep_exists_ok (ordered : MergeCapsOrdered preset)
    (room : 2 ^ 17 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64)
    {b : BeaconState preset .hegota} {th : Std.TreeMap Nat Gwei} {r : ValidatorPQRegistration}
    (vIn : r.validatorIndex.toNat < b.validators.data.size) :
    ∃ out, upgradeCredentialsStep (b, th) r = .ok out ∧
      out.1.validators.data.size = b.validators.data.size ∧ out.1.balances = b.balances ∧
      out.1.validatorPqRegistrations = b.validatorPqRegistrations ∧
      ((∀ (j : Nat) (t : Gwei), th[j]? = some t → t.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat) →
        ∀ (j : Nat) (t : Gwei), out.2[j]? = some t → t.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat) := by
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
  have first : ∃ t, upgradeThresholdMax preset r.sweepThreshold
      b.validators.data[r.validatorIndex.toNat] = .ok t := by
    unfold upgradeThresholdMax
    simp only [liftArith, Uint64.mulChecked_of_lt prod, Except.mapError, bind, Except.bind]
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨t, tOk⟩ := first
  have tLe := UInt64.le_iff_toNat_le.mp (upgradeThresholdMax_le ordered tOk)
  have inserted : (∀ (j : Nat) (t : Gwei), th[j]? = some t → t.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat) →
      ∀ (j : Nat) (u : Gwei), (th.insert r.validatorIndex.toNat t)[j]? = some u →
        u.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat := by
    intro held j u found
    rw [Std.TreeMap.getElem?_insert] at found
    split at found
    · simp only [Option.some.injEq] at found
      subst found
      exact tLe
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

From spec 50179bbb9 it also needs the caps ordered and room for `2^17` increments.

The loop over the validators reads both.

From ad64fb622 the first loop adds a source's balance to its target's, and the cap to an increment.

`supply` keeps the first sum below `2^64`, and `stored` with `room` keeps the second there. -/
theorem mergeConsolidationRegistrations_exists_ok {pre : BeaconState preset .hegota}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16)
    (ordered : MergeCapsOrdered preset)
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
        ∀ (j : Nat) (t : Gwei), st.2[j]? = some t → t.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat) →
      ∃ out, upgradeCredentialsStep st r = .ok out ∧
        (out.1.validators.data.size = pre.validators.data.size ∧ out.1.balances = pre.balances ∧
          out.1.validatorPqRegistrations = pre.validatorPqRegistrations ∧
          ∀ (j : Nat) (t : Gwei), out.2[j]? = some t → t.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_PQ.toNat) := by
    rintro ⟨b, th⟩ r member ⟨vs, bs, regs, le⟩
    have within := registered r (kept r (Array.mem_toList_iff.mp member))
    obtain ⟨out, ok, ovs, obs, oregs, ole⟩ := upgradeCredentialsStep_exists_ok ordered room
      (b := b) (th := th) (r := r) (by dsimp only at vs; omega)
    exact ⟨out, ok, ovs.trans vs, obs.trans bs, oregs.trans regs, ole le⟩
  obtain ⟨⟨creds, thresholds⟩, credsOk, cvs, cbs, -, thresholdsLe⟩ :=
    foldlM_exists_ok_and _ step0 (pre, ∅)
      ⟨rfl, rfl, rfl, fun j t found => by rw [Std.TreeMap.getElem?_emptyc] at found; cases found⟩
  have credsOk' : upgradeCredentials pre = .ok (creds, thresholds) := by
    unfold upgradeCredentials
    rw [← Array.foldlM_toList]
    exact credsOk
  have frame := upgradeCredentials_frame credsOk'
  generalize hT : getConsolidationTargets pre = targetOf at inside
  -- Each move succeeds and keeps `MergeKept`.
  have step1 : ∀ b, ∀ p ∈ targetOf, MergeKept pre b →
      ∃ out, applyUpgradeConsolidation b p.1 p.2 = .ok out ∧ MergeKept pre out := by
    rintro b ⟨source, target⟩ member ⟨vs, bs, sum⟩
    obtain ⟨src, pos⟩ := inside _ member
    dsimp only at src pos ⊢
    have sIn : source.toNat < b.validators.data.size := vs ▸ src
    unfold applyUpgradeConsolidation
    simp only [liftArith, divChecked, slots, ite_false, Except.mapError, bind, Except.bind]
    -- The move: both balances are at most the sum, below `2^63`, so their sum fits.
    have sB : source.toNat < b.balances.data.size := by rw [bs]; exact src
    have tB : target.toNat < b.balances.data.size := by rw [bs]; exact pos
    have le1 := balance_le_balanceSum tB
    have le2 := balance_le_balanceSum sB
    have lt : (b.balances.data[target.toNat]'tB).toNat +
        (b.balances.data[source.toNat]'sB).toNat < 2 ^ 64 := by omega
    have inc := (increaseBalance_eq_ok_iff (after := b.putBalance target.toNat tB
      ((b.balances.data[target.toNat]'tB) + (b.balances.data[source.toNat]'sB)))).mpr
      ⟨tB, lt, rfl⟩
    simp only [getBalance_inside sB, inc]
    have sum1 := balanceSum_increaseBalance inc
    -- The source's balance after the move is at least the balance it had.
    have sB1 : source.toNat < (b.putBalance target.toNat tB
        ((b.balances.data[target.toNat]'tB) +
          (b.balances.data[source.toNat]'sB))).balances.data.size := by
      simpa [BeaconState.putBalance] using sB
    have grew : (b.balances.data[source.toNat]'sB).toNat ≤
        ((b.putBalance target.toNat tB ((b.balances.data[target.toNat]'tB) +
          (b.balances.data[source.toNat]'sB))).balances.data[source.toNat]'sB1).toNat := by
      simp only [BeaconState.putBalance, Array.getElem_set]
      split
      · rename_i same
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simpa [same] using lt)]
        simp only [same]
        omega
      · exact Nat.le_refl _
    generalize hb1 : b.putBalance target.toNat tB
      ((b.balances.data[target.toNat]'tB) + (b.balances.data[source.toNat]'sB)) = b1
      at sum1 sB1 grew ⊢
    have setB : b1.setBalance source 0 = .ok (b1.putBalance _ sB1 0) := by
      simp [BeaconState.setBalance, sB1]
    simp only [setB]
    have sum2 := balanceSum_putBalance' sB1 0
    have sV : source.toNat < (b1.putBalance _ sB1 0).validators.data.size := by
      subst hb1; simpa [BeaconState.putBalance] using sIn
    simp only [getValidator_inside sV, BeaconState.setValidator, sV, ↓reduceDIte]
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · subst hb1; simpa [BeaconState.putValidator, BeaconState.putBalance] using vs
    · subst hb1; simpa [BeaconState.putValidator, BeaconState.putBalance] using bs
    · show balanceSum (BeaconState.putValidator _ _ _ _) ≤ _
      rw [balanceSum_putValidator]
      simp only [UInt64.toNat_zero, Nat.add_zero] at sum2
      omega
  -- `MAX_EFFECTIVE_BALANCE_PQ` is below `2^16` increments, so the limit of the check fits.
  have limitLt : preset.MAX_EFFECTIVE_BALANCE_PQ.toNat +
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64 := by
    have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
      have : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≠ 0 := fun h =>
        increment (UInt64.toNat_inj.mp (by simpa using h))
      omega
    have st := UInt64.lt_iff_toNat_lt.mp stored
    have h65 : ((2 : UInt64) ^ 16).toNat = 65536 := by decide
    rw [UInt64.toNat_div, h65] at st
    have := (Nat.div_lt_iff_lt_mul incPos).mp st
    have pow17 : (2 : Nat) ^ 17 = 131072 := rfl
    omega
  -- Each pass of the first loop succeeds: it checks two sums that fit, then skips or moves.
  have capped : ∀ st : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex),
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
    have le1 := balance_le_balanceSum tB
    have le2 := balance_le_balanceSum sB
    have lt : (b.balances.data[source.toNat]'sB).toNat +
        (b.balances.data[target.toNat]'tB).toNat < 2 ^ 64 := by omega
    unfold applyCappedConsolidation
    simp only [contains, Bool.not_true, Bool.false_eq_true, ↓reduceIte, getBalance_inside sB,
      getBalance_inside tB, liftArith, Uint64.addChecked_of_lt lt,
      Uint64.addChecked_of_lt limitLt, Except.mapError, bind, Except.bind]
    split
    · exact ⟨_, rfl, vs, bs, sum⟩
    · obtain ⟨out, moved, kept⟩ := step1 b (source, target) member ⟨vs, bs, sum⟩
      simp only [moved, pure, Except.pure]
      exact ⟨_, rfl, kept⟩
  have credsKept : MergeKept pre creds := ⟨cvs, by rw [cbs]; exact matched, by
    unfold balanceSum; rw [cbs]; exact Nat.le_refl _⟩
  obtain ⟨⟨first, applied⟩, cappedFold, vs, bs, -⟩ :=
    foldlM_exists_ok_and (fun st => MergeKept pre st.1) (fun st p member => capped st p member)
      (creds, []) (show MergeKept pre creds from credsKept)
  obtain ⟨applied', -, -, -, moved⟩ := foldlM_applyCappedConsolidation_ok cappedFold
  -- Each pass of the loop over the validators succeeds at a position of the registry.
  have step : ∀ b : BeaconState preset .hegota, ∀ i ∈ List.range first.validators.data.size,
      (b.validators.data.size = pre.validators.data.size ∧
        b.balances.data.size = pre.validators.data.size) →
      ∃ out, upgradeValidatorStep (applied.map (·.2)) thresholds b i = .ok out ∧
        (out.validators.data.size = pre.validators.data.size ∧
          out.balances.data.size = pre.validators.data.size) := by
    intro b i member ⟨bvs, bbs⟩
    have inRange := List.mem_range.mp member
    dsimp only at vs bs
    have index : i.toUInt64.toNat ≤ i := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']
      exact Nat.mod_le _ _
    obtain ⟨out, ok, ovs, obs⟩ := upgradeValidatorStep_exists_ok stored increment limitLt
      (applied.map (·.2)) thresholdsLe (b := b) (i := i) (by omega) (by omega)
    exact ⟨out, ok, by omega, by rw [obs]; exact bbs⟩
  obtain ⟨second, settled, -⟩ := foldlM_exists_ok_and _ step first ⟨vs, bs⟩
  unfold mergeConsolidationRegistrations registrationPass
  simp only [credsOk', frame.2.2.1, hT, cappedFold, bind, Except.bind]
  exact ⟨_, settled⟩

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

A source's falls to 0, and any other registered validator's is lowered.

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
      (fun _ _ _ _ _ _ _ _ _ _ kept _ inc zero found set =>
        mergeKeeps_trans (mergeKeeps_setValidator (getValidator_eq_ok_iff.mp found) set
          (.inl (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))))
          (mergeKeeps_trans (mergeKeeps_setBalance zero)
            (mergeKeeps_trans (mergeKeeps_increaseBalance inc) kept)))
      zero.1 firstFold).1
  have two : MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ merged first :=
    (registrationPass_invariant zero.2.2
      (fun b => MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ b first)
      (fun b i v w b' _ kept vOk set written => write b i v w b' kept vOk set written)
      (⟨rfl, rfl, id⟩ : MergeKeeps _ first first) secondFold).1
  obtain ⟨size, regs, capped⟩ := mergeKeeps_trans two one
  refine ⟨size, ?_, capped⟩
  simp only [regs]

end EthLib.Consensus
