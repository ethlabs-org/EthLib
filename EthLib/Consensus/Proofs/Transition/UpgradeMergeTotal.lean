module

public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.UpgradePq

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

/-- The Heze maximum of a validator is at most `MAX_EFFECTIVE_BALANCE_PQ`. -/
private theorem getMaxEffectiveBalance_le (ordered : MergeCapsOrdered preset) (v : Validator) :
    getMaxEffectiveBalance preset v ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
  unfold getMaxEffectiveBalance
  split
  · exact ordered.2
  · exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans (UInt64.le_iff_toNat_le.mp ordered.1)
      (UInt64.le_iff_toNat_le.mp ordered.2))

/-- The first maximum of the threshold pass is at most `MAX_EFFECTIVE_BALANCE_PQ`. -/
private theorem upgradeThresholdMax_le (ordered : MergeCapsOrdered preset)
    {b : BeaconState preset .hegota} {r : ValidatorPQRegistration} {m : Gwei}
    (ok : upgradeThresholdMax b r = .ok m) : m ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
  unfold upgradeThresholdMax at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨threshold, -, ok⟩ := ok
  by_cases out : (decide (threshold < preset.MIN_ACTIVATION_BALANCE) ||
      decide (threshold > preset.MAX_EFFECTIVE_BALANCE_PQ)) = true
  · simp only [out, ↓reduceIte, bind_ok_iff, pure, Except.pure] at ok
    obtain ⟨v, -, eq⟩ := ok
    simp only [Except.ok.injEq] at eq
    subst eq
    exact getMaxEffectiveBalance_le ordered v
  · simp only [out, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at out
    exact UInt64.not_lt.mp out.2

/-- The maximum that the threshold pass returns is at most `MAX_EFFECTIVE_BALANCE_PQ`. -/
theorem getUpgradeMaxEffectiveBalance_le (ordered : MergeCapsOrdered preset)
    {b : BeaconState preset .hegota} {r : ValidatorPQRegistration} {m : Gwei}
    (ok : getUpgradeMaxEffectiveBalance b r = .ok m) : m ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
  unfold getUpgradeMaxEffectiveBalance at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨first, firstOk, balance, -, raised, -, ok⟩ := ok
  by_cases lt : raised < balance
  · by_cases zero : preset.EFFECTIVE_BALANCE_INCREMENT = 0
    · simp [lt, zero, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at ok
    simp [lt, zero, pure, Except.pure] at ok
    subst ok
    exact uint64_min_le_right _ _
  · simp [lt, pure, Except.pure] at ok
    subst ok
    exact upgradeThresholdMax_le ordered firstOk

/-- The threshold pass succeeds at a validator of the registry.

Its maximum is at most `MAX_EFFECTIVE_BALANCE_PQ`. -/
private theorem getUpgradeMaxEffectiveBalance_exists_ok (ordered : MergeCapsOrdered preset)
    (stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (room : 2 ^ 17 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64)
    {b : BeaconState preset .hegota} {r : ValidatorPQRegistration}
    (vIn : r.validatorIndex.toNat < b.validators.data.size)
    (bIn : r.validatorIndex.toNat < b.balances.data.size) :
    ∃ m, getUpgradeMaxEffectiveBalance b r = .ok m := by
  have incPos : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    have : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≠ 0 := fun h =>
      increment (UInt64.toNat_inj.mp (by simpa using h))
    omega
  have pow16 : (2 : Nat) ^ 16 = 65536 := rfl
  have pow17 : (2 : Nat) ^ 17 = 131072 := rfl
  -- The threshold in Gwei fits: fewer than `2^16` increments.
  have prod : r.sweepThreshold.toUInt64.toNat * preset.EFFECTIVE_BALANCE_INCREMENT.toNat <
      2 ^ 64 := by
    have small : r.sweepThreshold.toUInt64.toNat ≤ 65536 := by
      have := r.sweepThreshold.toNat_lt
      simp only [UInt16.toNat_toUInt64]
      omega
    have := Nat.mul_le_mul_right preset.EFFECTIVE_BALANCE_INCREMENT.toNat small
    omega
  have first : ∃ m, upgradeThresholdMax b r = .ok m := by
    unfold upgradeThresholdMax
    simp only [liftArith, Uint64.mulChecked_of_lt prod, Except.mapError, bind, Except.bind]
    split
    · simp [getValidator_inside vIn, pure, Except.pure]
    · exact ⟨_, rfl⟩
  obtain ⟨m, mOk⟩ := first
  have mLe := UInt64.le_iff_toNat_le.mp (upgradeThresholdMax_le ordered mOk)
  -- `MAX_EFFECTIVE_BALANCE_PQ` is below `2^16` increments, so one more increment fits.
  have pqLt : preset.MAX_EFFECTIVE_BALANCE_PQ.toNat <
      65536 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    have st := UInt64.lt_iff_toNat_lt.mp stored
    have h65 : ((2 : UInt64) ^ 16).toNat = 65536 := by decide
    rw [UInt64.toNat_div, h65] at st
    have := (Nat.div_lt_iff_lt_mul incPos).mp st
    omega
  have sumLt : m.toNat + preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64 := by omega
  unfold getUpgradeMaxEffectiveBalance
  simp only [mOk, getBalance_inside bIn, liftArith, Uint64.addChecked_of_lt sumLt, Except.mapError,
    bind, Except.bind]
  split
  · simp [pure, Except.pure]
  · exact ⟨_, rfl⟩

/-- A write of one registration succeeds at a validator of the registry.

It keeps the sizes and the registrations. -/
private theorem upgradeRegistrationStep_exists_ok (ordered : MergeCapsOrdered preset)
    (stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (room : 2 ^ 17 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat < 2 ^ 64)
    (targets : List ValidatorIndex) {b : BeaconState preset .hegota} {r : ValidatorPQRegistration}
    (vIn : r.validatorIndex.toNat < b.validators.data.size)
    (bIn : r.validatorIndex.toNat < b.balances.data.size) :
    ∃ out, upgradeRegistrationStep targets b r = .ok out ∧
      out.validators.data.size = b.validators.data.size ∧ out.balances = b.balances ∧
      out.validatorPqRegistrations = b.validatorPqRegistrations := by
  obtain ⟨m, mOk⟩ := getUpgradeMaxEffectiveBalance_exists_ok ordered stored increment room vIn bIn
  have mLe := UInt64.le_iff_toNat_le.mp (getUpgradeMaxEffectiveBalance_le ordered mOk)
  -- The count of increments of the maximum fits 16 bits.
  have small : ¬ 2 ^ 16 ≤ (m / preset.EFFECTIVE_BALANCE_INCREMENT).toNat := by
    have pq := UInt64.lt_iff_toNat_lt.mp stored
    have h65 : ((2 : UInt64) ^ 16).toNat = 65536 := by decide
    rw [UInt64.toNat_div, h65] at pq
    rw [UInt64.toNat_div]
    have := Nat.div_le_div_right (c := preset.EFFECTIVE_BALANCE_INCREMENT.toNat) mLe
    have p16 : (2 : Nat) ^ 16 = 65536 := rfl
    omega
  have store : ∀ v : Validator,
      ∃ c, storeUpgradeMaxEffectiveBalance preset v m = .ok c := by
    intro v
    unfold storeUpgradeMaxEffectiveBalance
    split
    · simp [pure, Except.pure]
    · exact ⟨_, rfl⟩
  obtain ⟨c, cOk⟩ := store (upgradeCompoundingCredentials b.validators.data[r.validatorIndex.toNat])
  unfold upgradeRegistrationStep
  simp only [getValidator_inside vIn, mOk, cOk, bind, Except.bind]
  split
  · simp only [getBalance_inside bIn, pure, Except.pure, BeaconState.setValidator, vIn,
      ↓reduceDIte]
    exact ⟨_, rfl, by simp [BeaconState.putValidator], rfl, rfl⟩
  · simp only [pure, Except.pure, BeaconState.setValidator, vIn, ↓reduceDIte]
    exact ⟨_, rfl, by simp [BeaconState.putValidator], rfl, rfl⟩

/-- `mergeConsolidationRegistrations` succeeds where the specification does.

From spec 50179bbb9 it also needs the caps ordered and room for `2^17` increments.

The threshold pass reads both.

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
    obtain ⟨r, rIn, -, source, -, t, tIn, target, -⟩ := getConsolidationTargets_mem rfl p member
    exact ⟨source ▸ registered r rIn, target ▸ registered t (kept t tIn)⟩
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
        ∃ out, applyCappedConsolidation st p = .ok out ∧ MergeKept pre out.1 := by
    rintro ⟨b, acc⟩ ⟨source, target⟩ member kept
    obtain ⟨src, pos⟩ := inside _ member
    obtain ⟨vs, bs, sum⟩ := kept
    dsimp only at src pos vs bs sum ⊢
    have sB : source.toNat < b.balances.data.size := by rw [bs]; exact src
    have tB : target.toNat < b.balances.data.size := by rw [bs]; exact pos
    have le1 := balance_le_balanceSum tB
    have le2 := balance_le_balanceSum sB
    have lt : (b.balances.data[source.toNat]'sB).toNat +
        (b.balances.data[target.toNat]'tB).toNat < 2 ^ 64 := by omega
    unfold applyCappedConsolidation
    simp only [getBalance_inside sB, getBalance_inside tB, liftArith, Uint64.addChecked_of_lt lt,
      Uint64.addChecked_of_lt limitLt, Except.mapError, bind, Except.bind]
    split
    · exact ⟨_, rfl, vs, bs, sum⟩
    · obtain ⟨out, moved, kept⟩ := step1 b (source, target) member ⟨vs, bs, sum⟩
      simp only [moved, pure, Except.pure]
      exact ⟨_, rfl, kept⟩
  obtain ⟨⟨first, applied⟩, cappedFold, vs, bs, -⟩ :=
    foldlM_exists_ok_and (fun st => MergeKept pre st.1) (fun st p member => capped st p member)
      (pre, []) (show MergeKept pre pre from ⟨rfl, matched, Nat.le_refl _⟩)
  obtain ⟨applied', -, -, moved⟩ := foldlM_applyCappedConsolidation_ok cappedFold
  -- The moves keep the registrations.
  have regs : first.validatorPqRegistrations = pre.validatorPqRegistrations :=
    (applyUpgradeConsolidations_invariant (fun b => b.validatorPqRegistrations =
      pre.validatorPqRegistrations) (fun _ _ _ _ _ _ _ _ _ _ held _ inc zero _ set => by
        obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp inc
        obtain ⟨_, rfl⟩ := setBalance_ok zero
        obtain ⟨_, rfl⟩ := setValidator_ok set
        exact held) rfl moved).1
  -- Each write of a registration succeeds and keeps the sizes.
  have step2 : ∀ b : BeaconState preset .hegota, ∀ r ∈ (upgradeValidatorRegistrations first).toList,
      (b.validators.data.size = pre.validators.data.size ∧
        b.balances.data.size = pre.validators.data.size) →
      ∃ out, upgradeRegistrationStep (applied.map (·.2)) b r = .ok out ∧
        (out.validators.data.size = pre.validators.data.size ∧
          out.balances.data.size = pre.validators.data.size) := by
    intro b r member ⟨bvs, bbs⟩
    have rIn : r ∈ (pre.validatorPqRegistrations (by decide)).data := by
      have := Array.mem_toList_iff.mp member
      rw [upgradeValidatorRegistrations_eq_filter] at this
      have := (Array.mem_filter.mp this).1
      rwa [regs] at this
    have within := registered r rIn
    obtain ⟨out, ok, ovs, obs, -⟩ := upgradeRegistrationStep_exists_ok ordered stored increment
      room (applied.map (·.2)) (b := b) (r := r) (by omega) (by omega)
    exact ⟨out, ok, by omega, by rw [obs]; exact bbs⟩
  obtain ⟨second, settled, -⟩ := foldlM_exists_ok_and _ step2 first ⟨vs, bs⟩
  unfold mergeConsolidationRegistrations
  simp only [hT, cappedFold, bind, Except.bind]
  rw [← Array.foldlM_toList]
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
  obtain ⟨first, -, firstFold, secondFold⟩ := mergeConsolidationRegistrations_ok ok
  have one : MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ first pre :=
    (applyUpgradeConsolidations_invariant
      (fun b => MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ b pre)
      (fun _ _ _ _ _ _ _ _ _ _ kept _ inc zero found set =>
        mergeKeeps_trans (mergeKeeps_setValidator (getValidator_eq_ok_iff.mp found) set
          (.inl (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _))))
          (mergeKeeps_trans (mergeKeeps_setBalance zero)
            (mergeKeeps_trans (mergeKeeps_increaseBalance inc) kept)))
      ⟨rfl, rfl, id⟩ firstFold).1
  have two : MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ merged first := by
    refine foldlM_ok_invariant (fun b => MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ b first) ?_
      (⟨rfl, rfl, id⟩ : MergeKeeps _ first first) secondFold
    intro b r b' kept step
    obtain ⟨v, m, w, vOk, mOk, set, -, eb⟩ := upgradeRegistrationStep_ok step
    have mLe := getUpgradeMaxEffectiveBalance_le ordered mOk
    refine mergeKeeps_trans (mergeKeeps_setValidator (getValidator_eq_ok_iff.mp vOk) set ?_) kept
    rcases eb with ⟨-, capped⟩ | ⟨_, _, _, target⟩
    · exact .inr (by rw [capped]; exact Std.min_le_left)
    · exact .inl (by rw [target]; exact UInt64.le_iff_toNat_le.mpr (Nat.le_trans
        (UInt64.le_iff_toNat_le.mp (uint64_min_le_right _ _)) (UInt64.le_iff_toNat_le.mp mLe)))
  obtain ⟨size, regs, capped⟩ := mergeKeeps_trans two one
  refine ⟨size, ?_, capped⟩
  simp only [regs]

end EthLib.Consensus
