module

public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# The merge of consolidation entries succeeds

`mergeConsolidationRegistrations` fails only where the specification fails:

- on a generic preset, with `SLOTS_PER_EPOCH = 0` when a source moves;
- on a generic preset, with a zero increment;
- on a generic preset, with a count of increments that needs more than 16 bits;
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

/-- `mergeConsolidationRegistrations` succeeds where the specification does. -/
theorem mergeConsolidationRegistrations_exists_ok {pre : BeaconState preset .hegota}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (increment : preset.EFFECTIVE_BALANCE_INCREMENT ≠ 0)
    (stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16)
    (matched : BalancesMatch pre) (room : pre.validators.data.size ≤ 2 ^ 64)
    (registered : ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.validatorIndex.toNat < pre.validators.data.size)
    (supply : 2 * balanceSum pre < 2 ^ 64) :
    ∃ merged, mergeConsolidationRegistrations pre = .ok merged := by
  -- Each entry is read on `pre`.
  --
  -- Its target is a position of the registry, its source a registered validator.
  have step0 : ∀ (acc : List (ValidatorIndex × ValidatorIndex)),
      ∀ r ∈ mergeConsolidationEntries pre, True →
        ∃ out, consolidationTargetStep pre (mergeKeyHolders pre) acc r = .ok out ∧ True := by
    intro acc r member _
    have src : r.validatorIndex.toNat < pre.validators.data.size :=
      registered r (Array.mem_toList_iff.mp (List.mem_filter.mp member).1)
    unfold consolidationTargetStep
    cases found : findLastValidatorByPubkey pre (pqConsolidationTarget r.pqData) with
    | none => exact ⟨acc, rfl, trivial⟩
    | some position =>
      have fits : position.val < 2 ^ 64 := Nat.lt_of_lt_of_le position.isLt room
      have targetOk : liftArith (ofNatChecked position.val) =
          (.ok (UInt64.ofNatLT position.val fits) : Except AccessorError UInt64) := by
        simp [liftArith, ofNatChecked, ofNat?, fits, Except.mapError]
      have tIn : (UInt64.ofNatLT position.val fits).toNat < pre.validators.data.size :=
        position.isLt
      simp only [targetOk, getValidator_inside tIn, getValidator_inside src, bind, Except.bind]
      repeat' split
      all_goals exact ⟨_, rfl, trivial⟩
  obtain ⟨targetOf, targets, -⟩ := foldlM_exists_ok_and (fun _ => True) step0 [] trivial
  have inside := getConsolidationTargets_mem targets
  -- Each move succeeds and keeps `MergeKept`.
  have step1 : ∀ b, ∀ p ∈ targetOf, MergeKept pre b →
      ∃ out, applyUpgradeConsolidation b p.1 p.2 = .ok out ∧ MergeKept pre out := by
    rintro b ⟨source, target⟩ member ⟨vs, bs, sum⟩
    obtain ⟨src, pos, -, -⟩ := inside _ member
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
  -- Each pass of the settling succeeds and keeps the sizes.
  have step2 : ∀ ts : List ValidatorIndex, (∀ x ∈ ts, x.toNat < pre.validators.data.size) →
      ∀ b : BeaconState preset .hegota, ∀ x ∈ ts,
        (b.validators.data.size = pre.validators.data.size ∧
          b.balances.data.size = pre.validators.data.size) →
        ∃ out, settleConsolidationTarget b x = .ok out ∧
          (out.validators.data.size = pre.validators.data.size ∧
            out.balances.data.size = pre.validators.data.size) := by
    intro ts bound b x member ⟨vs, bs⟩
    have xV : x.toNat < b.validators.data.size := vs ▸ bound x member
    have xB : x.toNat < b.balances.data.size := bs ▸ bound x member
    have small : ¬ (2 ^ 16 ≤ preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT) :=
      UInt64.not_le.mpr stored
    unfold settleConsolidationTarget
    simp only [getBalance_inside xB, getValidator_inside xV, increment, ↓reduceIte, small,
      BeaconState.setValidator, xV, ↓reduceDIte, bind, Except.bind]
    split
    · exact ⟨_, rfl, by simpa [BeaconState.putValidator] using vs,
        by simpa [BeaconState.putValidator] using bs⟩
    · exact ⟨_, rfl, by simpa [BeaconState.putValidator] using vs,
        by simpa [BeaconState.putValidator] using bs⟩
  obtain ⟨first, moved, vs, bs, -⟩ :=
    foldlM_exists_ok_and (MergeKept pre) (fun b p member => step1 b p member) pre
      ⟨rfl, matched, Nat.le_refl _⟩
  obtain ⟨second, settled, -⟩ := foldlM_exists_ok_and _ (step2 ((targetOf.map (·.2)).eraseDups)
    (fun x member => by
      obtain ⟨p, inT, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp member)
      exact (inside p inT).2.1)) first ⟨vs, bs⟩
  unfold mergeConsolidationRegistrations
  simp only [getConsolidationTargets, targets, moved, settled, bind, Except.bind, pure,
    Except.pure]
  exact ⟨_, rfl⟩

/-! ## What the merge keeps -/

private theorem uint64_min_le_right (a b : UInt64) : min a b ≤ b := by
  rw [UInt64.min_def]
  split
  · assumption
  · exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)

/-- Take two Heze states with registries of one size and the same registrations.

When every effective balance of the second keeps a bound, so does every one of the first. -/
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

/-- Writing a validator whose effective balance is within the bound keeps `MergeKeeps`. -/
private theorem mergeKeeps_setValidator {cap : Gwei} {s t : BeaconState preset .hegota}
    {i : ValidatorIndex} {w : Validator} (set : s.setValidator i w = .ok t)
    (within : w.effectiveBalance ≤ cap) : MergeKeeps cap t s := by
  obtain ⟨_, rfl⟩ := setValidator_ok set
  refine ⟨by simp [BeaconState.putValidator], rfl, fun capped v member => ?_⟩
  simp only [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set] at member
  rcases Array.mem_or_eq_of_mem_set member with old | rfl
  · exact capped v old
  · exact within

/-- The merge keeps the size of the registry.

It keeps the registrations until its last step, which drops the consolidation entries.

Let every effective balance of `pre` be at most `MAX_EFFECTIVE_BALANCE_PQ`.

Then every one of the merged state is too.

A source's falls to 0.

A target's is its balance in whole increments up to `MAX_EFFECTIVE_BALANCE_PQ`. -/
theorem mergeConsolidationRegistrations_keeps {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    merged.validators.data.size = pre.validators.data.size ∧
      (merged.validatorPqRegistrations (by decide)).data =
        (pre.validatorPqRegistrations (by decide)).data.filter (!isPqConsolidation ·.pqData) ∧
      ((∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) →
        ∀ v ∈ merged.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) := by
  obtain ⟨targetOf, first, second, -, firstFold, secondFold, rfl⟩ :=
    mergeConsolidationRegistrations_ok ok
  have one : MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ first pre :=
    (applyUpgradeConsolidations_invariant
      (fun b => MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ b pre)
      (fun _ _ _ _ _ _ _ _ _ _ kept _ inc zero _ set =>
        mergeKeeps_trans (mergeKeeps_setValidator set (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)))
          (mergeKeeps_trans (mergeKeeps_setBalance zero)
            (mergeKeeps_trans (mergeKeeps_increaseBalance inc) kept)))
      ⟨rfl, rfl, id⟩ firstFold).1
  have two : MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ second first := by
    refine foldlM_ok_invariant (fun b => MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ b first) ?_
      (⟨rfl, rfl, id⟩ : MergeKeeps _ first first) secondFold
    intro b target b' kept step
    unfold settleConsolidationTarget at step
    repeat' first
      | (simp only [bind_ok_iff] at step)
      | (split at step)
      | (obtain ⟨_, _, step⟩ := step)
    all_goals first
      | exact absurd step (by simp [throw, throwThe, MonadExceptOf.throw])
      | exact mergeKeeps_trans (mergeKeeps_setValidator step
          (by simpa [setMaxEffectiveBalance] using uint64_min_le_right _ _)) kept
      | exact mergeKeeps_trans (mergeKeeps_setValidator step (uint64_min_le_right _ _)) kept
  obtain ⟨size, regs, capped⟩ := mergeKeeps_trans two one
  refine ⟨size, ?_, capped⟩
  simp only [regs]

end EthLib.Consensus
