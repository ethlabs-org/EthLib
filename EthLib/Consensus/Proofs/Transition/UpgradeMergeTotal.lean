module

public import EthLib.Consensus.Proofs.Transition.Operations
public import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# The merge of consolidation entries succeeds

`mergeConsolidationRegistrations` fails only where the specification fails: on a generic preset
(`SLOTS_PER_EPOCH = 0`, a zero increment, a count of increments that needs more than 16 bits),
at a registration that names no validator, or when a balance moved to a target overflows.

A move never raises the sum of the balances, so a sum below `2^63` keeps every move below `2^64`,
even for a source that is its own target.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset}

/-- A fold succeeds and keeps an invariant when each step from a state with the invariant
succeeds and keeps it. -/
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

/-- What the first loop of the merge keeps: the sizes of the registry and of the balances, a sum
of balances at most the start's, and targets inside the registry. -/
def MergeKept (pre : BeaconState preset .hegota)
    (acc : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex)) : Prop :=
  acc.1.validators.data.size = pre.validators.data.size ∧
    acc.1.balances.data.size = pre.validators.data.size ∧
    balanceSum acc.1 ≤ balanceSum pre ∧
    ∀ p ∈ acc.2, p.2.toNat < pre.validators.data.size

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
  -- Each pass of the first loop succeeds and keeps `MergeKept`.
  have step1 : ∀ (epoch : Epoch) (keys : List ValidatorIndex) acc,
      ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data.toList, MergeKept pre acc →
        ∃ out, mergeConsolidationEntry epoch keys acc r = .ok out ∧ MergeKept pre out := by
    rintro epoch keys ⟨b, t⟩ r member ⟨vs, bs, sum, targets⟩
    dsimp only at vs bs sum targets
    have src : r.validatorIndex.toNat < pre.validators.data.size :=
      registered r (Array.mem_toList_iff.mp member)
    unfold mergeConsolidationEntry
    dsimp only
    by_cases key : isPqConsolidation r.pqData = false
    · exact ⟨(b, t), by simp [key, pure, Except.pure], vs, bs, sum, targets⟩
    have cons : isPqConsolidation r.pqData = true := by simpa using key
    cases found : findValidatorByPubkey b (pqConsolidationTarget r.pqData) with
    | none => exact ⟨(b, t), by simp [cons, pure, Except.pure], vs, bs, sum, targets⟩
    | some position =>
      have pos : position.val < pre.validators.data.size := vs ▸ position.isLt
      have fits : position.val < 2 ^ 64 := Nat.lt_of_lt_of_le pos room
      have targetOk : liftArith (ofNatChecked position.val) =
          (.ok (UInt64.ofNatLT position.val fits) : Except AccessorError UInt64) := by
        simp [liftArith, ofNatChecked, ofNat?, fits, Except.mapError]
      have tNat : (UInt64.ofNatLT position.val fits).toNat = position.val := rfl
      have tIn : (UInt64.ofNatLT position.val fits).toNat < b.validators.data.size := by
        rw [tNat]; exact position.isLt
      have sIn : r.validatorIndex.toNat < b.validators.data.size := vs ▸ src
      simp only [cons, targetOk, getValidator_inside tIn, getValidator_inside sIn,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]
      -- A guard that fails returns the state as it was.
      split
      · exact ⟨(b, t), rfl, vs, bs, sum, targets⟩
      split
      · exact ⟨(b, t), rfl, vs, bs, sum, targets⟩
      split
      · exact ⟨(b, t), rfl, vs, bs, sum, targets⟩
      -- The move: both balances are at most the sum, below `2^63`, so their sum fits.
      generalize UInt64.ofNatLT position.val fits = target at tNat tIn ⊢
      have sB : r.validatorIndex.toNat < b.balances.data.size := by rw [bs]; exact src
      have tB : target.toNat < b.balances.data.size := by rw [bs, tNat]; exact pos
      have le1 := balance_le_balanceSum tB
      have le2 := balance_le_balanceSum sB
      have lt : (b.balances.data[target.toNat]'tB).toNat +
          (b.balances.data[r.validatorIndex.toNat]'sB).toNat < 2 ^ 64 := by omega
      have inc := (increaseBalance_eq_ok_iff (after := b.putBalance target.toNat tB
        ((b.balances.data[target.toNat]'tB) + (b.balances.data[r.validatorIndex.toNat]'sB)))).mpr
        ⟨tB, lt, rfl⟩
      simp only [getBalance_inside sB, inc]
      have sum1 := balanceSum_increaseBalance inc
      -- The source's balance after the move is at least the balance it had.
      have sB1 : r.validatorIndex.toNat < (b.putBalance target.toNat tB
          ((b.balances.data[target.toNat]'tB) + (b.balances.data[r.validatorIndex.toNat]'sB))).balances.data.size := by
        simpa [BeaconState.putBalance] using sB
      have grew : (b.balances.data[r.validatorIndex.toNat]'sB).toNat ≤
          ((b.putBalance target.toNat tB ((b.balances.data[target.toNat]'tB) +
            (b.balances.data[r.validatorIndex.toNat]'sB))).balances.data[r.validatorIndex.toNat]'sB1).toNat := by
        simp only [BeaconState.putBalance, Array.getElem_set]
        split
        · rename_i same
          have lt' := lt
          simp only [same] at lt'
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simpa [same] using lt)]
          simp only [same]
          omega
        · exact Nat.le_refl _
      generalize hb1 : b.putBalance target.toNat tB
        ((b.balances.data[target.toNat]'tB) + (b.balances.data[r.validatorIndex.toNat]'sB)) = b1
        at sum1 sB1 grew ⊢
      have setB : b1.setBalance r.validatorIndex 0 = .ok (b1.putBalance _ sB1 0) := by
        simp [BeaconState.setBalance, sB1]
      simp only [setB]
      have sum2 := balanceSum_putBalance' sB1 0
      have sV : r.validatorIndex.toNat < (b1.putBalance _ sB1 0).validators.data.size := by
        subst hb1; simpa [BeaconState.putBalance] using sIn
      simp only [BeaconState.setValidator, sV, ↓reduceDIte, pure, Except.pure]
      refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
      · subst hb1; simpa [BeaconState.putValidator, BeaconState.putBalance] using vs
      · subst hb1; simpa [BeaconState.putValidator, BeaconState.putBalance] using bs
      · show balanceSum (BeaconState.putValidator _ _ _ _) ≤ _
        rw [balanceSum_putValidator]
        simp only [UInt64.toNat_zero, Nat.add_zero] at sum2
        omega
      · intro p member
        rcases List.mem_append.mp member with old | new
        · exact targets p (List.mem_filter.mp old).1
        · rw [List.mem_singleton.mp new]; dsimp only; rw [tNat]; exact pos
  -- Each pass of the second loop succeeds and keeps the sizes.
  have step2 : ∀ ts : List ValidatorIndex, (∀ x ∈ ts, x.toNat < pre.validators.data.size) →
      ∀ b : BeaconState preset .hegota, ∀ x ∈ ts,
        (b.validators.data.size = pre.validators.data.size ∧
          b.balances.data.size = pre.validators.data.size) →
        ∃ out, setTargetEffectiveBalance b x = .ok out ∧
          (out.validators.data.size = pre.validators.data.size ∧
            out.balances.data.size = pre.validators.data.size) := by
    intro ts bound b x member ⟨vs, bs⟩
    have xV : x.toNat < b.validators.data.size := vs ▸ bound x member
    have xB : x.toNat < b.balances.data.size := bs ▸ bound x member
    have small : ¬ (2 ^ 16 ≤ preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT) :=
      UInt64.not_le.mpr stored
    unfold setTargetEffectiveBalance
    simp only [getBalance_inside xB, getValidator_inside xV, increment, ↓reduceIte, small,
      BeaconState.setValidator, xV, ↓reduceDIte, bind, Except.bind]
    split
    · exact ⟨_, rfl, by simpa [BeaconState.putValidator] using vs,
        by simpa [BeaconState.putValidator] using bs⟩
    · exact ⟨_, rfl, by simpa [BeaconState.putValidator] using vs,
        by simpa [BeaconState.putValidator] using bs⟩
  unfold mergeConsolidationRegistrations
  simp only [liftArith, divChecked, slots, ite_false, Except.mapError, bind, Except.bind]
  obtain ⟨⟨first, t⟩, folded, vs, bs, -, targets⟩ :=
    foldlM_exists_ok_and (MergeKept pre)
      (step1 (pre.slot / preset.SLOTS_PER_EPOCH)
        (((pre.validatorPqRegistrations (by decide)).data.toList.filter
          (!isPqConsolidation ·.pqData)).map (·.validatorIndex)))
      (pre, []) ⟨rfl, matched, Nat.le_refl _, by simp⟩
  dsimp only at vs bs targets
  simp only [folded]
  obtain ⟨second, set, -⟩ := foldlM_exists_ok_and _ (step2 ((t.map (·.2)).eraseDups)
    (fun x member => by
      obtain ⟨p, inT, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp member)
      exact targets p inT)) first ⟨vs, bs⟩
  simp only [set, pure, Except.pure]
  exact ⟨_, rfl⟩

/-! ## What the merge keeps -/

private theorem uint64_min_le_right (a b : UInt64) : min a b ≤ b := by
  rw [UInt64.min_def]
  split
  · assumption
  · exact UInt64.le_iff_toNat_le.mpr (Nat.le_refl _)

/-- Two Heze states with registries of one size and the same registrations, whose effective
balances, in the second, keep a bound when the first does. -/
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

/-- The merge keeps the size of the registry, and the registrations until its last step, which
drops the consolidation entries. With every effective balance of `pre` at most
`MAX_EFFECTIVE_BALANCE_PQ`, every one of the merged state is too: a source's falls to 0, and a
target's is its balance in whole increments up to `MAX_EFFECTIVE_BALANCE_PQ`. -/
theorem mergeConsolidationRegistrations_keeps {pre merged : BeaconState preset .hegota}
    (ok : mergeConsolidationRegistrations pre = .ok merged) :
    merged.validators.data.size = pre.validators.data.size ∧
      (merged.validatorPqRegistrations (by decide)).data =
        (pre.validatorPqRegistrations (by decide)).data.filter (!isPqConsolidation ·.pqData) ∧
      ((∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) →
        ∀ v ∈ merged.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ) := by
  unfold mergeConsolidationRegistrations at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨epoch, -, ok⟩ := ok
  obtain ⟨⟨first, targetOf⟩, firstFold, ok⟩ := ok
  obtain ⟨second, secondFold, ok⟩ := ok
  simp only [pure, Except.pure, Except.ok.injEq] at ok
  subst ok
  have one : MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ first pre := by
    refine foldlM_ok_invariant
      (fun (bt : BeaconState preset .hegota × List (ValidatorIndex × ValidatorIndex)) =>
        MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ bt.1 pre) ?_ (b := (pre, [])) ⟨rfl, rfl, id⟩
      firstFold
    intro ⟨b, t⟩ registration ⟨b', t'⟩ kept step
    unfold mergeConsolidationEntry at step
    dsimp only at kept step ⊢
    repeat' first
      | (simp only [bind_ok_iff] at step)
      | (split at step)
      | (obtain ⟨_, _, step⟩ := step)
    all_goals first
      | exact kept
      | exact mergeKeeps_trans (mergeKeeps_setValidator (by assumption)
            (UInt64.le_iff_toNat_le.mpr (Nat.zero_le _)))
          (mergeKeeps_trans (mergeKeeps_setBalance (by assumption))
            (mergeKeeps_trans (mergeKeeps_increaseBalance (by assumption)) kept))
  have two : MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ second first := by
    refine foldlM_ok_invariant (fun b => MergeKeeps preset.MAX_EFFECTIVE_BALANCE_PQ b first) ?_
      (⟨rfl, rfl, id⟩ : MergeKeeps _ first first) secondFold
    intro b target b' kept step
    unfold setTargetEffectiveBalance at step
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
