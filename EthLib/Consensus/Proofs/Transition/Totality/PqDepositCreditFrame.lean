module

public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.PqDeposits

/-!
# Fields preserved by a successful PQ pending deposit
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz PqDeposits

variable {preset : Preset} {fork : Base.Fork} {s t : BeaconState preset fork}

private def record (v : Validator) := (v.effectiveBalance, v.withdrawalCredentials)

private def fields (s : BeaconState preset fork) :=
  (s.validators.data.map record, s.balances, s.previousEpochParticipation,
    s.currentEpochParticipation, s.inactivityScores, s.pendingConsolidations, s.slot,
    s.slashings, s.historicalRoots, s.historicalSummaries)

private theorem put_fields {i : Nat} (h : i < s.validators.data.size) (v : Validator)
    (same : record v = record s.validators.data[i]) :
    fields (s.putValidator i h v) = fields s := by
  simp [fields, BeaconState.putValidator, same]
  apply Array.ext (by simp)
  intro j hj hk
  by_cases eq : i = j <;> simp [Array.getElem_set, eq]

private theorem set_fields {i : ValidatorIndex} {v w : Validator}
    (read : getValidator s i = .ok v) (set : s.setValidator i w = .ok t)
    (same : record w = record v) : fields t = fields s := by
  obtain ⟨h, rfl⟩ := setValidator_ok set
  obtain ⟨_, rfl⟩ := Array.getElem?_eq_some_iff.mp (getValidator_eq_ok_iff.mp read)
  exact put_fields h w same

private theorem schedule_fields {e : .pectra ≤ fork} {i : ValidatorIndex}
    {rate amount epoch forkEpoch : UInt64} {path : Admission}
    (ok : schedule rate s e i amount path forkEpoch = .ok (t, epoch)) : fields t = fields s := by
  obtain ⟨⟨mid, _⟩, moved, rest⟩ := bind_ok_iff.mp ok
  have step : fields mid = fields s := by
    simp only [moveToActiveValidator, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at moved
    obtain ⟨_, _, ⟨_, _⟩, _, old, found, _, set, rfl, _⟩ := moved
    exact (set_fields (set := set) found rfl).trans rfl
  cases path with
  | fromReserve => cases rest; exact step
  | newValidator =>
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨old, found, _, _, _, set, rfl, _⟩ := rest
    exact (set_fields found set rfl).trans step

private theorem replacement_fields {e : .pectra ≤ fork} {i : ValidatorIndex}
    {rate amount forkEpoch : UInt64} {path : Admission} {won : Bool}
    (ok : replaceSmallest rate s e i amount path forkEpoch = .ok (t, won)) :
    fields t = fields s := by
  unfold replaceSmallest at ok
  split at ok
  · cases ok; rfl
  split at ok
  · rename_i old j chosen
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨⟨mid, epoch⟩, booked, _, set, rfl, _⟩ := ok
    have step := schedule_fields booked
    obtain ⟨h, rfl⟩ := setValidatorAt_ok set
    apply Eq.trans (put_fields h _ _) step
    have regs := congrArg Prod.fst step
    change mid.validators.data.map record = s.validators.data.map record at regs
    have atJ := congrArg (fun a : Array _ => a[j]?) regs
    change record old = record mid.validators.data[j]
    simpa [Array.getElem?_map, (replacementTarget_best chosen).1, h] using atJ.symm
  · cases ok; rfl

private def Credit (s t : BeaconState preset fork) (amount : Gwei) : Prop :=
  BalancesMatch t ∧ ParticipationMatches t ∧ InactivityScoresMatch t ∧ EffectiveBalancesCapped t ∧
    s.validators.data.size ≤ t.validators.data.size ∧
    t.validators.data.size ≤ s.validators.data.size + 1 ∧
    balanceSum t ≤ balanceSum s + amount.toNat ∧
    effectiveBalanceSum t ≤ effectiveBalanceSum s + amount.toNat ∧
    (∀ e : .pectra ≤ fork, t.pendingConsolidations e = s.pendingConsolidations e) ∧
    t.slot = s.slot

private theorem Credit.of_fields {u : BeaconState preset fork} {amount : Gwei}
    (credit : Credit s t amount) (eq : fields u = fields t) : Credit s u amount := by
  simp only [fields, Prod.mk.injEq] at eq
  obtain ⟨regs, bal, prev, curr, scores, pending, slot, -⟩ := eq
  have size := congrArg Array.size regs
  simp only [Array.size_map] at size
  have eff := congrArg (fun a : Array (Gwei × Bytes32) => (a.toList.map (·.1.toNat)).sum) regs
  simp only [Array.toList_map, List.map_map, Function.comp_def, record] at eff
  change effectiveBalanceSum u = effectiveBalanceSum t at eff
  obtain ⟨m, p, a, cap, lo, hi, b, e, c, sl⟩ := credit
  refine ⟨by simpa only [BalancesMatch, bal, size] using m, ?_, ?_, ?_, size ▸ lo, size ▸ hi,
    by simpa only [balanceSum, bal] using b, eff ▸ e, fun h => pending ▸ c h, slot.trans sl⟩
  · intro h; simpa only [prev, curr, size] using p h
  · intro h; simpa only [scores, size] using a h
  · intro v mem
    have member : record v ∈ t.validators.data.map record := regs ▸ Array.mem_map_of_mem mem
    obtain ⟨w, hw, same⟩ := Array.mem_map.mp member
    have bound := cap w hw
    cases w; cases v
    simp only [record, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact bound

/-- What a credit leaves of the history and of the effective balances.

The slashed balances, the historical roots and the historical summaries stay.

Each validator afterwards is one before, up to its record, or has at most the amount.

Each position of the registry before keeps its effective balance. -/
private def Kin (s t : BeaconState preset fork) (amount : Gwei) : Prop :=
  (t.slashings = s.slashings ∧ t.historicalRoots = s.historicalRoots ∧
    t.historicalSummaries = s.historicalSummaries) ∧
  (∀ v ∈ t.validators.data, (∃ w ∈ s.validators.data, record v = record w) ∨
    v.effectiveBalance ≤ amount) ∧
  ∀ (p : Nat) (w : Validator), s.validators.data[p]? = some w →
    ∃ v : Validator, t.validators.data[p]? = some v ∧ v.effectiveBalance = w.effectiveBalance

private theorem Kin.of_fields {u : BeaconState preset fork} {amount : Gwei}
    (kin : Kin s t amount) (eq : fields u = fields t) : Kin s u amount := by
  simp only [fields, Prod.mk.injEq] at eq
  obtain ⟨regs, -, -, -, -, -, -, slashings, roots, summaries⟩ := eq
  refine ⟨⟨slashings.trans kin.1.1, roots.trans kin.1.2.1, summaries.trans kin.1.2.2⟩, ?_, ?_⟩
  · intro v mem
    have member : record v ∈ t.validators.data.map record := regs ▸ Array.mem_map_of_mem mem
    obtain ⟨w, hw, same⟩ := Array.mem_map.mp member
    rcases kin.2.1 w hw with ⟨x, hx, eq⟩ | small
    · exact Or.inl ⟨x, hx, same.symm.trans eq⟩
    · have balance := congrArg Prod.fst same
      simp only [record] at balance
      exact Or.inr (balance ▸ small)
  · intro p w found
    obtain ⟨v, foundT, eff⟩ := kin.2.2 p w found
    have at_p := congrArg (·[p]?) regs
    simp only [Array.getElem?_map, foundT] at at_p
    cases h : u.validators.data[p]? with
    | none => simp [h] at at_p
    | some x =>
      simp only [h, Option.map_some, Option.some.injEq] at at_p
      have balance := congrArg Prod.fst at_p
      simp only [record] at balance
      exact ⟨x, rfl, balance.trans eff⟩

private theorem kin_add {d : PendingDeposit}
    (ok : addValidatorToRegistry s d.pubkey d.withdrawalCredentials d.amount = .ok t) :
    Kin s t d.amount := by
  have small : (getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials
      d.amount).effectiveBalance ≤ d.amount := UInt64.le_trans Std.min_le_left
    (UInt64.sub_le (Base.Uint64.mod_le _ _))
  have pushed := addValidatorToRegistry_validators_eq_push ok
  refine ⟨addValidatorToRegistry_history ok, fun v mem => ?_, fun p w found => ?_⟩
  · rw [pushed] at mem
    rcases Array.mem_push.mp mem with old | rfl
    · exact Or.inl ⟨v, old, rfl⟩
    · exact Or.inr small
  · have inside := (Array.getElem?_eq_some_iff.mp found).1
    exact ⟨w, by rw [pushed, Array.getElem?_push]; simp [Nat.ne_of_lt inside, found], rfl⟩

private theorem credit_add {d : PendingDeposit} (altair : .altair ≤ fork)
    (ok : addValidatorToRegistry s d.pubkey d.withdrawalCredentials d.amount = .ok t)
    (m : BalancesMatch s) (p : ParticipationMatches s) (a : InactivityScoresMatch s)
    (c : EffectiveBalancesCapped s) : Credit s t d.amount := by
  obtain ⟨vs, bs⟩ := addValidatorToRegistry_push ok m
  have size : t.validators.data.size = s.validators.data.size + 1 := by rw [vs, Array.size_push]
  let new := getValidatorFromDeposit preset fork d.pubkey d.withdrawalCredentials d.amount
  have small : new.effectiveBalance ≤ d.amount := UInt64.le_trans Std.min_le_left
    (UInt64.sub_le (Base.Uint64.mod_le _ _))
  refine ⟨balancesMatch_addValidatorToRegistry ok m, ?_, ?_, ?_, by omega, by omega,
    by simp [balanceSum, bs], ?_, ?_, addValidatorToRegistry_slot ok⟩
  · simp only [addValidatorToRegistry, altair, ↓reduceDIte, addValidatorToRegistryAltair,
      liftAccessor_ok, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨i, index, _, _, _, _, _, pr, _, cu, _, _, rfl⟩ := ok
    have endIndex := (getIndexForNewValidator_ok_iff.mp index).2
    intro h
    obtain ⟨one, two⟩ := p h
    exact ⟨(setOrAppendList_size pr).trans (by rw [one, endIndex, ite_eq_left rfl, size]),
      (setOrAppendList_size cu).trans (by rw [two, endIndex, ite_eq_left rfl, size])⟩
  · simp only [addValidatorToRegistry, altair, ↓reduceDIte, addValidatorToRegistryAltair,
      liftAccessor_ok, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨i, index, _, _, _, _, _, _, _, _, _, sc, rfl⟩ := ok
    intro h
    exact (setOrAppendList_size sc).trans (by rw [a h, (getIndexForNewValidator_ok_iff.mp index).2,
      ite_eq_left rfl, size])
  · intro v mem; rw [vs] at mem
    rcases Array.mem_push.mp mem with old | rfl
    · exact c v old
    · exact Std.min_le_right
  · simp only [effectiveBalanceSum, vs, Array.toList_push, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]
    exact Nat.add_le_add_left (UInt64.le_iff_toNat_le.mp small) _
  · simp only [addValidatorToRegistry, altair, ↓reduceDIte, addValidatorToRegistryAltair,
      liftAccessor_ok, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := ok
    exact fun _ => rfl

/-- A successful PQ pending deposit grows the registry by at most one validator.

The effective balances stay capped.

Neither balance sum grows by more than the deposit, even if its top-up bids the whole balance.
-/
theorem applyPendingDepositPq_prefix_fields {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} {pq : .pq ≤ fork} {d : PendingDeposit}
    (ok : applyPendingDepositPq config checks s pq d = .ok t)
    (matched : BalancesMatch s) (sized : ParticipationMatches s)
    (scored : InactivityScoresMatch s) (capped : EffectiveBalancesCapped s) :
    BalancesMatch t ∧ ParticipationMatches t ∧ InactivityScoresMatch t ∧ EffectiveBalancesCapped t ∧
    s.validators.data.size ≤ t.validators.data.size ∧
    t.validators.data.size ≤ s.validators.data.size + 1 ∧
    balanceSum t ≤ balanceSum s + d.amount.toNat ∧
    effectiveBalanceSum t ≤ effectiveBalanceSum s + d.amount.toNat ∧
    (∀ e : .pectra ≤ fork, t.pendingConsolidations e = s.pendingConsolidations e) ∧
    t.slot = s.slot := by
  change Credit s t d.amount
  unfold applyPendingDepositPq at ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨i, _, top⟩ := ok
    unfold applyTopUp at top
    obtain ⟨u, raised, rest⟩ := bind_ok_iff.mp top
    obtain ⟨v, _, rest⟩ := bind_ok_iff.mp rest
    have credit : Credit s u d.amount := by
      have sum := balanceSum_increaseBalance raised
      have m := balancesMatch_of_sameSizes (sameSizes_increaseBalance raised) matched
      obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      exact ⟨m, sized, scored, capped, Nat.le_refl _, Nat.le_succ _, Nat.le_of_eq sum,
        Nat.le_add_right _ _, fun _ => rfl, rfl⟩
    dsimp only at rest
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, _, _, _, ⟨_, _⟩, replaced, rfl⟩ := rest
      exact credit.of_fields (replacement_fields replaced)
    · cases rest; exact credit
  · obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp ok
    cases creates
    · cases rest
      exact ⟨matched, sized, scored, capped, Nat.le_refl _, Nat.le_succ _, Nat.le_add_right _ _,
        Nat.le_add_right _ _, fun _ => rfl, rfl⟩
    simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨i, _, added, add, v, found, branch⟩ := rest
    have credit := credit_add (d := d) (Nat.le_trans (by decide) pq) add matched sized scored capped
    split at branch
    · simp only [bind_ok_iff, liftAccessor_ok] at branch
      obtain ⟨_, _, ⟨scheduled, won⟩, replace, finish⟩ := branch
      cases won
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, liftAccessor_ok] at finish
        obtain ⟨_, _, set⟩ := finish
        exact credit.of_fields (set_fields found set rfl)
      · cases finish
        exact credit.of_fields (replacement_fields (t := scheduled) replace)
    · simp only [bind_ok_iff, liftAccessor_ok] at branch
      obtain ⟨_, _, set⟩ := branch
      exact credit.of_fields (set_fields found set rfl)

/-- A successful PQ pending deposit keeps the history and the effective balances. -/
private theorem applyPendingDepositPq_kin {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} {pq : .pq ≤ fork} {d : PendingDeposit}
    (ok : applyPendingDepositPq config checks s pq d = .ok t) : Kin s t d.amount := by
  unfold applyPendingDepositPq at ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨i, _, top⟩ := ok
    unfold applyTopUp at top
    obtain ⟨u, raised, rest⟩ := bind_ok_iff.mp top
    obtain ⟨v, _, rest⟩ := bind_ok_iff.mp rest
    have kin : Kin s u d.amount := by
      obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      exact ⟨⟨rfl, rfl, rfl⟩, fun v mem => Or.inl ⟨v, mem, rfl⟩, fun p w h => ⟨w, h, rfl⟩⟩
    dsimp only at rest
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨_, _, _, _, ⟨_, _⟩, replaced, rfl⟩ := rest
      exact kin.of_fields (replacement_fields replaced)
    · cases rest; exact kin
  · obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp ok
    cases creates
    · cases rest
      exact ⟨⟨rfl, rfl, rfl⟩, fun v mem => Or.inl ⟨v, mem, rfl⟩, fun p w h => ⟨w, h, rfl⟩⟩
    simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
    obtain ⟨i, _, added, add, v, found, branch⟩ := rest
    have kin := kin_add (d := d) add
    split at branch
    · simp only [bind_ok_iff, liftAccessor_ok] at branch
      obtain ⟨_, _, ⟨scheduled, won⟩, replace, finish⟩ := branch
      cases won
      · simp only [Bool.false_eq_true, ↓reduceIte, bind_ok_iff, liftAccessor_ok] at finish
        obtain ⟨_, _, set⟩ := finish
        exact kin.of_fields (set_fields found set rfl)
      · cases finish
        exact kin.of_fields (replacement_fields (t := scheduled) replace)
    · simp only [bind_ok_iff, liftAccessor_ok] at branch
      obtain ⟨_, _, set⟩ := branch
      exact kin.of_fields (set_fields found set rfl)

/-- A successful PQ pending deposit keeps the slashed balances and the historical roots.

It also keeps the historical summaries. -/
theorem applyPendingDepositPq_history {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} {pq : .pq ≤ fork} {d : PendingDeposit}
    (ok : applyPendingDepositPq config checks s pq d = .ok t) :
    t.slashings = s.slashings ∧ t.historicalRoots = s.historicalRoots ∧
      t.historicalSummaries = s.historicalSummaries :=
  (applyPendingDepositPq_kin ok).1

/-- A successful PQ pending deposit keeps each effective balance below a bound.

The bound must be above each effective balance before and above the amount. -/
theorem applyPendingDepositPq_effectiveBalance_lt {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} {pq : .pq ≤ fork} {d : PendingDeposit} {bound : Nat}
    (ok : applyPendingDepositPq config checks s pq d = .ok t)
    (old : ∀ v ∈ s.validators.data, v.effectiveBalance.toNat < bound)
    (amount : d.amount.toNat < bound) :
    ∀ v ∈ t.validators.data, v.effectiveBalance.toNat < bound := by
  intro v mem
  rcases (applyPendingDepositPq_kin ok).2.1 v mem with ⟨w, hw, same⟩ | small
  · have balance := congrArg Prod.fst same
    simp only [record] at balance
    exact balance ▸ old w hw
  · exact Nat.lt_of_le_of_lt (UInt64.le_iff_toNat_le.mp small) amount

/-- A successful PQ pending deposit keeps the effective balance at each position of the registry.

The registry may grow at its end. -/
theorem applyPendingDepositPq_effectiveBalance_at {config : Config} {checks : SignatureChecks}
    {s t : BeaconState preset fork} {pq : .pq ≤ fork} {d : PendingDeposit}
    (ok : applyPendingDepositPq config checks s pq d = .ok t) (p : Nat) (w : Validator)
    (found : s.validators.data[p]? = some w) :
    ∃ v, t.validators.data[p]? = some v ∧ v.effectiveBalance = w.effectiveBalance :=
  (applyPendingDepositPq_kin ok).2.2 p w found

end EthLib.Consensus
