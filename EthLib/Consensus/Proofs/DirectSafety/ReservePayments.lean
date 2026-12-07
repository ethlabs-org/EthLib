module

public import EthLib.Consensus.Transition.EpochRewards
public import EthLib.Base.Except
import EthLib.Base.Proofs.MapM

/-! # The individual balance increases made by the reserve rewards -/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Uint64

variable {preset : Preset} {fork : Fork}

/-- Replay the reserve pass, recording the net payment at each successful increase. -/
def reservePayments {α : Type} (record : BeaconState preset fork → BeaconState preset fork →
    ValidatorIndex → Gwei → α) (config : Config) (s : BeaconState preset fork) :
    Except TransitionError (BeaconState preset fork × List α) := do
  if pq : .pq ≤ fork then
    if getCurrentEpoch s = GENESIS_EPOCH then return (s, [])
    if ← isInInactivityLeak s then return (s, [])
    have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
    let previous := getPreviousEpoch s
    let increment := preset.EFFECTIVE_BALANCE_INCREMENT
    let active := (← liftAccessor (getTotalActiveBalance s)) / increment
    let curve ← liftAccessor (getBaseRewardTotal config s)
    let flags ← (List.range PARTICIPATION_FLAG_WEIGHTS.length).mapM fun j => do
      let indices ← liftAccessor (getUnslashedParticipatingIndices s altair j.toUInt64 previous)
      return (← liftAccessor (getTotalBalance s indices)) / increment
    let indices ← liftAccessor (getReserveValidatorIndices config.PQ_FORK_EPOCH s previous)
    indices.foldlM (init := (s, [])) fun (before, events) index => do
      if (← liftAccessor (getValidator before index)).slashed then return (before, events)
      let base ← liftAccessor (getBaseReward before curve index)
      let reward ← reserveFlagReward base flags active
      let share ← liftAccessor (liftArith (divChecked reward config.RESERVE_REWARD_QUOTIENT))
      let paid := reward - share
      let after ← liftAccessor (increaseBalance before index paid)
      return (after, events ++ [record before after index paid])
  else return (s, [])

/-- The successful increases in order. Each record names the states of the actual increase. -/
inductive PaidInOrder {α : Type} (record : BeaconState preset fork → BeaconState preset fork →
    ValidatorIndex → Gwei → α) (start : BeaconState preset fork) :
    BeaconState preset fork → List α → Prop where
  | nil : PaidInOrder record start start []
  | pay {s t events index amount} : PaidInOrder record start s events →
      increaseBalance s index amount = .ok t →
      PaidInOrder record start t (events ++ [record s t index amount])

private theorem ok_bind {α β ε : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

private theorem fold_records {α β σ ε : Type} {step : σ → α → Except ε σ}
    {log : σ × List β → α → Except ε (σ × List β)} {P : σ → List β → Prop}
    (one : ∀ s i t events, step s i = .ok t → P s events →
      ∃ more, log (s, events) i = .ok (t, more) ∧ P t more) :
    ∀ (xs : List α) s t events, xs.foldlM step s = .ok t → P s events →
      ∃ more, xs.foldlM log (s, events) = .ok (t, more) ∧ P t more := by
  intro xs
  induction xs with
  | nil => intro s t events ok held; cases ok; exact ⟨_, rfl, held⟩
  | cons i xs ih =>
    intro s t events ok held
    obtain ⟨u, first, rest⟩ := bind_ok_iff.mp ok
    obtain ⟨next, logged, holds⟩ := one s i u events first held
    obtain ⟨more, last, done⟩ := ih u t next rest holds
    exact ⟨more, bind_ok_iff.mpr ⟨_, logged, last⟩, done⟩

/-- Every successful reserve pass replays to the same state and records its payments. -/
theorem reservePayments_result {α : Type} (record : BeaconState preset fork →
    BeaconState preset fork → ValidatorIndex → Gwei → α) {config : Config}
    {s t : BeaconState preset fork}
    (ok : if pq : .pq ≤ fork then processReserveRewards config s pq = .ok t else s = t) :
    ∃ events, reservePayments record config s = .ok (t, events) ∧ PaidInOrder record s t events := by
  unfold reservePayments
  split at ok <;> rename_i pq
  · simp only [pq, ↓reduceDIte]
    unfold processReserveRewards at ok
    split at ok <;> rename_i gen <;> simp only [gen, ↓reduceIte] at *
    · cases ok; exact ⟨[], rfl, .nil⟩
    obtain ⟨leak, read, ok⟩ := bind_ok_iff.mp ok
    simp only [read, ok_bind]
    split at ok <;> rename_i leaking <;> simp only [leaking, ↓reduceIte]
    · cases ok; exact ⟨[], rfl, .nil⟩
    simp only [bind_ok_iff] at ok
    obtain ⟨active, a, curve, c, flags, f, indices, ix, fold⟩ := ok
    simp only [a, c, f, ix, ok_bind]
    apply fold_records (P := PaidInOrder record s) _ indices _ _ [] fold .nil
    intro before index after events step held
    obtain ⟨v, readV, step⟩ := bind_ok_iff.mp step
    simp only [readV, ok_bind]
    split at step <;> rename_i slashed <;> simp only [slashed, ↓reduceIte] at *
    · cases step; exact ⟨_, rfl, held⟩
    simp only [bind_ok_iff] at step
    obtain ⟨base, b, reward, r, share, q, paid⟩ := step
    simp only [b, r, q, paid, ok_bind]
    refine ⟨_, rfl, .pay held ?_⟩
    cases h : increaseBalance before index (reward - share) <;> simp_all [liftAccessor, Except.mapError]
  · subst t; simp only [pq, ↓reduceDIte]; exact ⟨[], rfl, .nil⟩

/-- No successful replay can record a payment without its checked balance increase. -/
theorem reservePayments_paid {α : Type} {record : BeaconState preset fork →
    BeaconState preset fork → ValidatorIndex → Gwei → α} {config : Config}
    {s t : BeaconState preset fork} {events : List α}
    (ok : reservePayments record config s = .ok (t, events)) : PaidInOrder record s t events := by
  unfold reservePayments at ok
  split at ok
  · split at ok
    · cases ok; exact .nil
    obtain ⟨_, _, ok⟩ := bind_ok_iff.mp ok
    split at ok
    · cases ok; exact .nil
    simp only [bind_ok_iff] at ok
    obtain ⟨_, _, _, _, _, _, _, _, fold⟩ := ok
    refine foldlM_ok_invariant (fun p => PaidInOrder record s p.1 p.2) ?_ .nil fold
    rintro ⟨before, prior⟩ index post held step
    obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
    split at step
    · cases step; exact held
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at step
    obtain ⟨_, _, reward, _, share, _, after, paid, rfl⟩ := step
    apply PaidInOrder.pay held
    cases h : increaseBalance before index (reward - share) <;> simp_all [liftAccessor, Except.mapError]
  · cases ok; exact .nil

/-- The recorded limits cover any gain bounded by the sum of the individual increases. -/
theorem PaidInOrder.credit_bound {α : Type} {record : BeaconState preset fork →
    BeaconState preset fork → ValidatorIndex → Gwei → α} {s t events}
    (paid : PaidInOrder record s t events) (gain : BeaconState preset fork → Nat)
    (credit : α → Nat) (zero : gain s = 0)
    (one : ∀ a b i n, increaseBalance a i n = .ok b →
      gain b ≤ gain a + credit (record a b i n)) : gain t ≤ (events.map credit).sum := by
  induction paid with
  | nil => simp [zero]
  | pay prior raised ih =>
    have bound := one _ _ _ _ raised
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    omega

end EthLib.Consensus.DirectSafety
