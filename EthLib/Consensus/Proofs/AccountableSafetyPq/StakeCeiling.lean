module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowExits
public import EthLib.Consensus.Proofs.StakeGrowth

/-!
# A ceiling on the attesting stake of a window, by first failure

`WindowCeiling` asks a ceiling `A` to bound the total active balance at each state of a tail.

It asks the same at each update input of a tail.

A bound on one state reads the churns of the steps before it, and a churn reads the total there.

So the bound at a state may assume the bound at every earlier state and update input.

This module proves that induction once, apart from any bound that it proves.

**The ceiling that it gives is conditional.**

`windowCeiling_of_growth` takes `grow`, `ring` and `start` as premises.

No theorem proves them for a run from genesis, and `grow` is open (see `StakeGrowth`).
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Uint64 Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- An update input of a run is one of the earlier run, or one of its last step alone. -/
theorem Run.UpdateAt.snoc_cases {x m b : ForkedBeaconState preset} {pre : Run config checks x m}
    {step : Step config checks m b} {fork : Fork} {mid update : BeaconState preset fork}
    (updated : Run.UpdateAt (pre.snoc step) mid update) :
    Run.UpdateAt pre mid update ∨ Run.UpdateAt ((Run.nil (first := m)).snoc step) mid update := by
  obtain ⟨slotRun, next, computed, member, rest⟩ := updated
  cases member with
  | last => exact .inr ⟨slotRun, next, computed, .last _ _, rest⟩
  | earlier member => exact .inl ⟨slotRun, next, computed, member, rest⟩

/-- A ceiling that bounds a run keeps bounding it after one more step with a bounded end state.

The step's own update inputs must be bounded too. -/
theorem TailCeiling.snoc {x m b : ForkedBeaconState preset} {pre : Run config checks x m}
    {step : Step config checks m b} {A : Gwei} (earlier : TailCeiling pre A)
    (last : ∀ total, getTotalActiveBalance b.state = .ok total → total.toNat ≤ A.toNat)
    (fresh : ∀ {fork : Fork} {mid update : BeaconState preset fork},
      Run.UpdateAt ((Run.nil (first := m)).snoc step) mid update →
        ∀ total, getTotalActiveBalance update = .ok total → total.toNat ≤ A.toNat) :
    TailCeiling (pre.snoc step) A := by
  refine ⟨?_, ?_⟩
  · intro m' pre' post eq total ok
    cases post with
    | nil =>
      simp only [Run.append] at eq
      subst eq
      exact last total ok
    | snoc post' step' =>
      simp only [Run.append, Run.snoc.injEq] at eq
      obtain ⟨rfl, h1, h2⟩ := eq
      exact earlier.1 pre' post' (eq_of_heq h1) total ok
  · intro fork mid update updated total ok
    rcases Run.UpdateAt.snoc_cases updated with old | new
    · exact earlier.2 old total ok
    · exact fresh new total ok

/-- **First failure.** Each state and update input is bounded if every earlier one is.

The bound at a state may assume `TailCeiling` of the run before it, for a state in the window.

The start state is bounded outright. -/
theorem windowCeiling_of_step {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (high : Nat) {A : Gwei}
    (start : ∀ total, getTotalActiveBalance x.state = .ok total → total.toNat ≤ A.toNat)
    (step : ∀ {a b : ForkedBeaconState preset} (pre : Run config checks x a)
      (s : Step config checks a b), (getCurrentEpoch b.state).toNat ≤ high + 1 →
        TailCeiling pre A →
        (∀ total, getTotalActiveBalance b.state = .ok total → total.toNat ≤ A.toNat) ∧
        ∀ {fork : Fork} {mid update : BeaconState preset fork},
          Run.UpdateAt ((Run.nil (first := a)).snoc s) mid update →
            ∀ total, getTotalActiveBalance update = .ok total → total.toNat ≤ A.toNat) :
    WindowCeiling tail high A := by
  have main : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m),
      (getCurrentEpoch m.state).toNat ≤ high + 1 → TailCeiling pre A := by
    intro m pre
    induction pre with
    | nil =>
      intro _
      refine ⟨?_, ?_⟩
      · intro m' pre' post eq total ok
        cases post with
        | nil =>
          simp only [Run.append] at eq
          subst eq
          exact start total ok
        | snoc post' step' => simp [Run.append] at eq
      · intro fork mid update ⟨slotRun, next, computed, member, rest⟩
        cases member
    | @snoc a b pre s ih =>
      intro within
      have order := UInt64.le_iff_toNat_le.mp
        (currentEpoch_le_of_chainSteps ((Run.nil (first := a)).snoc s).chainSteps)
      change (getCurrentEpoch a.state).toNat ≤ (getCurrentEpoch b.state).toNat at order
      have earlier := ih (by omega)
      obtain ⟨last, fresh⟩ := step pre s within earlier
      exact earlier.snoc last fresh
  exact fun {_} pre _ _ within => main pre within

open EthLib.Consensus in
/-- **A window is bounded by the ceiling if each step's totals are at most the growth at it.**

The ceiling is the least stake that the growth does not pass, or the ring capacity.

In the first case the bound follows from the growth, and the prefix before a step is bounded.

In the second case the ring capacity bounds every state of the window already.

The growth hypothesis may read `TailCeiling` of the prefix.

That gives the churn limits at the ceiling.

**The conclusion is conditional.**

No theorem proves `grow`, `ring` or `start` for a run from genesis.

The proof of `grow` is open (see the header of this module). -/
theorem windowCeiling_of_growth {x u : ForkedBeaconState preset} (tail : Run config checks x u)
    (high : Nat) (o : StakeObserved) (W : Nat)
    (fits : ringCapacity config preset < 2 ^ 64)
    (ring : WindowCeiling tail high (UInt64.ofNat (ringCapacity config preset)))
    (start : ∀ total, getTotalActiveBalance x.state = .ok total →
      total.toNat ≤ stakeCeiling config preset o W)
    (grow : ∀ {a b : ForkedBeaconState preset} (pre : Run config checks x a)
      (s : Step config checks a b), (getCurrentEpoch b.state).toNat ≤ high + 1 →
        TailCeiling pre (UInt64.ofNat (stakeCeiling config preset o W)) →
        (∀ total, getTotalActiveBalance b.state = .ok total →
          total.toNat ≤ stakeGrowth config preset o W (stakeCeiling config preset o W)) ∧
        ∀ {fork : Fork} {mid update : BeaconState preset fork},
          Run.UpdateAt ((Run.nil (first := a)).snoc s) mid update →
            ∀ total, getTotalActiveBalance update = .ok total →
              total.toNat ≤ stakeGrowth config preset o W (stakeCeiling config preset o W)) :
    WindowCeiling tail high (UInt64.ofNat (stakeCeiling config preset o W)) := by
  have value : (UInt64.ofNat (stakeCeiling config preset o W)).toNat =
      stakeCeiling config preset o W := toNat_ofNat_stake (stakeCeiling_lt config preset o W fits)
  rcases stakeCeiling_spec config preset o W with held | ⟨capacity, -⟩
  · have bounded : WindowCeiling tail high (UInt64.ofNat (stakeCeiling config preset o W)) :=
      windowCeiling_of_step tail high (fun total ok => by rw [value]; exact start total ok)
        fun pre s within earlier => by
          obtain ⟨last, fresh⟩ := grow pre s within earlier
          refine ⟨fun total ok => ?_, fun input total ok => ?_⟩
          · rw [value]; exact Nat.le_trans (last total ok) held
          · rw [value]; exact Nat.le_trans (fresh input total ok) held
    exact fun {_} pre post eq within => bounded pre post eq within
  · have capped : WindowCeiling tail high (UInt64.ofNat (ringCapacity config preset)) := ring
    rw [capacity]
    exact fun {_} pre post eq within => capped pre post eq within

end EthLib.Consensus.DirectSafety
