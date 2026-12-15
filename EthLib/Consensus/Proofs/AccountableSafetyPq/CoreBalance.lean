module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.DriftBoundPq
public import EthLib.Consensus.Proofs.StakeFall.Window

/-!
# The core balance law from PQ (pq-orbit-swarm task 381)

It bounds the balance part of a tail's drift, `coreBalanceDrift`, at any depth.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Where a key's least held price is reached -/

/-- A key's least held price along a tail is its price at a state of the tail that holds it.

The tail splits there into a run to that state and a run from it. -/
theorem minWeight_attained {x : ForkedBeaconState preset} :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y) {k : BLSPubkey} {w : Nat},
      minWeight tail k = some w →
      ∃ (m : ForkedBeaconState preset) (pre : Run config checks x m)
        (post : Run config checks m y),
        pre.append post = tail ∧ k ∈ heldRefKeys m.state ∧ effectiveWeight m.state k = w
  | _, .nil, k, w, eq => by
    classical
    simp only [minWeight] at eq
    split at eq
    · rename_i held
      exact ⟨x, .nil, .nil, rfl, held, Option.some.inj eq⟩
    · cases eq
  | y, .snoc pre step, k, w, eq => by
    classical
    simp only [minWeight] at eq
    split at eq
    · rename_i held
      -- The end holds the key: the least price is its price there, or an earlier least price.
      cases earlier : minWeight pre k with
      | none =>
        simp only [earlier, Option.map_none, Option.getD_none, Option.some.injEq] at eq
        exact ⟨y, pre.snoc step, .nil, rfl, held, eq⟩
      | some v =>
        simp only [earlier, Option.map_some, Option.getD_some, Option.some.injEq] at eq
        by_cases le : v ≤ effectiveWeight y.state k
        · rw [Nat.min_eq_left le] at eq
          subst eq
          obtain ⟨m, first, rest, split, heldAt, price⟩ := minWeight_attained pre earlier
          exact ⟨m, first, rest.snoc step, by rw [← split]; rfl, heldAt, price⟩
        · rw [Nat.min_eq_right (Nat.le_of_not_le le)] at eq
          exact ⟨y, pre.snoc step, .nil, rfl, held, eq⟩
    · -- The end does not hold the key: the least price is an earlier one.
      obtain ⟨m, first, rest, split, heldAt, price⟩ := minWeight_attained pre eq
      exact ⟨m, first, rest.snoc step, by rw [← split]; rfl, heldAt, price⟩

/-! ## The first state of the last epoch of a tail -/

/-- A tail that ends in a later epoch than it starts enters that epoch by a slot.

It splits at that slot: a run to the slot's input, the slot, and a run in the last epoch. -/
theorem Run.lastEpochEntry {x : ForkedBeaconState preset} :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y),
      getCurrentEpoch x.state < getCurrentEpoch y.state →
      ∃ (m R : ForkedBeaconState preset) (pre : Run config checks x m)
        (ok : advanceSlotAcross config checks m = .ok R) (post : Run config checks R y),
        (pre.snoc (.slot ok)).append post = tail ∧
          getCurrentEpoch m.state < getCurrentEpoch R.state ∧
          getCurrentEpoch R.state = getCurrentEpoch y.state
  | _, .nil, later => absurd later (Nat.lt_irrefl _)
  | y, .snoc (middle := middle) pre step, later => by
    have stepLe := currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps
    by_cases crossing : getCurrentEpoch middle.state < getCurrentEpoch y.state
    · -- The last step crosses: it is the slot that enters the last epoch.
      obtain ⟨ok, rfl⟩ := step.eq_slot_of_crossing crossing
      exact ⟨middle, y, pre, ok, .nil, rfl, crossing, rfl⟩
    · -- The last step stays in the last epoch, which the tail before it already entered.
      have same : getCurrentEpoch middle.state = getCurrentEpoch y.state :=
        UInt64.le_antisymm stepLe (UInt64.not_lt.mp crossing)
      obtain ⟨m, R, first, ok, rest, split, entered, epochR⟩ :=
        Run.lastEpochEntry pre (same ▸ later)
      exact ⟨m, R, first, ok, rest.snoc step, by rw [← split]; rfl, entered,
        epochR.trans same⟩

/-! ## A fall from a state inside an epoch -/

/-- `StakeFall.window_fall_charged` from a start inside an epoch, with its deficit `d`.

The start need not be within its bands: its effective balance may exceed the balance and the
downward band by `d`, as after a payment earlier in its epoch. The fall then takes `d` more. -/
theorem window_fall_charged_of_deficit {g R y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g R) (seg : Run config checks R y) (pq : .pq ≤ R.fork)
    (caps : CapOrder preset) {i d : Nat}
    -- At `R` the effective balance is at most the balance, the downward band and `d`.
    (atR : effectiveAt R i ≤ actualBalanceAt R i + preset.downwardBand + d)
    (atY : Hysteresis y.state) (within : y.state.RegistryWithinLimit)
    {events : List (BalanceEvent preset)}
    (replayed : seg.balanceEvents (getCurrentEpoch y.state).toNat = .ok events)
    (inside : i < R.state.validators.data.size) (stays : StakeFall.activeAt y i) :
    effectiveAt R i ≤ effectiveAt y i + StakeFall.penalties i events +
      StakeFall.partials i events + StakeFall.windowTerm preset + d := by
  have exits : ∀ w, y.state.validators.data[i]? = some w →
      getCurrentEpoch y.state < w.exitEpoch := fun w read => by
    simp only [StakeFall.activeAt, read, Option.any_some, isActiveValidator, Bool.and_eq_true,
      decide_eq_true_eq] at stays
    exact stays.2
  have floor := StakeFall.run_floor genesis history seg .nil pq caps within inside exits
    (Nat.le_refl _) (by omega) replayed
  rw [StakeFall.charged_eq] at floor
  have matchedY := ((history.append seg).invariant genesis.invariant).balancesMatch
  have capR := StakeFall.effectiveAt_le_capAt genesis history caps i
  have mono := StakeFall.capAt_mono seg caps i
  have capY := StakeFall.effectiveAt_le_capAt genesis (history.append seg) caps i
  unfold StakeFall.windowTerm
  by_cases below : effectiveAt y i < StakeFall.capAt y i
  · have up := StakeFall.actualBalanceAt_le_of_hysteresis atY matchedY below
    omega
  · omega

end EthLib.Consensus.DirectSafety
