module

public import EthLib.Consensus.Transition.EpochUpdates
public import EthLib.Consensus.Transition.IzarConsolidations
public import EthLib.Consensus.Proofs.Mutators
public import EthLib.Consensus.Proofs.Transition.ConsolidationRounding
public import EthLib.Base.Proofs.MapM

/-!
# The effective balances after the Izar consolidations

In izar/fork.md, `upgrade_to_izar` applies the consolidations, which move balances only.

Then it runs `process_effective_balance_updates` once over the registry.

`processEffectiveBalanceUpdates_ok` reads that pass.

It shows that every balance stays.

It also shows that each validator takes the effective balance `updatedEffectiveBalance` gives.

`updatedEffectiveBalance` reads the validator's own balance.

`updatedEffectiveBalance_toNat` reads that value as `ConsolidationRounding.updated`.

`processConsolidationsWith_within` shows that consolidations keep each balance within its cap.

This holds for any `apply_consolidation` that moves the amount of `ConsolidationRounding.unlocked`.

The pass calls `maxEffectiveBalanceAtFork`.

From Izar, that function reads the validator's own `max_effective_balance`.
-/

@[expose] public section

namespace EthLib.Consensus.IzarEffectiveBalance

open EthLib.Base
open EthLib.Consensus.ConsolidationRounding (updated unlocked move toNat_min toNat_rounded
  move_unlocked_within)

variable {preset : Preset}

/-! ## One effective balance -/

/-- A balance leaves the band exactly when it is below or above it, on natural numbers. -/
theorem leavesBand_ok {b e d u : Gwei} {l : Bool} (ok : leavesBand b e d u = .ok l) :
    l = decide (b.toNat + d.toNat < e.toNat ∨ e.toNat + u.toNat < b.toNat) := by
  unfold leavesBand at ok
  simp only [liftAccessor, liftArith, bind_ok_iff, mapError_ok_iff] at ok
  obtain ⟨x, xOk, ok⟩ := ok
  have xEq := (Uint64.addChecked_ok_iff.mp xOk).2
  split at ok
  · rename_i below
    simp only [pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    have := UInt64.lt_iff_toNat_lt.mp below
    exact (decide_eq_true (.inl (by omega))).symm
  · rename_i notBelow
    simp only [bind_ok_iff, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨y, yOk, rfl⟩ := ok
    have yEq := (Uint64.addChecked_ok_iff.mp yOk).2
    have h1 := mt UInt64.lt_iff_toNat_lt.mpr notBelow
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff, UInt64.lt_iff_toNat_lt]
    constructor <;> intro h <;> omega

/-- The effective balance that the pass gives is `ConsolidationRounding.updated` in Gwei.

`down` and `up` are the hysteresis thresholds, which the pass computes without overflow. -/
theorem updatedEffectiveBalance_toNat {cap bal old r : Gwei}
    (ok : updatedEffectiveBalance preset cap bal old = .ok r) :
    ∃ down up : Gwei,
      down.toNat = (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
        preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat ∧
      up.toNat = (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
        preset.HYSTERESIS_UPWARD_MULTIPLIER.toNat ∧
      r.toNat = updated preset.EFFECTIVE_BALANCE_INCREMENT.toNat down.toNat up.toNat cap.toNat
        old.toNat bal.toNat := by
  unfold updatedEffectiveBalance at ok
  simp only [liftAccessor, liftArith, bind_ok_iff, mapError_ok_iff, pure, Except.pure,
    Uint64.divChecked_ok_iff_div_eq] at ok
  obtain ⟨_, ⟨-, rfl⟩, down, dOk, up, uOk, l, lOk, ok⟩ := ok
  refine ⟨down, up, (Uint64.mulChecked_ok_iff.mp dOk).2, (Uint64.mulChecked_ok_iff.mp uOk).2, ?_⟩
  rw [leavesBand_ok lOk] at ok
  unfold updated
  simp only [decide_eq_true_eq] at ok
  split at ok
  · rename_i leaves
    -- Outside the band the balance is rounded down to whole increments, then capped.
    simp only [roundToIncrement, bind_ok_iff, mapError_ok_iff, Uint64.modChecked_ok_iff_mod_eq,
      pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, ⟨_, ⟨-, rfl⟩, rfl⟩, rfl⟩ := ok
    rw [ite_eq_left leaves, toNat_min, toNat_rounded]
  · rename_i stays
    rw [ite_eq_right stays, Except.ok.inj ok]

/-! ## The pass over the registry -/

/-- One step of the pass reads a validator and its balance, and writes the effective balance. -/
theorem updateEffectiveBalance_ok {fork : Fork} {s s' : BeaconState preset fork} {i : Nat}
    (ok : updateEffectiveBalance s i = .ok s') :
    ∃ v bal r, s.validators.data[i]? = some v ∧ s.balances.data[i]? = some bal ∧
      updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset fork v) bal
        v.effectiveBalance = .ok r ∧
      s.setValidatorAt i { v with effectiveBalance := r } = .ok s' := by
  unfold updateEffectiveBalance at ok
  simp only [liftAccessor, bind_ok_iff, mapError_ok_iff] at ok
  obtain ⟨v, vOk, bal, bOk, r, rOk, set⟩ := ok
  exact ⟨v, bal, r, getValidatorAt_eq_ok_iff.mp vOk, getBalanceAt_eq_ok_iff.mp bOk, rOk, set⟩

/-- The pass over distinct positions keeps the balances.

Each position it visits takes the effective balance of its own validator and balance.

The other validators stay. -/
theorem foldlM_updateEffectiveBalance_ok {fork : Fork} :
    -- The list has no repeated position.
    ∀ {l : List Nat} {s s' : BeaconState preset fork}, l.Nodup →
      -- The updates at the positions of the list take `s` to `s'`.
      l.foldlM updateEffectiveBalance s = .ok s' →
      -- The balances stay, and the rest holds for each validator `v` of `s` at a position `i`.
      s'.balances = s.balances ∧ ∀ i v, s.validators.data[i]? = some v →
        -- A validator off the list stays.
        (i ∉ l → s'.validators.data[i]? = some v) ∧
        -- A validator on the list has a balance `bal`.
        (i ∈ l → ∃ bal r, s.balances.data[i]? = some bal ∧
          -- Its updated effective balance is `r`.
          updatedEffectiveBalance preset (maxEffectiveBalanceAtFork preset fork v) bal
            v.effectiveBalance = .ok r ∧
          -- It takes `r` as its effective balance.
          s'.validators.data[i]? = some { v with effectiveBalance := r })
  | [], s, s', _, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok
    subst ok
    exact ⟨rfl, fun _ _ found => ⟨fun _ => found, fun h => absurd h List.not_mem_nil⟩⟩
  | j :: rest, s, s', nodup, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, step, fold⟩ := ok
    obtain ⟨notIn, nodupRest⟩ := List.nodup_cons.mp nodup
    obtain ⟨vj, balj, rj, vjFound, baljFound, rjOk, set⟩ := updateEffectiveBalance_ok step
    obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
    obtain ⟨balances, ih⟩ := foldlM_updateEffectiveBalance_ok nodupRest fold
    refine ⟨balances, fun i v found => ?_⟩
    by_cases same : i = j
    · subst same
      obtain rfl := Option.some.inj (vjFound.symm.trans found)
      have kept := (ih i { vj with effectiveBalance := rj }
        (by simp [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set])).1 notIn
      exact ⟨fun h => absurd List.mem_cons_self h, fun _ => ⟨balj, rj, baljFound, rjOk, kept⟩⟩
    · have mid : (s.putValidator j inside { vj with effectiveBalance := rj }).validators.data[i]? =
          some v := by
        simpa [BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
          Array.getElem?_set, Ne.symm same] using found
      obtain ⟨out, inn⟩ := ih i v mid
      refine ⟨fun h => out (fun h' => h (List.mem_cons_of_mem _ h')), fun h => ?_⟩
      rcases List.mem_cons.mp h with h | h
      · exact absurd h same
      · obtain ⟨b, r, bFound, rOk, w⟩ := inn h
        exact ⟨b, r, by simpa [BeaconState.putValidator] using bFound, rOk, w⟩

/-- **`process_effective_balance_updates` keeps every balance.**

It gives each validator the effective balance of its own balance.

That is the old one inside the band, else the balance in whole increments, capped. -/
theorem processEffectiveBalanceUpdates_ok {fork : Fork} {s s' : BeaconState preset fork}
    -- The effective balance updates take `s` to `s'`.
    (ok : processEffectiveBalanceUpdates s = .ok s') :
    -- The balances stay, and the rest holds for each validator `v` of `s` at a position `i`.
    s'.balances = s.balances ∧ ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      -- The validator has a balance `bal`.
      ∃ bal r down up : Gwei, s.balances.data[i]? = some bal ∧
        -- It takes `r` as its effective balance.
        s'.validators.data[i]? = some { v with effectiveBalance := r } ∧
        -- The downward band `down` is a step of hysteresis times the downward multiplier.
        down.toNat = (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
          preset.HYSTERESIS_DOWNWARD_MULTIPLIER.toNat ∧
        -- The upward band `up` is a step of hysteresis times the upward multiplier.
        up.toNat = (preset.EFFECTIVE_BALANCE_INCREMENT / preset.HYSTERESIS_QUOTIENT).toNat *
          preset.HYSTERESIS_UPWARD_MULTIPLIER.toNat ∧
        -- The value `r` is the update of the old one with those bands, the cap and the balance.
        r.toNat = updated preset.EFFECTIVE_BALANCE_INCREMENT.toNat down.toNat up.toNat
          (maxEffectiveBalanceAtFork preset fork v).toNat v.effectiveBalance.toNat
          bal.toNat := by
  unfold processEffectiveBalanceUpdates at ok
  obtain ⟨balances, each⟩ := foldlM_updateEffectiveBalance_ok List.nodup_range ok
  refine ⟨balances, fun i v found => ?_⟩
  have inside : i ∈ List.range s.validators.data.size :=
    List.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1
  obtain ⟨bal, r, bFound, rOk, w⟩ := (each i v found).2 inside
  obtain ⟨down, up, dEq, uEq, rEq⟩ := updatedEffectiveBalance_toNat rOk
  exact ⟨bal, r, down, up, bFound, w, dEq, uEq, rEq⟩

/-! ## The consolidations keep each balance within its cap -/

/-- Take an `apply_consolidation` that moves the amount `unlocked` gives.

`unlocked` reads the target and source balances.

It also reads the target's cap and the source's pending withdrawals.

Then `process_consolidations` keeps each balance that starts within its cap within it.

This holds through repeated, self and skipped pairs. -/
theorem processConsolidationsWith_within {σ ε : Type} (balOf : σ → ValidatorIndex → Nat)
    (caps pend : ValidatorIndex → Nat) (pairs : List (ValidatorIndex × ValidatorIndex))
    (currentEpoch : Epoch) (party : σ → ValidatorIndex → Except ε ConsolidationParty)
    (apply : σ → ValidatorIndex → ValidatorIndex → Except ε σ)
    (step : ∀ post s t post', apply post s t = .ok post' →
      balOf post' = move (balOf post) s t (unlocked (caps t) (balOf post t) (balOf post s) (pend s)))
    {post post' : σ} (ok : processConsolidationsWith pairs currentEpoch party apply post = .ok post')
    (i : ValidatorIndex) (within : balOf post i ≤ caps i) : balOf post' i ≤ caps i := by
  unfold processConsolidationsWith at ok
  refine foldlM_ok_invariant (fun st => balOf st i ≤ caps i) ?_ within ok
  rintro b ⟨s, t⟩ b' held applied
  simp only [bind_ok_iff] at applied
  obtain ⟨_, -, _, -, applied⟩ := applied
  split at applied
  · rw [step b s t b' applied]
    exact move_unlocked_within (balOf b) caps pend s t held
  · simp only [pure, Except.pure, Except.ok.injEq] at applied
    subst applied
    exact held

end EthLib.Consensus.IzarEffectiveBalance
