module

public import EthLib.Consensus.Proofs.StakeFall.Attribution
public import EthLib.Consensus.Proofs.Transition.EffectiveFall
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBranchDrift

/-!
# An idle key does not fall at an epoch end past depth 4

This is a piece of the zero-cost repair of the deep end bounds (pq-orbit-swarm task 350).

A key that was not active at the previous epoch earns and pays nothing at the end.

From the epoch's first state its balance falls only by what the epoch's passes charge it.

With no such charge, it stays within its downward band, so its effective balance does not fall.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 StakeFall DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

-- `run_floor` keeps the balance at `z` above the start's floor, less the epoch's charge.
--
-- The band at the epoch's first state puts the effective balance within the downward band of it.
/-- **From PQ, an idle key with no charge in the epoch does not fall at its end.**

The epoch runs from its first state `R`, within the bands, to its last state `z`.

The key is unslashed, exits after the epoch, and was not active at the previous epoch.

The epoch's recorded passes charge it nothing.

Then its effective balance after the end is at least its effective balance at `z`. -/
theorem effectiveAt_le_at_crossing_of_idle_uncharged {g R z z' : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) (history : Run config checks g R)
    (pre : Run config checks R z) (pq : .pq ≤ R.fork) (caps : CapOrder preset)
    (hysteresis : Hysteresis R.state)
    (same : getCurrentEpoch z.state = getCurrentEpoch R.state)
    (ok : advanceSlotAcross config checks z = .ok z') (within : z.state.RegistryWithinLimit)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z.state).toNat + 1)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {v : ValidatorIndex} {old : Validator} (found : z.state.validators.data[v.toNat]? = some old)
    (exits : getCurrentEpoch z.state < old.exitEpoch) (unslashed : old.slashed = false)
    (capped : old.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset z.fork old)
    (idle : isActiveAt z.state (getPreviousEpoch z.state) v.toNat = false)
    (cappedR : effectiveAt R v.toNat ≤ capAt R v.toNat)
    {events : List (BalanceEvent preset)}
    (replayed : pre.balanceEvents (getCurrentEpoch R.state).toNat = .ok events)
    (uncharged : charged v.toNat events = 0) :
    effectiveAt z v.toNat ≤ effectiveAt z' v.toNat := by
  have pqZ : .pq ≤ z.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have keptEff := PinBranchDrift.effectiveAt_of_same_epoch pre pq same v.toNat
  -- The key is in `R`'s registry: the epoch keeps the registry's size.
  have insideZ := (Array.getElem?_eq_some_iff.mp found).1
  have sizeEq := PinBranchDrift.size_of_same_epoch pre pq same
  have insideR : v.toNat < R.state.validators.data.size := by omega
  -- The floor over the epoch, with no charge.
  have floor := run_floor genesis history pre .nil pq caps within insideR
    (fun w read => by
      rw [found, Option.some.injEq] at read
      subst read
      exact exits)
    cappedR (high := (getCurrentEpoch R.state).toNat) (by rw [same]; omega) replayed
  rw [uncharged, Nat.add_zero] at floor
  -- The band at `R`.
  have reachR := history.invariant genesis.invariant
  obtain ⟨vR, foundR⟩ : ∃ w, R.state.validators.data[v.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem insideR⟩
  obtain ⟨bR, ownedR⟩ : ∃ b, R.state.balances.data[v.toNat]? = some b := by
    refine ⟨_, Array.getElem?_eq_getElem ?_⟩
    have matched := reachR.balancesMatch
    unfold BalancesMatch at matched
    omega
  have band := hysteresis.down v.toNat vR bR foundR ownedR
  have effR : effectiveAt R v.toNat = vR.effectiveBalance.toNat := by simp [effectiveAt, foundR]
  have balR : actualBalanceAt R v.toNat = bR.toNat := by simp [actualBalanceAt, ownedR]
  have effZ : effectiveAt z v.toNat = old.effectiveBalance.toNat := by simp [effectiveAt, found]
  -- So the effective balance at `z` is within the band of the balance there.
  have within' : old.effectiveBalance.toNat ≤ actualBalanceAt z v.toNat + preset.downwardBand := by
    have := Nat.min_le_left (actualBalanceAt R v.toNat) (effectiveAt R v.toNat)
    rcases Nat.le_total (actualBalanceAt R v.toNat) (effectiveAt R v.toNat) with le | le
    · rw [Nat.min_eq_left le] at floor
      omega
    · rw [Nat.min_eq_right le] at floor
      omega
  have fall := effective_le_at_crossing_of_idle genesis (history.append pre) ok pqZ within next
    bands withdrawDelay delays lookahead found exits unslashed capped idle
  simp only [within', ↓reduceIte, Nat.add_zero] at fall
  rw [effZ]
  exact fall

end EthLib.Consensus.Models.Network
