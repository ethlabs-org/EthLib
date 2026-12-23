module

public import EthLib.Consensus.Proofs.StakeFall.CapDrop
public import EthLib.Consensus.Proofs.StakeFall.Opening
public import EthLib.Consensus.Transition.StateTransition
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The reserve for stored maxima that move the weight of a vote

A maximum below the effective balance would let an epoch update drop weight without exit churn.

From Izar no request changes a stored maximum, so this cannot happen on a run from genesis.

There each effective balance is at most its maximum (`Run.effectiveBalance_le_maxEffectiveBalance`).

So the excess is zero there (`registrySweepExcess_eq_zero`).

The terms stay until the proofs that read them are rebuilt without them.

A call reads them from its own states, and they stay apart from the other reserves.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base StakeFall

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The checkpoint state of a call's target: the state of its block at the start of its epoch.

It differs from the block's own state only when the target's slot is empty.

Then epoch updates lie between the two, and deposits or consolidations can land there.

No block lies between them, so no maximum moves there.

A slot that cannot be reached leaves the block's state. -/
def targetStart (config : Config) (checks : SignatureChecks) (anc : BeaconState preset fork)
    (epoch : Epoch) : BeaconState preset fork :=
  match computeStartSlotAtEpoch preset epoch with
  | .ok slot =>
    if anc.slot < slot then ((processSlots config checks anc slot).toOption).getD anc else anc
  | .error _ => anc

/-- What stored maxima can move over the epoch of a call's target.

`start` is the target's checkpoint state, `targetStart`.

The excess counts four times, not three.

Take a drop of 1 ETH with the balance 0.25 ETH below the effective balance.

The excess is then 0.75 ETH, and `3 * 0.75` is less than the 3 ETH that the drop costs.

`three_mul_gap_le` shows that four times is enough. -/
noncomputable def sweepDrift (start : BeaconState preset fork) : ℕ :=
  if .izar ≤ fork then
    4 * registrySweepExcess ⟨fork, start⟩ + 2 * registrySurplus ⟨fork, start⟩
  else 0

/-- What stored maxima can move in a call's window, beyond the pin reserve.

It adds the excess at the finalized state, at the weight of one drop on both branches. -/
noncomputable def sweepReserve (start finalizedState : BeaconState preset fork) : ℕ :=
  if .izar ≤ fork then
    12 * registrySweepExcess ⟨fork, finalizedState⟩ + sweepDrift start
  else 0

/-- Before Izar the drift of stored maxima is zero. -/
theorem sweepDrift_of_lt_izar (early : fork < .izar) (start : BeaconState preset fork) :
    sweepDrift start = 0 :=
  ite_eq_right (Nat.not_le_of_lt early)

/-- Before Izar the reserve for stored maxima is zero. -/
theorem sweepReserve_of_lt_izar (early : fork < .izar)
    (start finalizedState : BeaconState preset fork) : sweepReserve start finalizedState = 0 :=
  ite_eq_right (Nat.not_le_of_lt early)

/-- The reserve contains the drift of the target's epoch. -/
theorem sweepDrift_le_sweepReserve (start finalizedState : BeaconState preset fork) :
    sweepDrift start ≤ sweepReserve start finalizedState := by
  unfold sweepReserve
  split
  · exact Nat.le_add_left _ _
  · rename_i early
    exact Nat.le_of_eq (sweepDrift_of_lt_izar (Nat.lt_of_not_le early) start)

/-- From Izar the reserve contains twelve times the excess at the finalized state. -/
theorem twelve_excess_le_sweepReserve (izar : .izar ≤ fork)
    (start finalizedState : BeaconState preset fork) :
    12 * registrySweepExcess ⟨fork, finalizedState⟩ ≤ sweepReserve start finalizedState := by
  rw [sweepReserve, ite_eq_left izar]
  exact Nat.le_add_right _ _

/-- With every effective balance within its maximum, there is no excess. -/
theorem registrySweepExcess_eq_zero {s : ForkedBeaconState preset}
    (capped : ∀ i, effectiveAt s i ≤ StakeFall.capAt s i) : registrySweepExcess s = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have := capped i
  exact ite_eq_right fun both => by omega

/-- **Four times the excess pays three times the gaps of any set of positions.**

A position's gap is its effective balance above its stored maximum.

Each balance must be within the downward band, as at the start of an epoch. -/
theorem three_mul_gaps_le {s : ForkedBeaconState preset} (izar : .izar ≤ s.fork)
    (quarter : 4 * preset.downwardBand ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (alignedE : ∀ i, effectiveAt s i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (alignedC : ∀ i, StakeFall.capAt s i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (near : ∀ i, effectiveAt s i ≤ actualBalanceAt s i + preset.downwardBand)
    {positions : Finset ℕ} (inside : positions ⊆ Finset.range s.state.validators.data.size) :
    3 * ∑ i ∈ positions, (effectiveAt s i - StakeFall.capAt s i) ≤ 4 * registrySweepExcess s := by
  unfold registrySweepExcess
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => ?_).trans (Finset.sum_le_sum_of_subset inside)
  have one := three_mul_gap_le quarter (alignedE i) (alignedC i) (near i)
  simpa only [openingSweepExcessAt, izar, true_and] using one

/-- **Four times the excess pays three times what the maxima can still take from a balance.**

Where the balance is near the effective balance, that is the gap to the maximum.

A block can pay a withdrawal first, and the fall below the balance is then charged apart.

What is left is the balance above the maximum. -/
theorem three_mul_open_gaps_le {s : ForkedBeaconState preset} (izar : .izar ≤ s.fork)
    (quarter : 4 * preset.downwardBand ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (alignedE : ∀ i, effectiveAt s i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (alignedC : ∀ i, StakeFall.capAt s i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    {positions : Finset ℕ} (inside : positions ⊆ Finset.range s.state.validators.data.size) :
    3 * ∑ i ∈ positions,
        (if effectiveAt s i ≤ actualBalanceAt s i + preset.downwardBand then
          effectiveAt s i - StakeFall.capAt s i
        else actualBalanceAt s i - StakeFall.capAt s i) ≤ 4 * registrySweepExcess s := by
  unfold registrySweepExcess
  rw [Finset.mul_sum, Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => ?_).trans (Finset.sum_le_sum_of_subset inside)
  simp only [openingSweepExcessAt, izar, true_and]
  split
  · rename_i near
    exact three_mul_gap_le quarter (alignedE i) (alignedC i) near
  · split <;> omega

end EthLib.Consensus.Models.Network
