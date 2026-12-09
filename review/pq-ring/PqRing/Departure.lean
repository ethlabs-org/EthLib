import PqRing.Model
import EthLib.Consensus.Proofs.Transition.EpochUpdates

namespace EthLib.Consensus.Ring

/-- Raw and effective balances of one validator through successive effective-balance updates. -/
structure DepartureTrace (preset : Preset) (n : Nat) where
  raw : Nat → Gwei
  effective : Nat → Gwei
  cap : Nat → Gwei
  updated : ∀ t < n, updatedEffectiveBalance preset (cap t) (raw (t+1)) (effective t) =
    .ok (effective (t+1))

namespace DepartureTrace

variable {preset : Preset} {n : Nat} (d : DepartureTrace preset n)

/-- A proposed classification of one tick's credits: the booked share of the settlement,
its excess, rewards, and unclassified positive gain. The three inputs are not tied to state
transitions. In particular there is no theorem that the unclassified gain is zero. -/
def creditDecomposition (t booked settled rewards : Nat) : Nat × Nat × Nat × Nat :=
  (min settled booked, settled - booked, rewards,
    (d.raw (t+1)).toNat - ((d.raw t).toNat + settled + rewards))

/-- After booking, only positive raw-balance changes can increase the opening maximum. -/
theorem departing_le_plain (m : Nat) (within : m ≤ n) :
    (d.effective m).toNat ≤ max (d.effective 0).toNat (d.raw 0).toNat +
      ((List.range m).map fun t => (d.raw (t+1)).toNat - (d.raw t).toNat).sum := by
  suffices h : max (d.effective m).toNat (d.raw m).toNat ≤ _ from
    Nat.le_trans (Nat.le_max_left ..) h
  induction m with
  | zero => simp
  | succ t ih =>
    have ht : t < n := by omega
    have before := ih (by omega)
    have eb := updatedEffectiveBalance_le_max (d.updated t ht)
    have raw := Nat.le_max_right (d.effective t).toNat (d.raw t).toNat
    have eff := Nat.le_max_left (d.effective t).toNat (d.raw t).toNat
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

#print axioms departing_le_plain

end DepartureTrace
end EthLib.Consensus.Ring
