import PqRing.Model
import EthLib.Consensus.Proofs.Transition.EpochUpdates

namespace EthLib.Consensus.Ring

/-- Observations for one validator, from exit booking until departure. Each tick records
the raw balance presented to the EB update, the booked and actual amounts of incoming
settlements, and reward credits. Negative raw-balance movements cost nothing.
`unclassified` below retains every positive credit not explained by those observations. -/
structure DepartureTrace (preset : Preset) (n : Nat) where
  raw : Nat → Gwei
  effective : Nat → Gwei
  cap : Nat → Gwei
  bookedIncoming : Nat → Nat
  settled : Nat → Nat
  rewards : Nat → Nat
  updated : ∀ t < n, updatedEffectiveBalance preset (cap t) (raw (t+1)) (effective t) =
    .ok (effective (t+1))

namespace DepartureTrace

variable {preset : Preset} {n : Nat} (d : DepartureTrace preset n)

/-- Positive excess moved above the incoming sources' booked EB. This covers chained
hops; a source can also accumulate credits of its own. -/
def settlementExcess (t : Nat) := d.settled t - d.bookedIncoming t

/-- Positive raw gain left after the recorded settlements and rewards. Zero for a fully
accounted tick, without assuming that any protocol transition has already been traced. -/
def unclassified (t : Nat) := (d.raw (t+1)).toNat - ((d.raw t).toNat + d.settled t + d.rewards t)

/-- The debit at booking counts opening headroom once. After booking, charge the smaller
of the receipt and source booking, the excess over booking, rewards and unexplained gains.
Opening pending sources are included regardless of their booking dates. -/
theorem departing_le (m : Nat) (within : m ≤ n) :
    (d.effective m).toNat ≤ (d.effective 0).toNat + ((d.raw 0).toNat - (d.effective 0).toNat) +
      ((List.range m).map fun t => min (d.settled t) (d.bookedIncoming t) + d.settlementExcess t +
        d.rewards t + d.unclassified t).sum := by
  suffices h : max (d.effective m).toNat (d.raw m).toNat ≤ _ from
    Nat.le_trans (Nat.le_max_left ..) h
  induction m with
  | zero => simp; omega
  | succ t ih =>
    have ht : t < n := by omega
    have before := ih (by omega)
    have eb := updatedEffectiveBalance_le_max (d.updated t ht)
    have raw := Nat.le_max_right (d.effective t).toNat (d.raw t).toNat
    have eff := Nat.le_max_left (d.effective t).toNat (d.raw t).toNat
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    unfold settlementExcess unclassified at before ⊢
    omega

#print axioms departing_le

end DepartureTrace
end EthLib.Consensus.Ring
