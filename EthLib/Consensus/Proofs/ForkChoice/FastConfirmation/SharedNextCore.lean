module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow

/-!
# The next core at a branch split

The split state already holds the next epoch's set.

Compare reads of that epoch along either branch, before the ring overwrites it.

An overwritten slot is not an empty core.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork}
    {config : Config} {checks : SignatureChecks} (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (pq : .pq ≤ fork)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split left right : BeaconState preset fork} (pre : Run config checks g ⟨fork, split⟩)
    (runL : Run config checks ⟨fork, split⟩ ⟨fork, left⟩)
    (runR : Run config checks ⟨fork, split⟩ ⟨fork, right⟩)
    {a b : AttestingSet preset}
    (readL : getAttestingSet left pq (getCurrentEpoch split + 1) = .ok a)
    (readR : getAttestingSet right pq (getCurrentEpoch split + 1) = .ok b)

include window twoSlots genesis pre runL runR readL readR

/-- Successful reads of the split state's next epoch on two branches return the same attesting set.

The reads may be at any prefix of the two branches, including the split state itself. -/
theorem Run.sharedNextCore_eq : a = b := by
  have room := getCurrentEpoch_succ_lt_farFuture twoSlots split
  have next : (getCurrentEpoch split + 1).toNat = (getCurrentEpoch split).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (room.trans FAR_FUTURE_EPOCH.toNat_lt)]
  have start := RingHolds.of_lt (by rw [genesis.phase0]; decide) g.state
    (getCurrentEpoch g.state).toNat
  have held := pre.ringHolds window.lookahead window.three start
  -- A successful read puts the endpoint inside the retention window.
  have shared {s : BeaconState preset fork} (run : Run config checks ⟨fork, split⟩ ⟨fork, s⟩)
      {set : AttestingSet preset}
      (read : getAttestingSet s pq (getCurrentEpoch split + 1) = .ok set) :
      getAttestingSet split pq (getCurrentEpoch split + 1) = .ok set := by
    have bounds := ((run.ringHolds window.lookahead window.three held) pq _).mp ⟨set, read⟩
    have high := bounds.1
    rw [next] at high
    exact (Run.getAttestingSet_next window.lookahead window.three run pq pq next high).symm.trans
      read
  -- Both branches read the same set, including any omissions fixed before the split.
  exact Except.ok.inj ((shared runL readL).symm.trans (shared runR readR))

/-- The two cores differ by zero stake, even with weights taken from either branch. -/
theorem Run.sharedNextCore_difference (weight : ValidatorIndex → ℕ) :
    stake weight (a.core.data.toList.toFinset \ b.core.data.toList.toFinset) = 0 := by
  obtain rfl := Run.sharedNextCore_eq window twoSlots pq genesis pre runL runR readL readR
  simp [stake]

end EthLib.Consensus.Models.Network
