import PqRing.OrbitRedrawDraws
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ReceiverExits

/-!
# From PQ an orbit redraw drops a source attester with no exit

This control re-checks `redraw_drops` on the current library, for pq-orbit-swarm task 355.

`exitReserveWithin` bounds the stake whose exit is due within a window.

The near exit bound of `ReceiverExits` charges to it the source stake that a window epoch omits.

From PQ that charge fails, because the orbit is redrawn every epoch.

A source attester can leave a later set with no exit.

**What is kernel-checked, on a constructed state that no run from genesis is shown to reach:**

- `source` is a minimal PQ state at slot 88, the first slot of epoch 11 (`OrbitRedrawDraws`).
  It has three validators of 32 ETH, all active, and every RANDAO mix is the same.
  Validator 1 has no exit; validators 0 and 2 have exit epoch 1000.
- The configuration `small` is the minimal one with `ORBIT_SIZE = 1`.
  `CORE_SIZE` stays the minimal 7168, and the candidates are `[0, 1, 2]`.
- The core stays empty: validator 1, the only candidate with no exit, is never funded.
  The entry budget of 0.5 ETH is below its 32 ETH (`entrant_unfunded`).
  So each set is an orbit of one validator, drawn from the three candidates.
- The ring holds the sets of epochs 10, 11 and 12, each tagged with its epoch.
  Each is the set that `computeAttestingSet` gives for its epoch (`drawn_10` to `drawn_12`).
  Only the epoch's seed differs between the draws.
- `processAttestingSetUpdate`, the PQ epoch step, succeeds on `source` (`redrawn_ok`).
  It writes the set of epoch 13 over that of epoch 10 (`redrawn_ring`).
  That set has an empty core (`redrawn_core`).
- `redraw_drops`: validator 1 is the set of the source's epoch 11.
  The sets of epochs 12 and 13 hold validator 0 instead, and validator 1 has no exit.
- `omitted_exceeds_reserve`: over a window of two epochs, epoch 13 omits 32 ETH of source stake.
  The near exit reserve of that window is 0.
- `dropped_voter_unreserved` holds at every fork, configuration and core size.
  A source voter that a later read omits, and that has no exit, adds its stake to the omitted stake.
  It adds nothing to the near exit reserve.
  The control is its instance (`redraw_instance`).

**Not shown:**

- That a run from genesis reaches such a state.
  The control does not run the other steps of the epoch transition, nor the slots between epochs.
  Its inputs are simplified: equal RANDAO mixes and a finalized epoch of 9.
- That a run state at epoch 13 holds the set that the update of epoch 11 wrote.
  The epoch-11 update writes tag 13.
  The next scheduled write to that position is tag 16 at the end of epoch 14.
  No run is checked.
- The same redraw at the minimal and mainnet orbit size, 1024 on both.
  A redraw drops an orbit member only when the candidates outside the core outnumber the orbit.
  At an orbit of 1024 with three candidates, nothing drops.
  On mainnet the candidates outside the core of 7168 far exceed 1024.
-/

namespace EthLib.Consensus.OrbitRedrawControl

open Base Uint64

/-- A source voter that a later read omits, and that has no exit, adds its stake to the omission.

The near exit reserve is at most the stake of the other active voters, so it does not count it.

This holds at every fork, configuration and core size, since it reads only the source and the read.
-/
theorem dropped_voter_unreserved {preset : Preset} {fork : Fork} {source : BeaconState preset fork}
    {later : List ValidatorIndex} {v : ValidatorIndex}
    (voter : v ∈ getActiveValidatorIndices source (getCurrentEpoch source)) (dropped : v ∉ later)
    (noExit : source.validators.data[v.toNat]?.map (·.exitEpoch) = some FAR_FUTURE_EPOCH)
    (epochs : ℕ) :
    balanceAt source v.toNat ≤ Models.stake (fun u => balanceAt source u.toNat)
        {u ∈ Models.Network.sourceVoters source | u ∉ later} ∧
      Models.Network.exitReserveWithin source epochs ≤ Models.stake
        (fun u => balanceAt source u.toNat) ((Models.Network.activeVoters source).erase v) := by
  refine ⟨?_, ?_⟩
  · unfold Models.stake
    exact Finset.single_le_sum (f := fun u : ValidatorIndex => balanceAt source u.toNat)
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr voter, dropped⟩)
  · unfold Models.Network.exitReserveWithin Models.stake
    apply Finset.sum_le_sum_of_subset
    intro u member
    obtain ⟨active, due⟩ := Finset.mem_filter.mp member
    refine Finset.mem_erase.mpr ⟨?_, active⟩
    rintro rfl
    -- `v` has exit epoch `FAR_FUTURE_EPOCH`, so the reserve's test fails on it.
    cases found : source.validators.data[u.toNat]? with
    | none => simp [found] at due
    | some validator =>
      rw [found] at noExit
      simp only [Option.map_some, Option.some.injEq] at noExit
      simp [found, noExit] at due

#print axioms dropped_voter_unreserved

/-- The source reads validator 1 alone at its own epoch, 11. -/
theorem source_voters : getActiveValidatorIndices source (getCurrentEpoch source) = [1] := by
  decide +kernel

#print axioms source_voters

/-- From PQ an orbit redraw drops a source attester that has no exit.

Validator 1 is the attesting set of the source's epoch 11.

The redrawn sets of epochs 12 and 13 hold validator 0 instead.

Validator 1's exit epoch is still `FAR_FUTURE_EPOCH`. -/
theorem redraw_drops :
    getActiveValidatorIndices source (getCurrentEpoch source) = [1] ∧
      getActiveValidatorIndices redrawn 12 = [0] ∧ getActiveValidatorIndices redrawn 13 = [0] ∧
      redrawn.validators.data[1]?.map (·.exitEpoch) = some FAR_FUTURE_EPOCH := by
  have ring := redrawn_ring
  simp only [readRing, Prod.mk.injEq] at ring
  exact ⟨source_voters, ring.2.2.1, ring.2.2.2.1, ring.2.2.2.2⟩

#print axioms redraw_drops

/-- The window epoch 13 omits 32 ETH of source stake, while no exit is due within two epochs.

So "omitted stake ≤ exits due" fails from PQ. -/
theorem omitted_exceeds_reserve :
    Models.stake (fun v => balanceAt source v.toNat)
        {v ∈ Models.Network.sourceVoters source | v ∉ getActiveValidatorIndices redrawn 13} =
      32000000000 ∧
      Models.Network.exitReserveWithin source 2 = 0 := by
  have ring := redrawn_ring
  simp only [readRing, Prod.mk.injEq] at ring
  unfold Models.Network.sourceVoters Models.Network.exitReserveWithin Models.Network.activeVoters
  rw [source_voters, ring.2.2.2.1]
  decide +kernel

#print axioms omitted_exceeds_reserve

/-- The witness is an instance of `dropped_voter_unreserved`: validator 1 at window epoch 13. -/
theorem redraw_instance :
    balanceAt source 1 ≤ Models.stake (fun u => balanceAt source u.toNat)
        {u ∈ Models.Network.sourceVoters source | u ∉ getActiveValidatorIndices redrawn 13} ∧
      Models.Network.exitReserveWithin source 2 ≤ Models.stake
        (fun u => balanceAt source u.toNat) ((Models.Network.activeVoters source).erase 1) := by
  obtain ⟨voters, -, at13, -⟩ := redraw_drops
  exact dropped_voter_unreserved (v := 1) (later := getActiveValidatorIndices redrawn 13)
    (by rw [voters]; simp) (by rw [at13]; decide) (by decide +kernel) 2

#print axioms redraw_instance

end EthLib.Consensus.OrbitRedrawControl
