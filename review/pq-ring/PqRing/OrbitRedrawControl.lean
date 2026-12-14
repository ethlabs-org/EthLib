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
  It has three validators of 32 ETH, all active.
  Validator 1 has no exit; validators 0 and 2 have exit epoch 1000.
- The configuration `small` is the minimal one with `CORE_SIZE = 0` and `ORBIT_SIZE = 1`.
  So each set is an orbit of one validator, drawn from the candidates `[0, 1, 2]`.
- The ring holds the sets of epochs 10, 11 and 12, each tagged with its epoch.
  Each is the set that `computeAttestingSet` gives for its epoch (`drawn_10` to `drawn_12`).
  Only the epoch's seed differs between the draws.
- `processAttestingSetUpdate`, the PQ epoch step, succeeds on `source` (`redrawn_ok`).
  It writes the set of epoch 13 over that of epoch 10 (`redrawn_ring`).
- `redraw_drops`: validator 1 is the set of the source's epoch 11.
  The sets of epochs 12 and 13 hold validator 0 instead, and validator 1 has no exit.
- `omitted_exceeds_reserve`: over a window of two epochs, epoch 13 omits 32 ETH of source stake.
  The near exit reserve of that window is 0.

**Not shown:**

- That a run from genesis reaches such a state.
  The control does not run the other steps of the epoch transition, nor the slots between epochs.
- That a run state at epoch 13 holds the set that the update of epoch 11 wrote.
  The ring keeps a set until the update two epochs later overwrites its position.
  No run is checked.
- The same redraw at the minimal and mainnet core and orbit sizes, 6144 and 2048 on both.
  An empty core keeps every sort in the kernel to one element.
  The kernel does not reduce `List.mergeSort` on more.

**Why an empty core does not empty the claim:**

- The spec at 196f71028 sets `CORE_SIZE` as a configuration value.
  It states only `CORE_SIZE + ORBIT_SIZE ≤ ATTESTING_SET_LIMIT`, which 0 meets.
- The library's `Config` has no lower bound either.
  Neither shipped configuration uses 0, and some library lemmas assume `CORE_SIZE ≠ 0`.
- The mechanism does not read the core.
  `dropped_voter_unreserved` holds at every fork, configuration and core size.
  A source voter that a later read omits, and that has no exit, adds its stake to the omitted stake.
  It adds nothing to the near exit reserve.
  The control is its instance (`redraw_instance`).
  A core only changes which validators the orbit is drawn from.
-/

namespace EthLib.Consensus.OrbitRedrawControl

open Base Uint64

/-- A source voter that a later read omits, and that has no exit, adds its stake to the omission.

It adds nothing to the near exit reserve.

This holds at every fork, configuration and core size, since it reads only the source and the read.
-/
theorem dropped_voter_unreserved {preset : Preset} {fork : Fork} {source : BeaconState preset fork}
    {later : List ValidatorIndex} {v : ValidatorIndex}
    (voter : v ∈ getActiveValidatorIndices source (getCurrentEpoch source)) (dropped : v ∉ later)
    (noExit : source.validators.data[v.toNat]?.map (·.exitEpoch) = some FAR_FUTURE_EPOCH)
    (epochs : ℕ) :
    balanceAt source v.toNat ≤ Models.stake (fun u => balanceAt source u.toNat)
        {u ∈ Models.Network.sourceVoters source | u ∉ later} ∧
      (source.validators.data[v.toNat]?).any (fun validator =>
        validator.exitEpoch != FAR_FUTURE_EPOCH &&
          decide ((getCurrentEpoch source).toNat < validator.exitEpoch.toNat) &&
          decide (validator.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + epochs)) =
        false := by
  refine ⟨?_, ?_⟩
  · unfold Models.stake
    exact Finset.single_le_sum (f := fun u : ValidatorIndex => balanceAt source u.toNat)
      (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr voter, dropped⟩)
  · cases found : source.validators.data[v.toNat]? with
    | none => simp
    | some validator =>
      rw [found] at noExit
      simp only [Option.map_some, Option.some.injEq] at noExit
      simp [noExit]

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
      (source.validators.data[(1 : ValidatorIndex).toNat]?).any (fun validator =>
        validator.exitEpoch != FAR_FUTURE_EPOCH &&
          decide ((getCurrentEpoch source).toNat < validator.exitEpoch.toNat) &&
          decide (validator.exitEpoch.toNat ≤ (getCurrentEpoch source).toNat + 2)) = false := by
  obtain ⟨voters, -, at13, -⟩ := redraw_drops
  exact dropped_voter_unreserved (v := 1) (later := getActiveValidatorIndices redrawn 13)
    (by rw [voters]; simp) (by rw [at13]; decide) (by decide +kernel) 2

#print axioms redraw_instance

end EthLib.Consensus.OrbitRedrawControl
