module

public import EthLib.Consensus.Proofs.Transition.AttestingSetsCounted
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadChain
public import EthLib.Consensus.Proofs.Transition.Totality.OrbitRewards

/-!
# Proofs: the orbit's candidate count stays below `2^26` along a run

From PQ an orbit attester's rewards scale by `orbitCandidateCount` over the size of the orbit.

`OrbitScaleFit` asks that count to be below `2^26`, so that the scaled deltas fit 64 bits.

Along a run every set that a state reads counts at most its registry (`Run.attestingSetsCounted`).

The registry is at most its load, and a run's blocks raise the load by at most their bounds.

That is `Run.registryLoad_le_limit`.

So a run that leaves room below `2^26` keeps every count below `2^26` (r909 item 4).
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **From PQ, every attesting set that a run's last state reads counts fewer than `2^26`.**

The count is `orbitCandidateCount`, the candidates outside the core that the orbit was drawn from.

The run's first state must count within its registry, as every state before PQ does.

That is `AttestingSetsCounted.of_lt`.

Its weighted load plus the weighted bounds of its blocks must stay within `2^26 - 1`.

`Run.registryWithinLimit` asks the same for the preset's limit.

That room is cumulative: the bounds sum every deposit and request since the start, top-ups included.

A run that starts late, for example at PQ, keeps it near the registry's size. -/
theorem Run.orbitCandidateCount_lt {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (start : AttestingSetsCounted first.state)
    (room : registryLoadFactor first.fork * registryLoad first.state + run.loadBound ≤
      registryLoadFactor last.fork * (2 ^ 26 - 1))
    (pq : .pq ≤ last.fork) (epoch : Epoch) {attestingSet : AttestingSet preset}
    (held : getAttestingSet last.state pq epoch = .ok attestingSet) :
    attestingSet.orbitCandidateCount.toNat < 2 ^ 26 := by
  have counted := run.attestingSetsCounted start pq epoch attestingSet held
  have loaded := run.registryLoad_le_limit room
  have sized : last.state.validators.data.size ≤ registryLoad last.state := Nat.le_add_right _ _
  omega

/-- From a start before PQ, the count of each set read is below `2^26` when the run leaves room. -/
theorem Run.orbitCandidateCount_lt_of_lt {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (early : first.fork < .pq)
    (room : registryLoadFactor first.fork * registryLoad first.state + run.loadBound ≤
      registryLoadFactor last.fork * (2 ^ 26 - 1))
    (pq : .pq ≤ last.fork) (epoch : Epoch) {attestingSet : AttestingSet preset}
    (held : getAttestingSet last.state pq epoch = .ok attestingSet) :
    attestingSet.orbitCandidateCount.toNat < 2 ^ 26 :=
  run.orbitCandidateCount_lt (AttestingSetsCounted.of_lt early _) room pq epoch held

/-- **From PQ, a run gives `OrbitScaleFitAt`'s count bound, so the fit needs only its two ratios.**

At the run's last state, the orbit of every set read at the epoch must be at most its count.

The count must also be at most `scale` times the orbit.

`Run.orbitCandidateCount_lt` gives the middle conjunct, that the count is below `2^26`. -/
theorem OrbitScaleFitAt.of_run {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (start : AttestingSetsCounted first.state)
    (room : registryLoadFactor first.fork * registryLoad first.state + run.loadBound ≤
      registryLoadFactor last.fork * (2 ^ 26 - 1))
    (pq : .pq ≤ last.fork) (epoch : Epoch) {scale : Nat}
    (ratios : ∀ set : AttestingSet preset, getAttestingSet last.state pq epoch = .ok set →
      set.orbit.data.size ≤ set.orbitCandidateCount.toNat ∧
        set.orbitCandidateCount.toNat ≤ scale * set.orbit.data.size) :
    OrbitScaleFitAt last.state pq epoch scale := fun set held =>
  ⟨(ratios set held).1, run.orbitCandidateCount_lt start room pq epoch held, (ratios set held).2⟩

end EthLib.Consensus
