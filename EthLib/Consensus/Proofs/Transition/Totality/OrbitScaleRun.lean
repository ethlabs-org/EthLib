module

public import EthLib.Consensus.Proofs.Transition.AttestingSetsCounted
public import EthLib.Consensus.Proofs.Transition.OrbitSizes
public import EthLib.Consensus.Proofs.Transition.Totality.RegistryLoadChain
public import EthLib.Consensus.Proofs.Transition.Totality.OrbitRewards
public import EthLib.Consensus.Proofs.Transition.Totality.Rewards

/-!
# Proofs: the orbit scaling fit along a run

From PQ an orbit attester's rewards scale by the candidate count `C` over the orbit size `K`.

The scaling fit asks `K ≤ C`, `C < 2^26` and `C ≤ scale * K` of the set of an epoch.

On a run from before PQ, `C` is at most the registry and `K = min ORBIT_SIZE C`.

So the fit holds for a registry below `2^26` and within `scale * ORBIT_SIZE`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-! ## The candidate count along a run -/

/-- **From PQ, every attesting set that a run's last state reads counts fewer than `2^26`.**

The run's first state must count within its registry, as every state before PQ does.

Its weighted load plus the weighted bounds of its blocks must stay within `2^26 - 1`. -/
theorem Run.orbitCandidateCount_lt {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (start : AttestingSetsCounted first.state)
    -- The room is cumulative: the bounds sum every deposit and request since the start.
    --
    -- A run that starts late, for example at PQ, keeps it near the size of the registry.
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

/-! ## The scaling fit of a state whose orbits have the size of their draw -/

/-- **With orbits of the size of their draw, the scaling fit is a condition on the counts alone.**

Each set read at the epoch must count `C < 2^26` candidates, with `C ≤ scale * min ORBIT_SIZE C`.

So the fit fails at a count of `2^26` or more, and at a count above `scale * ORBIT_SIZE`. -/
theorem OrbitSizes.orbitScaleFitAt_iff {state : BeaconState preset fork}
    (sizes : OrbitSizes config state) (pq : .pq ≤ fork) (epoch : Epoch) (scale : Nat) :
    OrbitScaleFitAt state pq epoch scale ↔
      ∀ set : AttestingSet preset, getAttestingSet state pq epoch = .ok set →
        set.orbitCandidateCount.toNat < 2 ^ 26 ∧
          set.orbitCandidateCount.toNat ≤
            scale * min config.ORBIT_SIZE.toNat set.orbitCandidateCount.toNat := by
  constructor
  · intro fit set read
    obtain ⟨-, few, scaled⟩ := fit set read
    rw [(sizes pq epoch set read).2] at scaled
    exact ⟨few, scaled⟩
  · intro bounds set read
    obtain ⟨few, scaled⟩ := bounds set read
    -- The orbit holds `min ORBIT_SIZE C` validators, which is at most `C`.
    have drawn := (sizes pq epoch set read).2
    rw [drawn]
    exact ⟨Nat.min_le_right _ _, few, scaled⟩

/-- **With orbits of the size of their draw, a small registry gives the fit at every epoch.**

The registry must be below `2^26` and within `scale * ORBIT_SIZE`.

It bounds the candidate count of each set read. -/
theorem OrbitSizes.orbitScaleFitAt {state : BeaconState preset fork}
    (sizes : OrbitSizes config state) (pq : .pq ≤ fork) (epoch : Epoch) {scale : Nat}
    (few : state.validators.data.size < 2 ^ 26)
    (seats : state.validators.data.size ≤ scale * config.ORBIT_SIZE.toNat) :
    OrbitScaleFitAt state pq epoch scale := by
  refine (sizes.orbitScaleFitAt_iff pq epoch scale).mpr fun set read => ?_
  have counted := (sizes pq epoch set read).1
  refine ⟨Nat.lt_of_le_of_lt counted few, ?_⟩
  rcases Nat.le_total set.orbitCandidateCount.toNat config.ORBIT_SIZE.toNat with small | large
  · -- The pool fits the orbit, so `K = C`, and `C ≤ scale * C` needs `1 ≤ scale` or `C = 0`.
    rw [Nat.min_eq_right small]
    rcases Nat.eq_zero_or_pos scale with rfl | positive
    · -- No seat is allowed, so the registry is empty and no candidate is counted.
      rw [Nat.zero_mul] at seats ⊢
      exact Nat.le_trans counted seats
    · exact Nat.le_mul_of_pos_left _ positive
  · -- The pool is larger than the orbit, so `K = ORBIT_SIZE`, and the registry bounds `C`.
    rw [Nat.min_eq_left large]
    exact Nat.le_trans counted seats

/-! ## The scaling fit along a run -/

/-- **On a run from before PQ, a small registry gives the last state the fit at every epoch.**

The registry of the last state must be below `2^26` and within `scale * ORBIT_SIZE`.

The run gives the size of each orbit's draw, so the fit needs no premise on the sets. -/
theorem Run.orbitScaleFitAt_of_lt {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (early : first.fork < .pq)
    (pq : .pq ≤ last.fork) (epoch : Epoch) {scale : Nat}
    (few : last.state.validators.data.size < 2 ^ 26)
    (seats : last.state.validators.data.size ≤ scale * config.ORBIT_SIZE.toNat) :
    OrbitScaleFitAt last.state pq epoch scale :=
  (run.orbitSizes early).orbitScaleFitAt pq epoch few seats

/-- **On a run from before PQ that leaves room, the last state meets the fit at every epoch.**

The weighted load at the start plus the weighted bounds of the blocks must stay within a limit.

The limit is the smaller of `2^26 - 1` and `scale * ORBIT_SIZE`, weighted by the last fork. -/
theorem OrbitScaleFitAt.of_run {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (early : first.fork < .pq) {scale : Nat}
    -- The room is cumulative: the bounds sum every deposit and request since the start.
    (room : registryLoadFactor first.fork * registryLoad first.state + run.loadBound ≤
      registryLoadFactor last.fork * min (2 ^ 26 - 1) (scale * config.ORBIT_SIZE.toNat))
    (pq : .pq ≤ last.fork) (epoch : Epoch) :
    OrbitScaleFitAt last.state pq epoch scale := by
  have sized : last.state.validators.data.size ≤ registryLoad last.state := Nat.le_add_right _ _
  have loaded := Nat.le_trans sized (run.registryLoad_le_limit room)
  exact run.orbitScaleFitAt_of_lt early pq epoch
    (Nat.lt_of_le_of_lt (Nat.le_trans loaded (Nat.min_le_left _ _)) (by decide))
    (Nat.le_trans loaded (Nat.min_le_right _ _))

/-- **On a run from genesis that leaves room, the last state meets both recent fits.**

They are the fits at the previous and the current epoch.

The honest attestation budget reads these two from PQ. -/
theorem Run.orbitScaleFitAt_recent_of_genesis {g last : ForkedBeaconState preset}
    (run : Run config checks g last) (genesis : Genesis config checks g) {scale : Nat}
    (room : registryLoadFactor g.fork * registryLoad g.state + run.loadBound ≤
      registryLoadFactor last.fork * min (2 ^ 26 - 1) (scale * config.ORBIT_SIZE.toNat))
    (pq : .pq ≤ last.fork) :
    OrbitScaleFitAt last.state pq (getPreviousEpoch last.state) scale ∧
      OrbitScaleFitAt last.state pq (getCurrentEpoch last.state) scale :=
  -- A genesis state is at Phase 0, so the run starts before PQ.
  have early : g.fork < .pq := Nat.lt_trans genesis.before (by decide)
  ⟨.of_run run early room pq _, .of_run run early room pq _⟩

/-! ## The base reward bound on mainnet -/

/-- On mainnet the base reward bound at the largest cap, 8192 ETH, is 16 579 846 144 Gwei. -/
theorem baseRewardCeiling_mainnet : Preset.mainnet.baseRewardCeiling = 16579846144 := by
  have root : (Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat).sqrt = 31622 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [Preset.baseRewardCeiling, Preset.largestEffectiveBalance, root]
  decide

/-- On mainnet the base reward bound times `2^26` fits in 64 bits.

The honest attestation budget asks this from PQ. -/
theorem baseRewardCeiling_mul_lt_mainnet : Preset.mainnet.baseRewardCeiling * 2 ^ 26 < 2 ^ 64 := by
  rw [baseRewardCeiling_mainnet]
  decide

end EthLib.Consensus
