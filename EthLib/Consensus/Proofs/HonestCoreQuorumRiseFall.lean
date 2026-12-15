module

public import EthLib.Consensus.Proofs.HonestCoreQuorumLight
public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalance
import EthLib.Consensus.Proofs.Transition.RunAttestingSets

/-!
# The rise and fall premises of the honest core quorum (pq-orbit-swarm task 457)

`quorum_of_x` and `quorum_of_genesis_top` take the rise and the fall as premises over all runs.

This module discharges them on a run from genesis, through the window ledger of task 381.

A core of a later state `t` within two epochs of `s` has each member in the registry at `s`.

That comes from the activity that a run from PQ keeps up to `activityFixedEpoch s`.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## A core member of a later state is in the registry at an earlier one -/

/-- From PQ, a position active at an epoch at most two after `s` at a later state is active at `s`.

A run from PQ keeps the activity of each epoch up to `activityFixedEpoch s`.

With `2 ≤ MAX_SEED_LOOKAHEAD`, that fixed epoch is at least two epochs after `s`. -/
theorem Run.isActiveAt_of_late {s t : ForkedBeaconState preset} (run : Run config checks s t)
    (pq : .pq ≤ s.fork) (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) {epoch : Epoch}
    (early : epoch.toNat ≤ (getCurrentEpoch s.state).toNat + 2) {i : Nat}
    (active : isActiveAt t.state epoch i = true) : isActiveAt s.state epoch i = true := by
  have kept := activeKept_of_chainSteps_of_pq run.chainSteps pq
  have fixed : epoch ≤ activityFixedEpoch s.state := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat]
    have := epoch.toNat_lt
    omega
  rw [← kept epoch fixed i]
  exact active

/-- From PQ, each member of the core of `t`'s epoch is in the registry at an earlier `s`.

`t` is within two epochs of `s`, and its attesting sets are well formed, as a run keeps them.

A validator added after `s` is not active by then, so it is in no core. -/
theorem Run.core_lt_size {s t : BeaconState preset .pq}
    (run : Run config checks ⟨.pq, s⟩ ⟨.pq, t⟩)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (sets : AttestingSetsWellFormed t)
    (early : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch s).toNat + 2)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {v : ValidatorIndex} (member : v ∈ attestingSet.core.data) :
    v.toNat < s.validators.data.size := by
  have listed : v ∈ attestingSet.members := by
    unfold AttestingSet.members
    exact Base.mem_mergeSort.mpr (List.mem_append_left _ (by simpa using member))
  have inside := sets.inRange (by decide) _ attestingSet read v listed
  obtain ⟨w, found⟩ : ∃ w, t.validators.data[v.toNat]? = some w :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  have activeT : isActiveAt t (getCurrentEpoch t) v.toNat = true :=
    isActiveAt_eq_true_iff.mpr
      ⟨w, found, sets.active (by decide) _ attestingSet read v listed w found⟩
  have activeS := run.isActiveAt_of_late (Nat.le_refl _) seedLookahead early activeT
  obtain ⟨_, foundS, -⟩ := isActiveAt_eq_true_iff.mp activeS
  exact (Array.getElem?_eq_some_iff.mp foundS).1

/-! ## The rise of each subset of a core -/

/-- The charges of the rise of the members `S`, from `x`: task 381's `position_rise` per member.

Each member pays its credits, the window term, its opening surplus at `x` and its cap's rise. -/
noncomputable def subsetRiseCharges (x t : BeaconState preset .pq)
    (events : List (BalanceEvent preset)) (S : Finset ValidatorIndex) : Nat :=
  ∑ v ∈ S, (StakeFall.credits v.toNat events + StakeFall.windowTerm preset +
    DirectSafety.openingSurplusAt ⟨.pq, x⟩ v.toNat +
      (StakeFall.capAt ⟨.pq, t⟩ v.toNat - StakeFall.capAt ⟨.pq, x⟩ v.toNat))

/-- From PQ, each subset `S` of the core of `t` rises from `s` by at most its charges from `x`.

`s` is on a run from `x`, and `t` is within two epochs of `s` on a run from `s`.

The events are the replay of the run from `x` to `t`.

This is the shape of `subsetRises`; `S` the whole core gives the net `rises`. -/
theorem subsetRise_le_charges {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) {x s t : BeaconState preset .pq}
    (history : Run config checks g ⟨.pq, x⟩) (pre : Run config checks ⟨.pq, x⟩ ⟨.pq, s⟩)
    (rest : Run config checks ⟨.pq, s⟩ ⟨.pq, t⟩) (caps : CapOrder preset)
    (bands : preset.IncrementWithinUpwardBand)
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat) (sets : AttestingSetsWellFormed t)
    (early : (getCurrentEpoch t).toNat ≤ (getCurrentEpoch s).toNat + 2)
    {high : Nat} (cover : (getCurrentEpoch t).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    (replayed : (pre.append rest).balanceEvents high = .ok events)
    {attestingSet : AttestingSet preset}
    (read : getAttestingSet t (by decide) (getCurrentEpoch t) = .ok attestingSet)
    {S : Finset ValidatorIndex} (sub : S ⊆ attestingSet.core.data.toList.toFinset) :
    stake (fun v => balanceAt t v.toNat) S ≤
      stake (fun v => balanceAt s v.toNat) S + subsetRiseCharges x t events S := by
  unfold stake subsetRiseCharges
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v member => ?_
  have inCore : v ∈ attestingSet.core.data := by simpa using sub member
  have inside := rest.core_lt_size seedLookahead sets early read inCore
  have one := DirectSafety.position_rise genesis history pre rest (Nat.le_refl _) caps bands
    inside cover replayed
  show effectiveAt ⟨.pq, t⟩ v.toNat ≤ effectiveAt ⟨.pq, s⟩ v.toNat + _
  omega

end EthLib.Consensus
