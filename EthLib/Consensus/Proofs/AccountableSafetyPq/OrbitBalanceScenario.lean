module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalancePricing
public import EthLib.Consensus.Proofs.Transition.AttestingSetsSized

/-!
# The orbit balance scenario

A labelled scenario for pricing an orbit at its own balance.

At each state along the tail, it bounds the active validators outside each attesting set's core.

Their effective balance is at most `b`.

The orbit is drawn from the active validators outside the core.

So the scenario bounds the candidate pool of every draw along the tail.

It is stated on active validators rather than on the candidate list itself.

A validator drawn into an orbit can be slashed after the draw and before its rewards are read.

It stays in the set and remains reward-eligible, but it is no longer a candidate.

The candidate-list form would leave that member unbounded.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **Labelled scenario: the orbit's candidates hold at most `b` along the tail.**

At every state along the tail, the scenario reads every attesting set the state holds.

Every validator active at the set's epoch and outside its core has effective balance at most `b`.

The scenario fails when any active validator outside the core holds more than `b` during the tail.

A switch to compounding and a consolidation can do that.

It is a scenario premise, not a protocol fact. -/
def OrbitBalanceScenario {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (b : Nat) : Prop :=
  ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
    (rest : Run config checks m y), tail = pre.append rest →
    ∀ (pq : .pq ≤ m.fork) (epoch : Epoch) (set : AttestingSet preset),
      getAttestingSet m.state pq epoch = .ok set →
      ∀ (j : Nat) (v : Validator), m.state.validators.data[j]? = some v →
        j ∉ set.core.data.toList.map (·.toNat) →
        isActiveValidator v epoch = true →
        v.effectiveBalance.toNat ≤ b

/-- An orbit member read along the tail is active at the set's epoch and outside its core. -/
theorem orbitMember_active_notCore {m : ForkedBeaconState preset}
    (wellFormed : AttestingSetsWellFormed m.state)
    {pq : .pq ≤ m.fork} {epoch : Epoch} {set : AttestingSet preset}
    (read : getAttestingSet m.state pq epoch = .ok set)
    {index : ValidatorIndex} (member : index ∈ set.orbit.data.toList)
    {v : Validator} (found : m.state.validators.data[index.toNat]? = some v) :
    isActiveValidator v epoch = true ∧
      index.toNat ∉ set.core.data.toList.map (·.toNat) := by
  have inMembers : index ∈ set.members := by
    rw [AttestingSet.members_eq_mergeSort, List.mem_mergeSort, List.mem_append]
    exact Or.inr member
  have active := wellFormed.active pq epoch set read index inMembers v found
  have perm : set.members.Perm (set.core.data.toList ++ set.orbit.data.toList) := by
    rw [AttestingSet.members_eq_mergeSort]
    exact List.mergeSort_perm _ _
  have nodup := perm.nodup_iff.mp (wellFormed.nodup pq epoch set read)
  have disjoint := (List.nodup_append.mp nodup).2.2
  have notCore : index ∉ set.core.data.toList := fun inCore =>
    disjoint index inCore index member rfl
  refine ⟨active, ?_⟩
  intro inMap
  obtain ⟨x, hx, same⟩ := List.mem_map.mp inMap
  have eq : x = index := UInt64.toNat_inj.mp same
  subst eq
  exact notCore hx

/-- The scenario bounds the effective balance of every orbit member read along the tail. -/
theorem effectiveBalance_le_of_orbitBalanceScenario {x y m : ForkedBeaconState preset}
    {tail : Run config checks x y} (scenario : OrbitBalanceScenario (config := config) tail b)
    {pre : Run config checks x m} {rest : Run config checks m y}
    (split : tail = pre.append rest)
    (wellFormed : AttestingSetsWellFormed m.state)
    {pq : .pq ≤ m.fork} {epoch : Epoch} {set : AttestingSet preset}
    (read : getAttestingSet m.state pq epoch = .ok set)
    {index : ValidatorIndex} (member : index ∈ set.orbit.data.toList)
    {v : Validator} (found : m.state.validators.data[index.toNat]? = some v) :
    v.effectiveBalance.toNat ≤ b := by
  obtain ⟨active, notCore⟩ := orbitMember_active_notCore wellFormed read member found
  exact scenario pre rest split pq epoch set read index.toNat v found notCore active

open DirectSafety DirectSafety.Apriori.Internal in
/-- Under the scenario, the orbit's eligible weight is at most `ORBIT_SIZE` balances of `b`. -/
theorem orbitWeight_le_orbitSize_of_scenario {x y m : ForkedBeaconState preset}
    {tail : Run config checks x y} (scenario : OrbitBalanceScenario (config := config) tail b)
    {pre : Run config checks x m} {rest : Run config checks m y}
    (split : tail = pre.append rest)
    (wellFormed : AttestingSetsWellFormed m.state)
    (sized : AttestingSetsSized config m.state)
    {pq : .pq ≤ m.fork} {epoch : Epoch} {set : AttestingSet preset}
    (read : getAttestingSet m.state pq epoch = .ok set) (S : Finset Nat) :
    orbitWeight m.state set S ≤ config.ORBIT_SIZE.toNat * b := by
  let O := set.orbit.data.toList.map (·.toNat)
  have sizes := sized pq epoch set read
  unfold orbitWeight
  rw [← Finset.sum_filter]
  have sub : S.filter (· ∈ O) ⊆ O.toFinset := fun j member =>
    List.mem_toFinset.mpr (Finset.mem_filter.mp member).2
  have card : (S.filter (· ∈ O)).card ≤ config.ORBIT_SIZE.toNat :=
    (Finset.card_le_card sub).trans ((List.toFinset_card_le O).trans
      (by simpa [O] using sizes.2))
  calc ∑ j ∈ S.filter (· ∈ O), eligibleWeight m.state j
      ≤ (S.filter (· ∈ O)).card * b := by
        rw [← smul_eq_mul]
        refine Finset.sum_le_card_nsmul _ _ _ fun j member => ?_
        have inOrbit : j ∈ O := (Finset.mem_filter.mp member).2
        obtain ⟨index, indexMem, rfl⟩ := List.mem_map.mp inOrbit
        unfold eligibleWeight
        split
        · rename_i v found
          split
          · exact effectiveBalance_le_of_orbitBalanceScenario scenario split wellFormed
              read indexMem found
          · exact Nat.zero_le _
        · exact Nat.zero_le _
    _ ≤ config.ORBIT_SIZE.toNat * b := Nat.mul_le_mul_right _ card

end EthLib.Consensus