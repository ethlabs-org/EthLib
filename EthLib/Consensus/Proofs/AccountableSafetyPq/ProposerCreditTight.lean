module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalancePricing
public import EthLib.Consensus.Proofs.AccountableSafetyPq.OrbitBalanceScenario
public import EthLib.Consensus.Proofs.Transition.AttestingKept
public import EthLib.Consensus.Proofs.Transition.RingHolds

set_option maxHeartbeats 1000000

/-!
# The proposer credits at per-epoch attesting-set weights

The penalty bound prices a run's proposer credits with one reward weight over the whole window.

The weight then carries the union of the window's orbits.

Here each flag list is weighed at its own target epoch.

Only the members of that epoch's attesting set weigh anything.

The orbit part is priced at `ORBIT_SIZE` caps, as the penalty `_card` form does.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

open BlockLedger

/-- The base reward of a balance at the floor `T` of the base-reward total. -/
def balanceRewardAt (preset : Preset) (T balance : Nat) : Nat :=
  balance / preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
    (preset.EFFECTIVE_BALANCE_INCREMENT.toNat * preset.BASE_REWARD_FACTOR.toNat / T.sqrt)

/-- The cap's base reward is the balance reward at `MAX_EFFECTIVE_BALANCE_IZAR`. -/
theorem capRewardAt_eq (preset : Preset) (T : Nat) :
    capRewardAt preset T =
      balanceRewardAt preset T preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := rfl

/-- The weight of a position of an attesting set: the orbit's weight, else the core's, else zero. -/
def attestingWeight (coreW orbW : Nat) (set : AttestingSet preset) (j : Nat) : Nat :=
  if j ∈ set.orbit.data.toList.map (·.toNat) then orbW
  else if j ∈ set.core.data.toList.map (·.toNat) then coreW
  else 0

/-- The weight of an epoch's attesting set at a state. -/
def attestingBase (coreW orbW : Nat) {fork : Fork} (s : BeaconState preset fork)
    (epoch : Epoch) (j : Nat) : Nat :=
  if pq : .pq ≤ fork then
    match getAttestingSet s pq epoch with
    | .ok set => attestingWeight coreW orbW set j
    | .error _ => 0
  else 0

/-- The two recent flag lists, each weighed at its own target epoch's attesting set. -/
def attestingPotential (coreW orbW count : Nat) {fork : Fork} (s : BeaconState preset fork) : Nat :=
  if altair : .altair ≤ fork then
    flagSumOf (attestingBase coreW orbW s (getPreviousEpoch s)) count
        (s.previousEpochParticipation altair) +
      flagSumOf (attestingBase coreW orbW s (getCurrentEpoch s)) count
        (s.currentEpochParticipation altair)
  else 0

/-- The previous flag list, weighed at the previous epoch's attesting set. -/
def previousAttestingPotential (coreW orbW count : Nat) {fork : Fork}
    (s : BeaconState preset fork) : Nat :=
  if altair : .altair ≤ fork then
    flagSumOf (attestingBase coreW orbW s (getPreviousEpoch s)) count
      (s.previousEpochParticipation altair)
  else 0

/-- A position outside the core and the orbit weighs nothing. -/
theorem attestingWeight_eq_zero {coreW orbW : Nat} {set : AttestingSet preset} {j : Nat}
    (core : j ∉ set.core.data.toList.map (·.toNat))
    (orbit : j ∉ set.orbit.data.toList.map (·.toNat)) :
    attestingWeight coreW orbW set j = 0 := by
  simp [attestingWeight, core, orbit]

/-- The attesting weight is at most the core's and the orbit's separate weights. -/
theorem attestingWeight_le (coreW orbW : Nat) (set : AttestingSet preset) (j : Nat) :
    attestingWeight coreW orbW set j ≤
      (if j ∈ set.orbit.data.toList.map (·.toNat) then orbW else 0) +
        (if j ∈ set.core.data.toList.map (·.toNat) then coreW else 0) := by
  unfold attestingWeight
  split <;> split <;> omega

/-- A list of flags weighs at most its attesting set's core and orbit weights. -/
theorem flagSumOf_attestingWeight_le {fork : Fork} (coreW orbW : Nat)
    (set : AttestingSet preset) (count : Nat) (p : EpochParticipation preset fork) :
    flagSumOf (attestingWeight coreW orbW set) count p ≤
      (set.core.data.size * coreW + set.orbit.data.size * orbW) * flagWeightTotal fork := by
  refine (flagSumOf_le _ count p).trans ?_
  have finset (g : Nat → Nat) : ((List.range count).map g).sum =
      ∑ j ∈ Finset.range count, g j := by
    simp [Finset.sum, Finset.range, Multiset.range]
  rw [finset]
  refine Nat.mul_le_mul_right _ ?_
  calc ∑ j ∈ Finset.range count, attestingWeight coreW orbW set j
      ≤ ∑ j ∈ Finset.range count,
          ((if j ∈ set.orbit.data.toList.map (·.toNat) then orbW else 0) +
            (if j ∈ set.core.data.toList.map (·.toNat) then coreW else 0)) :=
        Finset.sum_le_sum fun j _ => attestingWeight_le coreW orbW set j
    _ = (∑ j ∈ Finset.range count,
            (if j ∈ set.orbit.data.toList.map (·.toNat) then orbW else 0)) +
          ∑ j ∈ Finset.range count,
            (if j ∈ set.core.data.toList.map (·.toNat) then coreW else 0) :=
        Finset.sum_add_distrib
    _ ≤ set.orbit.data.size * orbW + set.core.data.size * coreW := by
        have indicator (l : List ValidatorIndex) (W : Nat) :
            (∑ j ∈ Finset.range count, (if j ∈ l.map (·.toNat) then W else 0)) ≤
              l.length * W := by
          rw [← Finset.sum_filter]
          have sub : (Finset.range count).filter (fun j => j ∈ l.map (·.toNat)) ⊆
              (l.map (·.toNat)).toFinset := by
            intro j member
            exact List.mem_toFinset.mpr (Finset.mem_filter.mp member).2
          have card : ((Finset.range count).filter fun j => j ∈ l.map (·.toNat)).card ≤
              l.length := by
            have := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
            simpa using this
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ card
        have orbit := indicator set.orbit.data.toList orbW
        have core := indicator set.core.data.toList coreW
        simpa [Nat.add_comm] using Nat.add_le_add orbit core
    _ = (set.core.data.size * coreW + set.orbit.data.size * orbW) := by ring

/-- At a state with sized attesting sets, a list weighs at most `CORE_SIZE` core weights.

The orbit adds at most `ORBIT_SIZE` orbit weights. -/
theorem flagSumOf_attestingBase_le {fork : Fork} (coreW orbW count : Nat)
    (s : BeaconState preset fork) (pq : .pq ≤ fork) (epoch : Epoch)
    (sized : AttestingSetsSized config s) (p : EpochParticipation preset fork) :
    flagSumOf (attestingBase coreW orbW s epoch) count p ≤
      (config.CORE_SIZE.toNat * coreW + config.ORBIT_SIZE.toNat * orbW) *
        flagWeightTotal fork := by
  unfold attestingBase
  simp only [dite_eq_left pq]
  cases read : getAttestingSet s pq epoch with
  | error =>
    have zero : ∀ j : Nat,
        ((p.data[j]?).map (fun flags => flagValue fork flags 0)).getD 0 = 0 := by
      intro j
      cases h : p.data[j]? with
      | none => simp
      | some flags => simp [flagValue_zero_base]
    simp [flagSumOf, zero]
  | ok set =>
    have sizes := sized pq epoch set read
    refine (flagSumOf_attestingWeight_le coreW orbW set count p).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ sizes.1)
      (Nat.mul_le_mul_right _ sizes.2))

/-- The base reward read at `index` is at most the balance reward at a balance above it. -/
theorem baseReward_le_balanceRewardAt {fork : Fork} (altair : .altair ≤ fork)
    -- A state, a total balance, a validator index and a base reward.
    {s : BeaconState preset fork} {total : Gwei} {index : ValidatorIndex} {base : Gwei}
    -- The floor `T` on the total is positive.
    {v : Validator} {T balance : Nat} (positive : 0 < T) (config : Config)
    -- The base-reward total of the state is `total`.
    (totalOk : getBaseRewardTotal config s = .ok total)
    -- Under any configuration, that total is at least `T`.
    (floor : ∀ (config : Config) total, getBaseRewardTotal config s = .ok total → T ≤ total.toNat)
    -- The base reward at the index is `base`.
    (baseOk : getBaseReward s total index = .ok base)
    -- The index names the validator `v`.
    (found : s.validators.data[index.toNat]? = some v)
    -- The effective balance of `v` is at most `balance`.
    (balanceLe : v.effectiveBalance.toNat ≤ balance) :
    -- The base reward is at most the reward of `balance` at the floor `T`.
    base.toNat ≤ balanceRewardAt preset T balance := by
  obtain ⟨v', per, found', perOk, baseValue⟩ := getBaseReward_eq_mul_of_altair altair baseOk
  rw [found] at found'
  cases found'
  rw [baseValue, balanceRewardAt]
  exact Nat.mul_le_mul (Nat.div_le_div_right balanceLe)
    (perIncrement_le_floor positive (floor config total totalOk) perOk)

end EthLib.Consensus

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

open BlockLedger

/-- The attesting weight bounds the rewards read at the members of a recent attesting set.

Core members read the base reward of their effective balance.

Orbit members read that reward scaled by candidates over seats, at most `U`.

`orbitCap` bounds the effective balance of every orbit member read. -/
theorem reads_attesting {fork : Fork} (pq : .pq ≤ fork) {s : BeaconState preset fork}
    {T U : Nat} (positive : 0 < T)
    (capped : ∀ v ∈ s.validators.data,
      v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (floor : ∀ (config : Config) total, getBaseRewardTotal config s = .ok total →
      T ≤ total.toNat)
    (uplift : ∀ epoch set, (epoch = getPreviousEpoch s ∨ epoch = getCurrentEpoch s) →
      getAttestingSet s pq epoch = .ok set →
        0 < set.orbit.data.size →
          set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (orbitCap : Nat)
    (orbitBounded : ∀ epoch set, (epoch = getPreviousEpoch s ∨ epoch = getCurrentEpoch s) →
      getAttestingSet s pq epoch = .ok set →
        ∀ index ∈ set.orbit.data.toList, ∀ v, s.validators.data[index.toNat]? = some v →
          v.effectiveBalance.toNat ≤ orbitCap) :
    BlockCredits.ReadsMembers s pq
      (attestingBase (capRewardAt preset T) (max U 1 * balanceRewardAt preset T orbitCap) s) := by
  intro index total reward target set recent read listed totalOk rewardOk
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have baseW : attestingBase (capRewardAt preset T)
      (max U 1 * balanceRewardAt preset T orbitCap) s target index.toNat =
      attestingWeight (capRewardAt preset T)
        (max U 1 * balanceRewardAt preset T orbitCap) set index.toNat := by
    simp only [attestingBase, dite_eq_left pq, read]
  rw [baseW]
  obtain ⟨config, totalOk⟩ := totalOk
  simp only [attesterRewardAt, pq, ↓reduceDIte] at rewardOk
  unfold getAttesterBaseReward at rewardOk
  obtain ⟨baseReward, baseOk, rewardOk⟩ := bind_ok_iff.mp rewardOk
  obtain ⟨set', setOk, rewardOk⟩ := bind_ok_iff.mp rewardOk
  have sameSet : set' = set := by
    rw [read] at setOk
    exact (Except.ok.inj setOk).symm
  rw [sameSet] at rewardOk
  have memberCases : index ∈ set.core.data.toList ∨ index ∈ set.orbit.data.toList := by
    have := listed
    rw [AttestingSet.members_eq_mergeSort, List.mem_mergeSort, List.mem_append] at this
    exact this
  split at rewardOk
  · rename_i outside
    have notOrbit : index ∉ set.orbit.data.toList := by simpa using outside
    have inCore : index ∈ set.core.data.toList := memberCases.resolve_right notOrbit
    have notMap : index.toNat ∉ set.orbit.data.toList.map (·.toNat) := by
      intro mem
      obtain ⟨x, hx, hEq⟩ := List.mem_map.mp mem
      have same : x = index := UInt64.toNat_inj.mp hEq
      subst same
      exact notOrbit hx
    have inMap : index.toNat ∈ set.core.data.toList.map (·.toNat) :=
      List.mem_map.mpr ⟨index, inCore, rfl⟩
    simp only [attestingWeight, notMap, inMap, ↓reduceIte]
    simp only [pure, Except.pure, Except.ok.injEq] at rewardOk
    subst rewardOk
    obtain ⟨v, per, found, perOk, baseValue⟩ := getBaseReward_eq_mul_of_altair altair baseOk
    have ebLe := capped v (Array.mem_of_getElem? found)
    rw [baseValue, capRewardAt]
    exact Nat.mul_le_mul (Nat.div_le_div_right ebLe)
      (perIncrement_le_floor positive (floor config total totalOk) perOk)
  · rename_i member
    have inOrbit : index ∈ set.orbit.data.toList := by simpa using member
    have inMap : index.toNat ∈ set.orbit.data.toList.map (·.toNat) :=
      List.mem_map.mpr ⟨index, inOrbit, rfl⟩
    simp only [attestingWeight, inMap, ↓reduceIte]
    obtain ⟨v, per, found, perOk, baseValue⟩ := getBaseReward_eq_mul_of_altair altair baseOk
    have ebLe := orbitBounded target set recent read index inOrbit v found
    have baseLe : baseReward.toNat ≤ balanceRewardAt preset T orbitCap := by
      rw [baseValue, balanceRewardAt]
      exact Nat.mul_le_mul (Nat.div_le_div_right ebLe)
        (perIncrement_le_floor positive (floor config total totalOk) perOk)
    simp only [liftArith, mapError_ok_iff, bind_ok_iff] at rewardOk
    obtain ⟨product, productOk, seats, seatsOk, quotient⟩ := rewardOk
    obtain ⟨-, productValue⟩ := Uint64.mulChecked_ok_iff.mp productOk
    obtain ⟨nonzero, value⟩ := Uint64.divChecked_ok_iff.mp quotient
    obtain ⟨-, seatsValue⟩ := Uint64.ofNatChecked_ok_iff.mp seatsOk
    have seatsPos : 0 < set.orbit.data.size := by
      rcases Nat.eq_zero_or_pos set.orbit.data.size with zero | pos
      · exact absurd (UInt64.toNat_inj.mp (by rw [seatsValue, zero]; rfl)) nonzero
      · exact pos
    have count := uplift target set recent read seatsPos
    rw [value, productValue, seatsValue]
    calc baseReward.toNat * set.orbitCandidateCount.toNat / set.orbit.data.size
        ≤ baseReward.toNat * (U * set.orbit.data.size) / set.orbit.data.size :=
          Nat.div_le_div_right (Nat.mul_le_mul_left _ count)
      _ = baseReward.toNat * U := by
          rw [← Nat.mul_assoc, Nat.mul_div_cancel _ seatsPos]
      _ ≤ balanceRewardAt preset T orbitCap * max U 1 :=
          Nat.mul_le_mul baseLe (Nat.le_max_left _ _)
      _ = max U 1 * balanceRewardAt preset T orbitCap := Nat.mul_comm _ _

/-- A kept step keeps the attesting reads at a per-epoch weight. -/
theorem Kept.readsAttesting' {fork : Fork} {s t : BeaconState preset fork}
    (kept : BlockCredits.Kept s t) {coreW orbW : Nat} (pq : .pq ≤ fork)
    (held : BlockCredits.ReadsAttesting s pq (attestingBase coreW orbW s)) :
    BlockCredits.ReadsAttesting t pq (attestingBase coreW orbW t) := by
  have sets := kept.sets
  have inRange := AttestingSetsInRange.of_kept sets kept.frame.registryGrows held.1
  refine ⟨inRange, ?_⟩
  intro index total reward target set recent read listed totalOk rewardOk
  have readS : getAttestingSet s pq target = .ok set := by
    rw [← sets.getAttestingSet_eq pq]
    exact read
  have baseS : attestingBase coreW orbW s target index.toNat =
      attestingBase coreW orbW t target index.toNat := by
    simp only [attestingBase, dite_eq_left pq, read, readS]
  rw [← baseS]
  have recentS : target = getPreviousEpoch s ∨ target = getCurrentEpoch s := by
    have previous : getPreviousEpoch t = getPreviousEpoch s := by
      unfold getPreviousEpoch
      rw [kept.steady.epoch]
    rw [previous, kept.steady.epoch] at recent
    exact recent
  have insideS := held.1 pq target set readS index listed
  obtain ⟨config, totalOk⟩ := totalOk
  rw [kept.steady.baseRewardTotal] at totalOk
  have baseEq : getBaseReward t total index = getBaseReward s total index :=
    (getBaseReward_congr insideS (kept.steady.effective_map _ insideS)).symm
  rw [BlockCredits.attesterRewardAt_congr sets baseEq] at rewardOk
  exact held.2 index total reward target set recentS readS listed ⟨config, totalOk⟩ rewardOk

end EthLib.Consensus

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

open BlockLedger

/-- The attesting weight depends only on the attesting sets. -/
theorem attestingBase_congr {fork : Fork} {s t : BeaconState preset fork}
    (sets : SetsKept s t) (coreW orbW : Nat) (epoch : Epoch) :
    attestingBase coreW orbW s epoch = attestingBase coreW orbW t epoch := by
  unfold attestingBase
  split
  · rename_i pq
    rw [sets.getAttestingSet_eq pq epoch]
  · rfl

/-- Past the registry the attesting weight is zero. -/
theorem attestingBase_eq_zero_of_le {fork : Fork} {s : BeaconState preset fork}
    (inRange : AttestingSetsInRange s) (pq : .pq ≤ fork) (epoch : Epoch) {j : Nat}
    (outside : s.validators.data.size ≤ j) (coreW orbW : Nat) :
    attestingBase coreW orbW s epoch j = 0 := by
  unfold attestingBase
  simp only [dite_eq_left pq]
  cases read : getAttestingSet s pq epoch with
  | error => rfl
  | ok set =>
    apply attestingWeight_eq_zero
    · intro mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      have inside := inRange pq epoch set read x (by
        rw [AttestingSet.members_eq_mergeSort, List.mem_mergeSort, List.mem_append]
        exact Or.inl hx)
      omega
    · intro mem
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
      have inside := inRange pq epoch set read x (by
        rw [AttestingSet.members_eq_mergeSort, List.mem_mergeSort, List.mem_append]
        exact Or.inr hx)
      omega

/-- **From PQ, a slot drops at most the previous epoch's attesting-weighted list.**

The weight is the attesting set of each list's own target epoch.

At an epoch boundary the new previous epoch is the old current one, and its set is unchanged.

Inside an epoch nothing drops. -/
theorem slot_flagSum_attesting {z w : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok w) (pq : .pq ≤ z.fork)
    (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (coreW orbW count : Nat)
    (wellFormed : AttestingSetsWellFormed z.state)
    (sized : ParticipationMatches z.state) :
    ∃ d, attestingPotential coreW orbW count z.state ≤
        attestingPotential coreW orbW count w.state + d ∧
      d ≤ previousAttestingPotential coreW orbW count z.state ∧
      (epochAt w = epochAt z → d = 0) := by
  obtain ⟨fork, zs⟩ := z
  obtain ⟨after, afterOk, rfl⟩ := advanceSlotAcross_of_pq pq ok
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have kept := runKept_advanceSlot afterOk
  obtain ⟨run, rfl⟩ := advanceSlot_steps afterOk
  obtain ⟨w, cachedEq⟩ := processSlot_ok run.cachedOk
  have cachedFlags :
      (run.cached.previousEpochParticipation altair = zs.previousEpochParticipation altair) ∧
        run.cached.currentEpochParticipation altair = zs.currentEpochParticipation altair := by
    rw [cachedEq]
    exact ⟨rfl, rfl⟩
  have wellFormedAfter : AttestingSetsWellFormed run.result :=
    wellFormed.of_advanceSlot window.seedRoom pq afterOk
  have epochBound : (getCurrentEpoch zs).toNat + 1 < 2 ^ 64 := by
    have hlt := zs.slot.toNat_lt
    have hdiv : (getCurrentEpoch zs).toNat * preset.SLOTS_PER_EPOCH.toNat ≤ zs.slot.toNat := by
      rw [getCurrentEpoch_toNat]
      exact Nat.div_mul_le_self _ _
    have htwo : 2 * (getCurrentEpoch zs).toNat ≤
        (getCurrentEpoch zs).toNat * preset.SLOTS_PER_EPOCH.toNat := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left (getCurrentEpoch zs).toNat twoSlots
    omega
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨last, epochOk⟩ | ⟨inside, same⟩
  · -- The epoch moves the current list to the previous one and empties the current list.
    have sizedC : ParticipationMatches run.cached := by
      intro a
      rw [cachedEq]
      exact sized a
    have nextEpoch : getCurrentEpoch run.result = getCurrentEpoch zs + 1 := by
      have step := nextSlot_epoch_of_boundary (preset := preset) run.next_toNat last
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, Base.Uint64.toNat_add_of_lt (by simpa using epochBound),
        getCurrentEpoch_toNat]
      exact step
    have addNat : (getCurrentEpoch zs + 1).toNat = (getCurrentEpoch zs).toNat + 1 := by
      rw [Base.Uint64.toNat_add_of_lt (by simpa using epochBound)]
      simp
    have nextDiv : run.next.toNat / preset.SLOTS_PER_EPOCH.toNat =
        zs.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 := by
      have step := congrArg UInt64.toNat nextEpoch
      rw [addNat] at step
      simpa only [getCurrentEpoch_toNat] using step
    have prevEq : getPreviousEpoch run.result = getCurrentEpoch zs := by
      apply UInt64.toNat_inj.mp
      rw [getPreviousEpoch_toNat]
      have positive : getCurrentEpoch run.result ≠ 0 := by
        rw [nextEpoch]
        intro zero
        have z := congrArg UInt64.toNat zero
        rw [addNat] at z
        simp at z
      have prevBound : (getPreviousEpoch run.result).toNat + 1 < 2 ^ 64 := by
        rw [getPreviousEpoch_toNat]
        have current : (getCurrentEpoch run.result).toNat = (getCurrentEpoch zs).toNat + 1 := by
          rw [nextEpoch, addNat]
        omega
      have add := getPreviousEpoch_add_one positive
      have addNat' := congrArg UInt64.toNat add
      rw [Base.Uint64.toNat_add_of_lt prevBound, nextEpoch, addNat] at addNat'
      simp only [getCurrentEpoch_toNat, getPreviousEpoch_toNat, UInt64.toNat_one] at addNat' ⊢
      omega
    have nextNat : (getCurrentEpoch run.result).toNat = (getCurrentEpoch zs).toNat + 1 := by
      rw [nextEpoch, addNat]
    have apart : RingApart zs run.result (getCurrentEpoch zs) := by
      apply RingApart.of_window window.lookahead window.three
      · simp
      · rw [nextNat]
    have setSame : getAttestingSet run.result pq (getCurrentEpoch zs) =
        getAttestingSet zs pq (getCurrentEpoch zs) := kept.attesting pq _ apart
    have baseSame : attestingBase coreW orbW run.result (getPreviousEpoch run.result) =
        attestingBase coreW orbW zs (getCurrentEpoch zs) := by
      rw [prevEq]
      unfold attestingBase
      simp only [dite_eq_left pq]
      rw [setSame]
    have grownE : zs.validators.data.size ≤ run.epoched.validators.data.size := by
      have := kept.grows
      simpa only [AdvanceSlotRun.result] using this
    have supportZ : ∀ j, run.epoched.validators.data.size ≤ j →
        attestingBase coreW orbW zs (getCurrentEpoch zs) j = 0 := by
      intro j outside
      exact attestingBase_eq_zero_of_le wellFormed.inRange pq _
        (Nat.le_trans grownE outside) _ _
    have supportW : ∀ j, run.epoched.validators.data.size ≤ j →
        attestingBase coreW orbW run.result (getCurrentEpoch run.result) j = 0 := by
      intro j outside
      exact attestingBase_eq_zero_of_le wellFormedAfter.inRange pq _
        (by simpa only [AdvanceSlotRun.result] using outside) _ _
    have rotZ := processEpoch_flagSum_ge altair epochOk sizedC
      (attestingBase coreW orbW zs (getCurrentEpoch zs)) count
    have rotW := processEpoch_flagSum altair epochOk
      (attestingBase coreW orbW run.result (getCurrentEpoch run.result)) count supportW
    rw [cachedFlags.2] at rotZ
    refine ⟨previousAttestingPotential coreW orbW count zs, ?_, Nat.le_refl _, ?_⟩
    · simp only [attestingPotential, previousAttestingPotential, altair, ↓reduceDIte]
      rw [baseSame]
      change _ ≤ (_ + flagSumOf _ count
        (run.epoched.currentEpochParticipation altair)) + _
      rw [rotW.2]
      omega
    · intro sameEpoch
      exfalso
      have zero : run.next.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
        simpa only [UInt64.toNat_mod, UInt64.toNat_zero] using congrArg UInt64.toNat last
      have dvd : preset.SLOTS_PER_EPOCH.toNat ∣ zs.slot.toNat + 1 := by
        rw [← run.next_toNat]
        exact Nat.dvd_of_mod_eq_zero zero
      have step := sameEpoch
      simp only [epochAt, getCurrentEpoch_toNat, AdvanceSlotRun.result, run.next_toNat,
        Nat.succ_div, dvd, ↓reduceIte] at step
      omega
  · -- Inside an epoch the flags and the attesting sets stay.
    have sameEpoch : getCurrentEpoch run.result = getCurrentEpoch zs := by
      have step := nextSlot_epoch_of_inside (preset := preset) run.next_toNat inside
      apply UInt64.toNat_inj.mp
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact step
    have setsSame : SetsKept zs run.result := (kept.sameEpoch sameEpoch).1
    have baseSame : ∀ epoch, attestingBase coreW orbW run.result epoch =
        attestingBase coreW orbW zs epoch := fun epoch =>
      (attestingBase_congr setsSame coreW orbW epoch).symm
    have prevFlags : run.result.previousEpochParticipation altair =
        zs.previousEpochParticipation altair := by
      change run.epoched.previousEpochParticipation altair = _
      rw [same, cachedEq]
    have currFlags : run.result.currentEpochParticipation altair =
        zs.currentEpochParticipation altair := by
      change run.epoched.currentEpochParticipation altair = _
      rw [same, cachedEq]
    have prevSame : getPreviousEpoch run.result = getPreviousEpoch zs := by
      unfold getPreviousEpoch
      rw [sameEpoch]
    refine ⟨0, ?_, Nat.zero_le _, fun _ => rfl⟩
    simp only [attestingPotential, altair, ↓reduceDIte, baseSame, Nat.add_zero]
    change _ ≤ flagSumOf _ _ (run.result.previousEpochParticipation altair) +
      flagSumOf _ _ (run.result.currentEpochParticipation altair)
    rw [prevSame, sameEpoch, prevFlags, currFlags]

end EthLib.Consensus

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

open BlockLedger

end EthLib.Consensus

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

open BlockLedger

/-- **From PQ, an attestation's rises over positions `S`, times 448, are paid by its flags.**

Only the members of the target epoch's attesting set are weighed. -/
theorem attestation_rises_le_flags_attesting {f : Fork} (pq : .pq ≤ f)
    {checks : SignatureChecks} {s t : BeaconState preset f} {att : Attestation preset f}
    {parent : Slot} (ok : processAttestation config checks s parent att = .ok t)
    (S : Finset Nat) (fits : ∀ i ∈ S, i < 2 ^ 64) (base : Epoch → Nat → Nat) {count : Nat}
    (big : 2 ^ 64 ≤ count) (reads : BlockCredits.ReadsMembers s pq base) :
    (∑ i ∈ S, (actualBalanceAt ⟨f, t⟩ i - actualBalanceAt ⟨f, s⟩ i)) * 448 +
        BlockCredits.recentFlagSumEpoch s (Nat.le_trans (by decide) pq) base count ≤
      BlockCredits.recentFlagSumEpoch t (Nat.le_trans (by decide) pq) base count := by
  obtain ⟨proposer, credit, -, ledger, flags⟩ := BlockCredits.attestation_credit_members pq ok
  have paid := flags base big reads
  have denominator : (WEIGHT_DENOMINATOR.toNat - PROPOSER_WEIGHT.toNat) *
      WEIGHT_DENOMINATOR.toNat / PROPOSER_WEIGHT.toNat = 448 := by decide
  rw [denominator] at paid
  have each : ∀ i ∈ S, actualBalanceAt ⟨f, t⟩ i - actualBalanceAt ⟨f, s⟩ i ≤
      if i = proposer.toNat then credit else 0 := by
    intro i member
    have same : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (fits i member)
    have up : actualBalanceAt ⟨f, t⟩ i ≤ actualBalanceAt ⟨f, s⟩ i +
        if UInt64.ofNat i = proposer then credit else 0 := by
      have raw := ledger.up (UInt64.ofNat i)
      simp only [Pi.zero_apply, Nat.add_zero, same] at raw
      exact raw
    by_cases here : i = proposer.toNat
    · have back : UInt64.ofNat i = proposer := by
        rw [here]
        exact UInt64.ofNat_toNat
      simp only [back, ↓reduceIte] at up
      split <;> omega
    · have other : UInt64.ofNat i ≠ proposer := fun eq => here (eq ▸ same.symm)
      simp only [other, ↓reduceIte, Nat.add_zero] at up
      split <;> omega
  have total : ∑ i ∈ S, (actualBalanceAt ⟨f, t⟩ i - actualBalanceAt ⟨f, s⟩ i) ≤ credit :=
    (Finset.sum_le_sum each).trans (by
      rw [Finset.sum_ite_eq']
      split <;> omega)
  calc (∑ i ∈ S, (actualBalanceAt ⟨f, t⟩ i - actualBalanceAt ⟨f, s⟩ i)) * 448 +
        BlockCredits.recentFlagSumEpoch s (Nat.le_trans (by decide) pq) base count
      ≤ credit * 448 + BlockCredits.recentFlagSumEpoch s (Nat.le_trans (by decide) pq) base count :=
        Nat.add_le_add_right (Nat.mul_le_mul_right 448 total) _
    _ ≤ BlockCredits.recentFlagSumEpoch t (Nat.le_trans (by decide) pq) base count := paid

/-- Two states with the same validators, slot and attesting sets keep attesting reads. -/
theorem readsAttesting_of_same {f : Fork} (pq : .pq ≤ f) {s t : BeaconState preset f}
    (validators : t.validators = s.validators) (slot : t.slot = s.slot) (sets : SetsKept s t)
    {coreW orbW : Nat} (held : BlockCredits.ReadsAttesting s pq
      (attestingBase coreW orbW s)) :
    BlockCredits.ReadsAttesting t pq (attestingBase coreW orbW t) := by
  have inRange : AttestingSetsInRange t := by
    apply AttestingSetsInRange.of_kept sets _ held.1
    rw [validators]
  refine ⟨inRange, ?_⟩
  intro index total reward target set recent read listed totalOk rewardOk
  have current : getCurrentEpoch t = getCurrentEpoch s := by
    simp only [getCurrentEpoch, slot]
  have previous : getPreviousEpoch t = getPreviousEpoch s := by
    simp only [getPreviousEpoch, current]
  rw [previous, current] at recent
  have readS : getAttestingSet s pq target = .ok set := by
    rw [← sets.getAttestingSet_eq pq]
    exact read
  have insideS : index.toNat < s.validators.data.size := held.1 pq target set readS index listed
  have totalS : ∃ config : Config, getBaseRewardTotal config s = .ok total := by
    obtain ⟨config, ok⟩ := totalOk
    refine ⟨config, ?_⟩
    rw [← ok]
    unfold getBaseRewardTotal getTotalActiveStake getTotalBalance getCurrentEpoch
    simp only [pq, ↓reduceIte]
    rw [validators, slot]
  have base' : getBaseReward t total index = getBaseReward s total index := by
    unfold getBaseReward getValidator
    rw [validators]
  rw [BlockCredits.attesterRewardAt_congr sets base'] at rewardOk
  have baseEq : attestingBase coreW orbW t target index.toNat =
      attestingBase coreW orbW s target index.toNat := by
    unfold attestingBase
    simp only [dite_eq_left pq]
    rw [sets.getAttestingSet_eq pq]
  rw [baseEq]
  exact held.2 index total reward target set recent readS listed totalS rewardOk

open DirectSafety in
/-- **From PQ, a block's attestation events credit `S` at most the flag growth over 448.**

Only the members of the target epoch's attesting set are weighed. -/
theorem attestations_rises_le_flags_attesting {f : Fork} (pq : .pq ≤ f) {checks : SignatureChecks}
    (parent : Slot)
    (limits : Attestation preset f → BeaconState preset f → Except TransitionError (Nat × Nat))
    (S : Finset Nat) (fits : ∀ i ∈ S, i < 2 ^ 64) {T U orbitCap : Nat} {count : Nat}
    (big : 2 ^ 64 ≤ count) :
    ∀ (atts : List (Attestation preset f)) {pre post : BalanceReplay preset f},
      atts.foldlM (fun pre att => recordBalance .rewards (limits att)
        (processAttestation config checks · parent att) pre) pre = .ok post →
      BlockCredits.ReadsAttesting pre.1 pq (attestingBase (capRewardAt preset T)
        (max U 1 * balanceRewardAt preset T orbitCap) pre.1) →
      ∃ added, post.2 = pre.2 ++ added ∧
        (added.map fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum * 448 +
            BlockCredits.recentFlagSumEpoch pre.1 (Nat.le_trans (by decide) pq)
              (attestingBase (capRewardAt preset T)
                (max U 1 * balanceRewardAt preset T orbitCap) pre.1) count ≤
          BlockCredits.recentFlagSumEpoch post.1 (Nat.le_trans (by decide) pq)
              (attestingBase (capRewardAt preset T)
                (max U 1 * balanceRewardAt preset T orbitCap) post.1) count ∧
        post.1.validators = pre.1.validators ∧ post.1.slot = pre.1.slot ∧ SetsKept pre.1 post.1
  | [], pre, post, ok, _ => by
    cases ok
    exact ⟨[], by simp, by simp, rfl, rfl, SetsKept.refl _⟩
  | att :: rest, pre, post, ok, reads => by
    simp only [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, tail⟩ := ok
    simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at first
    obtain ⟨⟨credit, debit⟩, -, after, computed, rfl⟩ := first
    have validators := (processAttestation_registry computed).1
    have slot := (frame_processAttestation computed).slot
    have sets := setsKept_processAttestation computed
    have step := attestation_rises_le_flags_attesting pq computed S fits _ big reads.2
    obtain ⟨added, split, flags, validators', slot', sets'⟩ :=
      attestations_rises_le_flags_attesting pq parent limits S fits big rest tail
        (readsAttesting_of_same pq validators slot sets reads)
    refine ⟨⟨.rewards, ⟨f, pre.1⟩, ⟨f, after⟩, credit, debit⟩ :: added, ?_, ?_,
      validators'.trans validators, slot'.trans slot, sets.trans sets'⟩
    · rw [split]
      simp
    · have head : (∑ i ∈ S, StakeFall.creditAt i
          (⟨.rewards, ⟨f, pre.1⟩, ⟨f, after⟩, credit, debit⟩ : BalanceEvent preset)) =
          ∑ i ∈ S, (actualBalanceAt ⟨f, after⟩ i - actualBalanceAt ⟨f, pre.1⟩ i) := rfl
      simp only [List.map_cons, List.sum_cons]
      rw [head, Nat.add_mul]
      have baseSame : attestingBase (capRewardAt preset T)
          (max U 1 * balanceRewardAt preset T orbitCap) after =
          attestingBase (capRewardAt preset T)
            (max U 1 * balanceRewardAt preset T orbitCap) pre.1 := by
        funext epoch j
        exact congrFun (attestingBase_congr sets (capRewardAt preset T)
          (max U 1 * balanceRewardAt preset T orbitCap) epoch).symm j
      rw [baseSame] at flags
      generalize ∑ i ∈ S, (actualBalanceAt ⟨f, after⟩ i - actualBalanceAt ⟨f, pre.1⟩ i) = A
        at step ⊢
      generalize (added.map fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum = B at flags ⊢
      generalize BlockCredits.recentFlagSumEpoch pre.1 (Nat.le_trans (by decide) pq)
        (attestingBase (capRewardAt preset T)
          (max U 1 * balanceRewardAt preset T orbitCap) pre.1) count = R0 at step ⊢
      generalize BlockCredits.recentFlagSumEpoch after (Nat.le_trans (by decide) pq)
        (attestingBase (capRewardAt preset T)
          (max U 1 * balanceRewardAt preset T orbitCap) pre.1) count = R1 at step flags
      generalize BlockCredits.recentFlagSumEpoch post.1 (Nat.le_trans (by decide) pq)
        (attestingBase (capRewardAt preset T)
          (max U 1 * balanceRewardAt preset T orbitCap) post.1) count = R2 at flags ⊢
      calc A * 448 + B * 448 + R0 = B * 448 + (A * 448 + R0) := by ring
        _ ≤ B * 448 + R1 := Nat.add_le_add_left step _
        _ ≤ R2 := flags

end EthLib.Consensus

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

open BlockLedger

/-- One flag list grows under a step that keeps each flag. -/
theorem flagSumOf_mono_of_matches {fork : Fork} {s t : BeaconState preset fork}
    (grow : BlockCredits.FlagKeeps s t) (sized : ParticipationMatches s)
    (altair : .altair ≤ fork) (current : Bool) (base : Nat → Nat) (count : Nat) :
    flagSumOf base count (recentParticipation s altair current) ≤
      flagSumOf base count (recentParticipation t altair current) := by
  unfold flagSumOf
  obtain ⟨prevSize, curSize⟩ := sized altair
  refine List.sum_le_sum fun i _ => ?_
  rw [BlockCredits.flagTerm, BlockCredits.flagTerm]
  by_cases inside : i < s.validators.data.size
  · exact BlockCredits.flagValue_mono _ fun flag => by
      simpa [recentParticipation] using grow.2 altair current i flag inside
  · cases current with
    | false =>
      have none : (s.previousEpochParticipation altair).data[i]? = none :=
        Array.getElem?_eq_none (by omega)
      simp [recentParticipation, none, flagValue_zero_flags]
    | true =>
      have none : (s.currentEpochParticipation altair).data[i]? = none :=
        Array.getElem?_eq_none (by omega)
      simp [recentParticipation, none, flagValue_zero_flags]

/-- Both recent flag lists grow under a step that keeps each flag and the epoch. -/
theorem recentFlagSumEpoch_mono_of_matches {fork : Fork} {s t : BeaconState preset fork}
    (grow : BlockCredits.FlagKeeps s t) (sized : ParticipationMatches s)
    (altair : .altair ≤ fork) (base : Epoch → Nat → Nat) (count : Nat)
    (same : getCurrentEpoch t = getCurrentEpoch s) :
    BlockCredits.recentFlagSumEpoch s altair base count ≤
      BlockCredits.recentFlagSumEpoch t altair base count := by
  have previous : getPreviousEpoch t = getPreviousEpoch s := by
    simp only [getPreviousEpoch, same]
  unfold BlockCredits.recentFlagSumEpoch
  rw [← previous, ← same]
  exact Nat.add_le_add
    (flagSumOf_mono_of_matches grow sized altair false _ count)
    (flagSumOf_mono_of_matches grow sized altair true _ count)

/-- A steady step that keeps the attesting sets keeps their attesting reads. -/
theorem steady_readsAttestingState {fork : Fork} {s t : BeaconState preset fork}
    (kept : BlockCredits.Steady s t) (sets : SetsKept s t) {pq : .pq ≤ fork} {coreW orbW : Nat}
    (held : BlockCredits.ReadsAttesting s pq (attestingBase coreW orbW s)) :
    BlockCredits.ReadsAttesting t pq (attestingBase coreW orbW t) := by
  have h := kept.readsAttesting sets held
  have eq : attestingBase coreW orbW s = attestingBase coreW orbW t := by
    funext epoch
    exact attestingBase_congr sets coreW orbW epoch
  rwa [eq] at h

/-- The steps before a block's operations keep attesting reads and flags. -/
theorem operationsInput_kept_attesting {fork : Fork} {engine : ExecutionEngine preset fork}
    {s input : BeaconState preset fork} {block : BeaconBlock preset fork}
    (started : OperationsInput config checks engine s block input)
    {coreW orbW : Nat} {pq : .pq ≤ fork}
    (reads : BlockCredits.ReadsAttesting s pq (attestingBase coreW orbW s)) :
    BlockCredits.ReadsAttesting input pq (attestingBase coreW orbW input) ∧
      BlockCredits.FlagKeeps s input := by
  have steady := BlockCredits.steady_operationsInput started
  have sets := setsKept_operationsInput started
  exact ⟨steady_readsAttestingState steady sets reads,
    BlockCredits.FlagKeeps.of_flags (frame_operationsInput started).toFrame.registryGrows
      (flags_operationsInput started)⟩

open DirectSafety in
/-- **From PQ, a block's reward events credit `S` at most the growth of the flags over 448.**

Only the members of the target epoch's attesting set are weighed. -/
theorem block_rewards_le_flags_attesting {f : Fork} (pq : .pq ≤ f) {checks : SignatureChecks}
    (gloas : .glamsterdam ≤ f) (engine : ExecutionEngine preset f) {s : BeaconState preset f}
    (block : BeaconBlock preset f) {post : BalanceReplay preset f}
    (ok : gloasBlockBalanceReplay (config := config) (checks := checks) gloas engine s block =
      .ok post)
    (S : Finset Nat) (fits : ∀ i ∈ S, i < 2 ^ 64) {T U orbitCap : Nat} {count : Nat}
    (big : 2 ^ 64 ≤ count)
    (reads : BlockCredits.ReadsAttesting s pq
      (attestingBase (capRewardAt preset T) (max U 1 * balanceRewardAt preset T orbitCap) s))
    (sized : ParticipationMatches s) :
    ((post.2.filter fun e => decide (e.source = .rewards)).map
        fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum * 448 +
        BlockCredits.recentFlagSumEpoch s (Nat.le_trans (by decide) pq)
          (attestingBase (capRewardAt preset T)
            (max U 1 * balanceRewardAt preset T orbitCap) s) count ≤
      BlockCredits.recentFlagSumEpoch post.1 (Nat.le_trans (by decide) pq)
        (attestingBase (capRewardAt preset T)
          (max U 1 * balanceRewardAt preset T orbitCap) post.1) count := by
  have altair : .altair ≤ f := Nat.le_trans (by decide) pq
  have bellatrix : .bellatrix ≤ f := Nat.le_trans (by decide) gloas
  simp only [gloasBlockBalanceReplay, bind_ok_iff] at ok
  obtain ⟨paid, paidOk, headed, headedOk, executed, executedOk, randao, randaoOk, voted,
    votedOk, proposed, proposedOk, attested, attestedOk, rewarded, rewardedOk, rest⟩ := ok
  have notEarly : ¬ f < .pq := Nat.not_lt_of_le pq
  simp only [notEarly, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at rest
  subst rest
  have parent := parentBalanceReplay_parent paidOk
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at headedOk randaoOk
  obtain ⟨headedState, headerOk, rfl⟩ := headedOk
  obtain ⟨randaoState, revealOk, rfl⟩ := randaoOk
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at executedOk
  obtain ⟨⟨wCredit, wDebit⟩, -, executedState, executionOk, rfl⟩ := executedOk
  have notHeze : ¬ f < .hegota := Nat.not_lt_of_le (Nat.le_trans (by decide) pq)
  simp only [notHeze, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at votedOk
  subst votedOk
  have started : OperationsInput config checks engine s block randaoState :=
    ⟨paid.1, headedState, executedState, randaoState,
      by simp only [gloas, ↓reduceDIte]; exact parent, headerOk,
      by simp only [bellatrix, ↓reduceDIte]; exact executionOk, revealOk,
      by simp only [notHeze, ↓reduceDIte, pure, Except.pure]⟩
  obtain ⟨readsV, flagsV⟩ := operationsInput_kept_attesting started reads
  let KF := fun a b : BeaconState preset f => BlockCredits.Kept a b ∧ BlockCredits.FlagKeeps a b
  have keptProposed := recordFold_rel .slashings _ _ KF
    (fun a => ⟨BlockCredits.Kept.refl a, BlockCredits.FlagKeeps.refl a⟩)
    (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
    (fun _ _ _ computed => ⟨BlockCredits.kept_processProposerSlashing computed, by
      obtain ⟨_, _, _, _, _, credited⟩ := BlockCredits.credited_processProposerSlashing computed
      exact credited.grow⟩) _ proposedOk
  have keptAttested := recordFold_rel .slashings _ _ KF
    (fun a => ⟨BlockCredits.Kept.refl a, BlockCredits.FlagKeeps.refl a⟩)
    (fun one two => ⟨one.1.trans two.1, one.2.trans two.2⟩)
    (fun _ _ _ computed => ⟨BlockCredits.kept_processAttesterSlashing computed, by
      obtain ⟨_, _, _, _, _, credited⟩ := BlockCredits.credited_processAttesterSlashing computed
      exact credited.grow⟩) _ attestedOk
  obtain ⟨⟨keptP, flagsP⟩, addedP, splitP, sourcesP⟩ := keptProposed
  obtain ⟨⟨keptA, flagsA⟩, addedA, splitA, sourcesA⟩ := keptAttested
  have readsA := Kept.readsAttesting' keptA pq (Kept.readsAttesting' keptP pq readsV)
  obtain ⟨addedR, splitR, paidFlags, -, -, -⟩ :=
    attestations_rises_le_flags_attesting pq _ _ S fits big _ rewardedOk readsA
  have sameEpoch : getCurrentEpoch attested.1 = getCurrentEpoch s :=
    keptA.steady.epoch.trans (keptP.steady.epoch.trans
      (BlockCredits.steady_operationsInput started).epoch)
  have setsSA : SetsKept s attested.1 :=
    (setsKept_operationsInput started).trans (keptP.sets.trans keptA.sets)
  have baseEq : attestingBase (capRewardAt preset T)
      (max U 1 * balanceRewardAt preset T orbitCap) s =
      attestingBase (capRewardAt preset T)
        (max U 1 * balanceRewardAt preset T orbitCap) attested.1 := by
    funext epoch
    exact attestingBase_congr setsSA _ _ epoch
  have grow0 := recentFlagSumEpoch_mono_of_matches ((flagsV.trans flagsP).trans flagsA) sized
    altair (attestingBase (capRewardAt preset T)
      (max U 1 * balanceRewardAt preset T orbitCap) s) count sameEpoch
  have grow : BlockCredits.recentFlagSumEpoch s (Nat.le_trans (by decide) pq)
      (attestingBase (capRewardAt preset T)
        (max U 1 * balanceRewardAt preset T orbitCap) s) count ≤
      BlockCredits.recentFlagSumEpoch attested.1 (Nat.le_trans (by decide) pq)
        (attestingBase (capRewardAt preset T)
          (max U 1 * balanceRewardAt preset T orbitCap) attested.1) count := by
    rw [← baseEq]
    exact grow0
  have quiet : ∀ e ∈ attested.2, e.source ≠ .rewards := by
    intro e member
    rw [splitA, splitP] at member
    simp only [List.mem_append] at member
    rcases member with ((parentEv | withdrawal) | slashing) | slashing
    · rcases parentBalanceReplay_sources paidOk e parentEv with none | excess
      · cases none
      · rw [excess]; decide
    · simp only [List.mem_singleton] at withdrawal
      subst withdrawal
      simp
    · rw [sourcesP e slashing]; decide
    · rw [sourcesA e slashing]; decide
  have none : attested.2.filter (fun e => decide (e.source = .rewards)) = [] :=
    List.filter_eq_nil_iff.mpr fun e member => by simpa using quiet e member
  rw [splitR, List.filter_append, none, List.nil_append]
  have sub := sum_filter_le addedR (fun e => decide (e.source = .rewards))
    (fun e => ∑ i ∈ S, StakeFall.creditAt i e)
  generalize ((addedR.filter fun e => decide (e.source = .rewards)).map
    fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum = A at sub paidFlags
  generalize (addedR.map fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum = B at sub paidFlags
  generalize BlockCredits.recentFlagSumEpoch s (Nat.le_trans (by decide) pq)
    (attestingBase (capRewardAt preset T)
      (max U 1 * balanceRewardAt preset T orbitCap) s) count = R0 at grow paidFlags
  generalize BlockCredits.recentFlagSumEpoch attested.1 (Nat.le_trans (by decide) pq)
    (attestingBase (capRewardAt preset T)
      (max U 1 * balanceRewardAt preset T orbitCap) attested.1) count = R1 at grow paidFlags
  generalize BlockCredits.recentFlagSumEpoch rewarded.1 (Nat.le_trans (by decide) pq)
    (attestingBase (capRewardAt preset T)
      (max U 1 * balanceRewardAt preset T orbitCap) rewarded.1) count = R2 at paidFlags ⊢
  calc A * 448 + R0 ≤ B * 448 + R1 := Nat.add_le_add (Nat.mul_le_mul_right _ sub) grow
    _ ≤ R2 := paidFlags

end EthLib.Consensus

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

open BlockLedger

/-- **From PQ, a step quantity paid by a block's flags is priced per epoch and per attesting set.**

Each list weighs at most `CORE_SIZE` core weights and `ORBIT_SIZE` orbit weights.

The orbit weight is `max U 1` times the base reward of `orbitCap`.

`R = ORBIT_SIZE` is discharged by `AttestingSetsSized`, so no orbit-cardinality premise remains. -/
theorem Run.stepSum_le_attesting {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (q : (z y : ForkedBeaconState preset) → Step config checks z y → Nat)
    (slotZero : ∀ {z w : ForkedBeaconState preset} (ok : advanceSlotAcross config checks z = .ok w),
      q z w (Step.slot ok) = 0)
    {T U orbitCap count : Nat}
    (paid : ∀ {f : Fork} {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
      {signed : SignedBeaconBlock preset f} {due : upgradeDue config ⟨f, s⟩ = false}
      {ok : applySignedBlock config checks engine s signed true = .ok t}
      (pqF : .pq ≤ f)
      (_reads : ∀ pq : .pq ≤ f, BlockCredits.ReadsAttesting s pq
        (attestingBase (capRewardAt preset T)
          (max U 1 * balanceRewardAt preset T orbitCap) s))
      (_sized : ParticipationMatches s),
      q ⟨f, s⟩ ⟨f, t⟩ (Step.block engine signed due ok) * 448 +
          BlockCredits.recentFlagSumEpoch s (Nat.le_trans (by decide) pqF)
            (attestingBase (capRewardAt preset T)
              (max U 1 * balanceRewardAt preset T orbitCap) s) count ≤
        BlockCredits.recentFlagSumEpoch t (Nat.le_trans (by decide) pqF)
          (attestingBase (capRewardAt preset T)
            (max U 1 * balanceRewardAt preset T orbitCap) t) count)
    (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (pqM : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state pqM epoch = .ok set →
        0 < set.orbit.data.size →
          set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (orbitBounded : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (pqM : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state pqM epoch = .ok set →
        ∀ index ∈ set.orbit.data.toList, ∀ v, m.state.validators.data[index.toNat]? = some v →
          v.effectiveBalance.toNat ≤ orbitCap) :
    Run.stepSum q tail * 448 ≤
      (2 + (epochAt y - epochAt x)) *
        ((config.CORE_SIZE.toNat * capRewardAt preset T +
          config.ORBIT_SIZE.toNat * (max U 1 * balanceRewardAt preset T orbitCap)) *
          flagWeightTotal Fork.pq) := by
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  set L := (config.CORE_SIZE.toNat * capRewardAt preset T +
    config.ORBIT_SIZE.toNat * (max U 1 * balanceRewardAt preset T orbitCap)) *
    flagWeightTotal Fork.pq with hL
  have main := Run.stepSum_le_flags_of tail pq q
    (fun m e j => attestingBase (capRewardAt preset T)
      (max U 1 * balanceRewardAt preset T orbitCap) m.state e j) count slotZero
    (fun m => (∀ pq : .pq ≤ m.fork, BlockCredits.ReadsAttesting m.state pq
        (attestingBase (capRewardAt preset T)
          (max U 1 * balanceRewardAt preset T orbitCap) m.state)) ∧
      AttestingSetsWellFormed m.state ∧ ParticipationMatches m.state)
    (fun {f s t engine signed due ok} pqF reads => by
      have altairF : Fork.altair ≤ f := Nat.le_trans (by decide) pqF
      have h := @paid f s t engine signed due ok pqF reads.1 reads.2.2
      simpa only [flagPotential, BlockCredits.recentFlagSumEpoch,
        dite_eq_left altairF] using h)
    (fun {z w} ok pqZ reads sized =>
      slot_flagSum_attesting ok pqZ window twoSlots _ _ _ reads.2.1 sized)
    (fun {m} pre rest split => by
      have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
      have reach := history.append pre
      have wellFormed : AttestingSetsWellFormed m.state :=
        reach.attestingSetsWellFormed window.seedRoom (.of_lt early _)
      have sizedM : AttestingSetsSized config m.state :=
        reach.attestingSetsSized_of_lt (by rw [genesis.phase0]; decide)
      have capped : ∀ v ∈ m.state.validators.data,
          v.effectiveBalance.toNat ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        intro v member
        have le := reach.effectiveBalance_capped genesis caps
          (fun _ => raised (Nat.le_trans (by decide) pq)) v member
        rw [capMaxAt_of_pq pqM] at le
        exact UInt64.le_iff_toNat_le.mp le
      have readsM : ∀ pq' : .pq ≤ m.fork, BlockCredits.ReadsAttesting m.state pq'
          (attestingBase (capRewardAt preset T)
            (max U 1 * balanceRewardAt preset T orbitCap) m.state) := by
        intro pq'
        refine ⟨wellFormed.inRange, ?_⟩
        exact reads_attesting pq' positive capped (floor pre rest split)
          (uplift pre rest split pq') orbitCap (orbitBounded pre rest split pq')
      have bound := flagSumOf_attestingBase_le (config := config)
        (capRewardAt preset T) (max U 1 * balanceRewardAt preset T orbitCap) count m.state
        pqM (getPreviousEpoch m.state) sizedM
        (m.state.previousEpochParticipation (Nat.le_trans (by decide) pqM))
      simp only [fork_eq_pq_of_le pqM] at bound
      have altairM : Fork.altair ≤ m.fork := Nat.le_trans (by decide) pqM
      refine ⟨⟨readsM, wellFormed, (reach.shaped genesis caps
          (fun _ => raised (Nat.le_trans (by decide) pq))).participationMatches⟩,
        (reach.shaped genesis caps
          (fun _ => raised (Nat.le_trans (by decide) pq))).participationMatches, ?_⟩
      simpa only [previousFlagPotential, dite_eq_left altairM] using bound)
  have pqY : .pq ≤ y.fork := Nat.le_trans pq (fork_le_of_chainSteps tail.chainSteps)
  have sizedY : AttestingSetsSized config y.state :=
    (history.append tail).attestingSetsSized_of_lt (by rw [genesis.phase0]; decide)
  have endLe : flagPotential (fun m e j => attestingBase (capRewardAt preset T)
      (max U 1 * balanceRewardAt preset T orbitCap) m.state e j) y count ≤ 2 * L := by
    have prev := flagSumOf_attestingBase_le (config := config)
      (capRewardAt preset T) (max U 1 * balanceRewardAt preset T orbitCap) count y.state
      pqY (getPreviousEpoch y.state) sizedY
      (y.state.previousEpochParticipation (Nat.le_trans (by decide) pqY))
    have curr := flagSumOf_attestingBase_le (config := config)
      (capRewardAt preset T) (max U 1 * balanceRewardAt preset T orbitCap) count y.state
      pqY (getCurrentEpoch y.state) sizedY
      (y.state.currentEpochParticipation (Nat.le_trans (by decide) pqY))
    simp only [fork_eq_pq_of_le pqY] at prev curr
    have altairY : Fork.altair ≤ y.fork := Nat.le_trans (by decide) pqY
    simp only [flagPotential, dite_eq_left altairY]
    change flagSumOf (attestingBase (capRewardAt preset T)
        (max U 1 * balanceRewardAt preset T orbitCap) y.state (getPreviousEpoch y.state)) count
        (y.state.previousEpochParticipation (Nat.le_trans (by decide) pqY)) +
      flagSumOf (attestingBase (capRewardAt preset T)
        (max U 1 * balanceRewardAt preset T orbitCap) y.state (getCurrentEpoch y.state)) count
        (y.state.currentEpochParticipation (Nat.le_trans (by decide) pqY)) ≤ 2 * L
    omega
  generalize flagPotential (fun m e j => attestingBase (capRewardAt preset T)
    (max U 1 * balanceRewardAt preset T orbitCap) m.state e j) x count = F at main
  generalize flagPotential (fun m e j => attestingBase (capRewardAt preset T)
    (max U 1 * balanceRewardAt preset T orbitCap) m.state e j) y count = F' at main endLe
  generalize epochAt y - epochAt x = e at main ⊢
  generalize Run.stepSum q tail = C at main ⊢
  calc C * 448 ≤ C * 448 + F := Nat.le_add_right _ _
    _ ≤ F' + e * L := main
    _ ≤ 2 * L + e * L := Nat.add_le_add_right endLe _
    _ = (2 + e) * L := by ring

end EthLib.Consensus

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

open BlockLedger

/-- From PQ, a block's reward credits to `S` are paid by its flags at the attesting weight. -/
theorem Step.blockRewardCredits_paid_attesting {checks : SignatureChecks} (S : Finset Nat)
    (fits : ∀ i ∈ S, i < 2 ^ 64) {T U orbitCap : Nat} {count : Nat} (big : 2 ^ 64 ≤ count)
    {f : Fork} {s t : BeaconState preset f} {engine : ExecutionEngine preset f}
    {signed : SignedBeaconBlock preset f} {due : upgradeDue config ⟨f, s⟩ = false}
    {ok : applySignedBlock config checks engine s signed true = .ok t} (pqF : .pq ≤ f)
    (reads : ∀ pq : .pq ≤ f, BlockCredits.ReadsAttesting s pq
      (attestingBase (capRewardAt preset T)
        (max U 1 * balanceRewardAt preset T orbitCap) s))
    (sized : ParticipationMatches s) :
    Step.blockRewardCredits S (Step.block engine signed due ok) * 448 +
        BlockCredits.recentFlagSumEpoch s (Nat.le_trans (by decide) pqF)
          (attestingBase (capRewardAt preset T)
            (max U 1 * balanceRewardAt preset T orbitCap) s) count ≤
      BlockCredits.recentFlagSumEpoch t (Nat.le_trans (by decide) pqF)
        (attestingBase (capRewardAt preset T)
          (max U 1 * balanceRewardAt preset T orbitCap) t) count := by
  have gloas : .glamsterdam ≤ f := Nat.le_trans (by decide) pqF
  obtain ⟨events, replayed⟩ := (Step.block engine signed due ok).balanceEvents_ok_any_fork
  have replay := Step.balanceEvents_block_gloas gloas replayed
  have credit : Step.blockRewardCredits S (Step.block engine signed due ok) =
      (((events.filter fun e => decide (e.source = .rewards)).map
        fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum) := by
    simp only [Step.blockRewardCredits, replayed, Except.toOption, Option.getD_some]
  rw [credit]
  exact block_rewards_le_flags_attesting pqF gloas engine signed.message replay S fits big
    (reads pqF) sized

/-- **From PQ, the proposer credits of a run's blocks, priced per epoch and attesting set.**

The orbit weight is `max U 1 · balanceRewardAt orbitCap`, with `orbitBounded` as a premise.

`Run.proposerCredits_le_attesting_cap` discharges it at `MAX_EFFECTIVE_BALANCE_IZAR`.

The per-list cardinality comes from reachable `AttestingSetsSized`.

It supersedes the segment estimate, not the old segment theorem's union-coverage premise. -/
theorem Run.proposerCredits_le_attesting {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (S : Finset Nat) (fits : ∀ i ∈ S, i < 2 ^ 64) {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (pqM : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state pqM epoch = .ok set →
        0 < set.orbit.data.size →
          set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (orbitCap : Nat)
    (orbitBounded : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (pqM : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state pqM epoch = .ok set →
        ∀ index ∈ set.orbit.data.toList, ∀ v, m.state.validators.data[index.toNat]? = some v →
          v.effectiveBalance.toNat ≤ orbitCap) :
    Run.blockRewardCredits S tail * 448 ≤
      (2 + (epochAt y - epochAt x)) *
        ((config.CORE_SIZE.toNat * capRewardAt preset T +
          config.ORBIT_SIZE.toNat * (max U 1 * balanceRewardAt preset T orbitCap)) *
          flagWeightTotal Fork.pq) := by
  have main := Run.stepSum_le_attesting (count := max (2 ^ 64) (2 ^ 64))
    (orbitCap := orbitCap) genesis history tail pq caps raised window twoSlots
    (fun _ _ step => Step.blockRewardCredits S step) (fun _ => rfl)
    (fun pqF reads sized =>
      Step.blockRewardCredits_paid_attesting S fits (Nat.le_max_left _ _) pqF reads sized)
    positive floor uplift orbitBounded
  exact main

end EthLib.Consensus

namespace EthLib.Consensus

open Base Cryptography.Bls Uint64

/-- One epoch's list at the per-epoch weight: every registry position, and two orbit uplifts. -/
def proposerEpochList (N U orbitBalance : Nat) : Nat :=
  (N * capRewardAt Preset.mainnet (34000000 * 10 ^ 9) +
    2 * Config.mainnet.ORBIT_SIZE.toNat *
      ((max U 1 - 1) * balanceRewardAt Preset.mainnet (34000000 * 10 ^ 9) orbitBalance)) *
    flagWeightTotal Fork.pq

/-- One epoch's list at attesting-set positions, with two orbit uplifts. -/
def proposerAttestingTwoList (coreBalance orbitBalance U : Nat) : Nat :=
  (Config.mainnet.CORE_SIZE.toNat *
      balanceRewardAt Preset.mainnet (34000000 * 10 ^ 9) coreBalance +
    Config.mainnet.ORBIT_SIZE.toNat *
      balanceRewardAt Preset.mainnet (34000000 * 10 ^ 9) orbitBalance +
    2 * Config.mainnet.ORBIT_SIZE.toNat *
      ((max U 1 - 1) * balanceRewardAt Preset.mainnet (34000000 * 10 ^ 9) orbitBalance)) *
    flagWeightTotal Fork.pq

/-- One epoch's list at attesting-set positions, with one orbit uplift. -/
def proposerAttestingList (coreBalance orbitBalance U : Nat) : Nat :=
  (Config.mainnet.CORE_SIZE.toNat * balanceRewardAt Preset.mainnet (34000000 * 10 ^ 9) coreBalance +
    Config.mainnet.ORBIT_SIZE.toNat *
      (max U 1 * balanceRewardAt Preset.mainnet (34000000 * 10 ^ 9) orbitBalance)) *
    flagWeightTotal Fork.pq

/-- **From PQ, the proposer credits of a run's blocks at `ORBIT_SIZE` caps.**

This is `Run.proposerCredits_le_attesting` with `orbitCap = MAX_EFFECTIVE_BALANCE_IZAR`.

The orbit-balance premise is discharged by the effective-balance cap, so none remains. -/
theorem Run.proposerCredits_le_attesting_cap {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (S : Finset Nat) (fits : ∀ i ∈ S, i < 2 ^ 64) {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (pqM : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state pqM epoch = .ok set →
        0 < set.orbit.data.size →
          set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    Run.blockRewardCredits S tail * 448 ≤
      (2 + (epochAt y - epochAt x)) *
        ((config.CORE_SIZE.toNat * capRewardAt preset T +
          config.ORBIT_SIZE.toNat * (max U 1 * capRewardAt preset T)) *
          flagWeightTotal Fork.pq) := by
  have main := Run.proposerCredits_le_attesting genesis history tail pq caps raised window twoSlots
    S fits
    positive floor uplift preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat (by
      intro m pre rest split pqM epoch set recent read index inOrbit v found
      have reach := history.append pre
      have pqM' : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
      have le := reach.effectiveBalance_capped genesis caps
        (fun _ => raised (Nat.le_trans (by decide) pq)) v (Array.mem_of_getElem? found)
      rw [capMaxAt_of_pq pqM'] at le
      exact UInt64.le_iff_toNat_le.mp le)
  simpa only [capRewardAt_eq] using main

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The tight proposer prices, in Gwei.**

The common reference pair gives 974,177.52 ETH at `W = 860`.

It gives 1,095,102.11 ETH at `W = 967`.

The ring's own row uses `N = 16,600` and `U = 10`.

Every row takes `floor` (T = 34,000,000 ETH) and `uplift` (U) at each state that splits the tail.

Their values come from the row's reference registry, which does not bound later candidates.

So the rows are conditional on them.

Only the orbit-balance premise is removed by the `_cap` form.

At `U = 1,036`, the ring's cap row is 327,130.44 ETH, 9.71% of its room, so it still fits.

The row at `N = 1,060,864` and `U = 1,036` is 367,737.12 ETH with the orbit at the cap.

With a 32 ETH orbit it is a conditional sensitivity row. -/
theorem proposerTight_mainnet :
    (860 + 2) * proposerEpochList 1060864 1036 (8192 * 10 ^ 9) / 448 = 974177523728384 ∧
      (967 + 2) * proposerEpochList 1060864 1036 (8192 * 10 ^ 9) / 448 = 1095102111940608 ∧
      4 * proposerEpochList 1060864 1036 (8192 * 10 ^ 9) / 448 = 4520545353728 ∧
      4 * proposerAttestingTwoList (8192 * 10 ^ 9) (8192 * 10 ^ 9) 1036 / 448 = 3024370008064 ∧
      4 * proposerAttestingList (8192 * 10 ^ 9) (8192 * 10 ^ 9) 1036 / 448 = 1518006697984 ∧
      (860 + 2) * proposerEpochList 16600 10 (8192 * 10 ^ 9) / 448 = 10730047127552 ∧
      (860 + 2) * proposerAttestingTwoList (8192 * 10 ^ 9) (8192 * 10 ^ 9) 10 / 448 =
        8154737803264 ∧
      (860 + 2) * proposerAttestingList (8192 * 10 ^ 9) (8192 * 10 ^ 9) 10 / 448 =
        5331943948288 ∧
      (967 + 2) * proposerAttestingTwoList (8192 * 10 ^ 9) (32 * 10 ^ 9) 1036 / 448 =
        5320321880064 ∧
      (967 + 2) * proposerAttestingList (8192 * 10 ^ 9) (32 * 10 ^ 9) 1036 / 448 =
        3894866755584 ∧
      (967 + 2) * proposerAttestingList (8192 * 10 ^ 9) (8192 * 10 ^ 9) 1036 / 448 =
        367737122586624 := by
  have root : Nat.sqrt (34000000 * 10 ^ 9) = 184390889 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have maxeb : Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat = 8192 * 10 ^ 9 := by decide
  have w0 : balanceRewardAt Preset.mainnet (34000000 * 10 ^ 9) (8192 * 10 ^ 9) = 2842624 := by
    rw [balanceRewardAt, root]
    decide
  have w32 : balanceRewardAt Preset.mainnet (34000000 * 10 ^ 9) (32 * 10 ^ 9) = 11104 := by
    rw [balanceRewardAt, root]
    decide
  simp only [proposerEpochList, proposerAttestingTwoList, proposerAttestingList,
    capRewardAt_eq, maxeb, w0, w32]
  decide

/-- **From PQ, the proposer credits of a run's blocks, with the orbit at the scenario's balance.**

`OrbitBalanceScenario` bounds every orbit member read along the tail by `b`.

This is `Run.proposerCredits_le_attesting` with `orbitCap = b`. -/
theorem Run.proposerCredits_le_attesting_scenario {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (S : Finset Nat) (fits : ∀ i ∈ S, i < 2 ^ 64) {T U b : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ (config : Config) total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (pqM : .pq ≤ m.fork) epoch set,
      (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
      getAttestingSet m.state pqM epoch = .ok set →
        0 < set.orbit.data.size →
          set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (scenario : OrbitBalanceScenario (config := config) tail b) :
    Run.blockRewardCredits S tail * 448 ≤
      (2 + (epochAt y - epochAt x)) *
        ((config.CORE_SIZE.toNat * capRewardAt preset T +
          config.ORBIT_SIZE.toNat * (max U 1 * balanceRewardAt preset T b)) *
          flagWeightTotal Fork.pq) := by
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  refine Run.proposerCredits_le_attesting genesis history tail pq caps raised window twoSlots S fits
    positive floor uplift b ?_
  intro m pre rest split pqM epoch set recent read index inOrbit v found
  have reach := history.append pre
  have wellFormed : AttestingSetsWellFormed m.state :=
    reach.attestingSetsWellFormed window.seedRoom (.of_lt early _)
  exact effectiveBalance_le_of_orbitBalanceScenario scenario split wellFormed read inOrbit found

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The proposer credits with a 32 ETH orbit, under the scenario.**

The row is 3,894.87 ETH against the 1,615,051 ETH room. -/
theorem proposerTightScenario_mainnet :
    (967 + 2) * proposerAttestingList (8192 * 10 ^ 9) (32 * 10 ^ 9) 1036 / 448 =
        3894866755584 ∧
      (967 + 2) * proposerAttestingList (8192 * 10 ^ 9) (32 * 10 ^ 9) 1036 / 448 ≤
        1615051 * 10 ^ 9 := by
  have root : Nat.sqrt (34000000 * 10 ^ 9) = 184390889 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have w0 : balanceRewardAt Preset.mainnet (34000000 * 10 ^ 9) (8192 * 10 ^ 9) = 2842624 := by
    rw [balanceRewardAt, root]
    decide
  have w32 : balanceRewardAt Preset.mainnet (34000000 * 10 ^ 9) (32 * 10 ^ 9) = 11104 := by
    rw [balanceRewardAt, root]
    decide
  simp only [proposerAttestingList, w0, w32]
  decide

end EthLib.Consensus
