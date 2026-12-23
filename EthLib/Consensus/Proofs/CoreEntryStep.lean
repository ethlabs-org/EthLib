module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.SharedNextCore
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import EthLib.Consensus.Proofs.Transition.ValidatorCaps

/-!
# Proofs: the core-entry step of a call's quorum, from PQ

The call's state already holds the next core, which a counting state of the next epoch sums.

So that total is at most the call's total, plus `coreJoining`, plus the rises of the core's members.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- From PQ, a state whose current set is the call's next set counts at most three terms.

They are the call's total, `coreJoining` and the rises of that set's core members. -/
theorem coreTotal_le_coreJoining_add_rises (pq : .pq ≤ fork)
    {pulled state : BeaconState preset fork} {set : AttestingSet preset}
    {next total pulledTotal : Gwei}
    -- The call's state holds the set of its next epoch, and the counting state reads it as current.
    (held : getAttestingSet pulled pq (getCurrentEpoch pulled + 1) = .ok set)
    (counted : getAttestingSet state pq (getCurrentEpoch state) = .ok set)
    (nextOk : getTotalBalance pulled set.core.data.toList = .ok next)
    (totalOk : getTotalCoreBalance state pq = .ok total)
    (pulledOk : getTotalCoreBalance pulled pq = .ok pulledTotal) :
    total.toNat ≤ pulledTotal.toNat + coreJoining pulled +
      ∑ v ∈ set.core.data.toList.toFinset,
        (balanceAt state v.toNat - balanceAt pulled v.toNat) := by
  -- The counting total sums the same core as the call's next total, which the call's state reads.
  --
  -- `coreJoining` is the positive net change of the two totals at the call's prices.
  --
  -- It is not the gross stake admitted: 64 ETH in place of 32 ETH adds 32 ETH, not 64 ETH.
  --
  -- The bound needs only that net change, so no bound on the entry budget of the core update.
  --
  -- The leak and the opening carry decide only which core the update stores, not this bound.
  have countedOk : getTotalBalance state set.core.data.toList = .ok total := by
    unfold getTotalCoreBalance at totalOk
    rw [counted] at totalOk
    exact totalOk
  -- `coreJoining` is the call's next total less its current total.
  have joining : coreJoining pulled = next.toNat - pulledTotal.toNat := by
    unfold coreJoining
    simp only [pq, ↓reduceDIte, held, nextOk, pulledOk, Except.toOption, Option.bind_some,
      Option.map_some, Option.getD_some]
  obtain ⟨-, -, totalEq⟩ := getTotalBalance_ok_iff_stake.mp countedOk
  obtain ⟨-, -, nextEq⟩ := getTotalBalance_ok_iff_stake.mp nextOk
  -- Each member weighs at most its weight at the call plus its rise.
  have members : stake (fun v => balanceAt state v.toNat) set.core.data.toList.toFinset ≤
      stake (fun v => balanceAt pulled v.toNat) set.core.data.toList.toFinset +
        ∑ v ∈ set.core.data.toList.toFinset,
          (balanceAt state v.toNat - balanceAt pulled v.toNat) := by
    unfold stake
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun v _ => by omega
  rw [joining]
  omega

/-- From PQ, the next core's members are active positions of the call's state in the next epoch.

So a sum over them is at most the same sum over those positions, the sum the reserve reads. -/
theorem sum_nextCore_le_upcoming (pq : .pq ≤ fork) {pulled : BeaconState preset fork}
    (sets : AttestingSetsWellFormed pulled) (f : ℕ → ℕ) :
    ∑ v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1), f v.toNat ≤
      ∑ i ∈ Finset.range pulled.validators.data.size with
        isActiveAt pulled (getCurrentEpoch pulled + 1) i = true, f i := by
  unfold coreSetAt
  split
  · rename_i set read
    rw [← Finset.sum_image (g := UInt64.toNat) fun a _ b _ same => UInt64.toNat_inj.mp same]
    refine Finset.sum_le_sum_of_subset fun i member => ?_
    obtain ⟨v, listed, rfl⟩ := Finset.mem_image.mp member
    -- A core member is a member of its set.
    have inSet : v ∈ set.members :=
      (Base.mergeSort_perm _ _).mem_iff.mpr (List.mem_append_left _ (List.mem_toFinset.mp listed))
    have inside := sets.inRange pq _ set read v inSet
    obtain ⟨validator, found⟩ : ∃ validator, pulled.validators.data[v.toNat]? = some validator :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    have active := sets.active pq _ set read v inSet validator found
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr inside, isActiveAt_eq_true_iff.mpr ⟨validator, found, active⟩⟩
  · simp

/-- **From PQ, the next epoch counts at most the call's total, its joining core and the rises.**

The call's state and a counting state of the next epoch follow one state of the call's epoch. -/
theorem Run.coreTotal_le_coreJoining_add_rises (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (caps : CapOrder preset) (pq : .pq ≤ fork)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- A full set at the PQ cap fits 64 bits, as on mainnet and minimal.
    (fits : preset.ATTESTING_SET_LIMIT.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 64)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {middle pulled state : BeaconState preset fork}
    (pre : Run config checks g ⟨fork, middle⟩)
    -- The call's state and the counting state both follow the middle state.
    (tailP : Run config checks ⟨fork, middle⟩ ⟨fork, pulled⟩)
    (tailS : Run config checks ⟨fork, middle⟩ ⟨fork, state⟩)
    (callEpoch : getCurrentEpoch pulled = getCurrentEpoch middle)
    (next : (getCurrentEpoch state).toNat = (getCurrentEpoch pulled).toNat + 1)
    {total pulledTotal : Gwei}
    (totalOk : getTotalCoreBalance state pq = .ok total)
    (pulledOk : getTotalCoreBalance pulled pq = .ok pulledTotal) :
    total.toNat ≤ pulledTotal.toNat + coreJoining pulled +
      ∑ v ∈ coreSetAt pulled pq (getCurrentEpoch pulled + 1),
        (balanceAt state v.toNat - balanceAt pulled v.toNat) := by
  -- The next epoch of the call fits 64 bits, since the counting state is in it.
  have nextNat : (getCurrentEpoch pulled + 1).toNat = (getCurrentEpoch pulled).toNat + 1 := by
    have := (getCurrentEpoch state).toNat_lt
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have stateEpoch : getCurrentEpoch state = getCurrentEpoch middle + 1 := by
    rw [← callEpoch]
    exact UInt64.toNat_inj.mp (next.trans nextNat.symm)
  -- The counting state reads the set of its current epoch.
  --
  -- Both states read the next core that the shared state holds.
  obtain ⟨set, counted, -⟩ := bind_ok_iff.mp totalOk
  have genesisBefore : g.fork < .pq := by
    rw [genesis.phase0]
    decide
  have toPulled := pre.append tailP
  -- The call's state holds its next epoch's set, which is the counting state's.
  have ring : RingHolds pulled (getCurrentEpoch pulled).toNat :=
    toPulled.ringHolds window.lookahead window.three (.of_lt genesisBefore _ _)
  obtain ⟨held, heldOk⟩ := (ring pq (getCurrentEpoch pulled + 1)).mpr ⟨by omega, by omega⟩
  have same : held = set := Run.sharedNextCore_eq window twoSlots pq genesis pre tailP tailS
    (by rw [← callEpoch]; exact heldOk) (by rw [← stateEpoch]; exact counted)
  subst same
  -- The call's state reads the next core's total: its members are positions within the PQ cap.
  have sets : AttestingSetsWellFormed pulled :=
    AttestingSetsWellFormed.of_run_of_lt window.seedRoom toPulled genesisBefore
  have inside : ∀ v ∈ held.core.data.toList, v.toNat < pulled.validators.data.size :=
    fun v listed => sets.inRange pq _ held heldOk v
      ((Base.mergeSort_perm _ _).mem_iff.mpr (List.mem_append_left _ listed))
  have capped : ∀ index, balanceAt pulled index ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
    intro index
    unfold balanceAt
    cases found : pulled.validators.data[index]? with
    | none => simp
    | some validator =>
      have bound := UInt64.le_iff_toNat_le.mp
        (toPulled.effectiveBalance_capped genesis caps izarCap validator
          (Array.mem_of_getElem? found))
      simpa [capMaxAt_of_pq pq] using bound
  have small :
      stake (fun v => balanceAt pulled v.toNat) held.core.data.toList.toFinset < 2 ^ 64 := by
    have count : held.core.data.toList.toFinset.card ≤ preset.ATTESTING_SET_LIMIT.toNat :=
      (List.toFinset_card_le _).trans (by simpa using held.core.bound)
    have sum : stake (fun v => balanceAt pulled v.toNat) held.core.data.toList.toFinset ≤
        held.core.data.toList.toFinset.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
      unfold stake
      exact (Finset.sum_le_sum fun v _ => capped v.toNat).trans_eq
        (Finset.sum_const_nat fun _ _ => rfl)
    have := Nat.mul_le_mul_right preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat count
    omega
  let value := max preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    (stake (fun v => balanceAt pulled v.toNat) held.core.data.toList.toFinset)
  have valueFits : value < 2 ^ 64 := max_lt preset.EFFECTIVE_BALANCE_INCREMENT.toNat_lt small
  have nextOk : getTotalBalance pulled held.core.data.toList = .ok value.toUInt64 :=
    getTotalBalance_ok_iff_stake.mpr ⟨inside, small, UInt64.toNat_ofNat_of_lt' valueFits⟩
  have core :
      coreSetAt pulled pq (getCurrentEpoch pulled + 1) = held.core.data.toList.toFinset := by
    unfold coreSetAt
    rw [heldOk]
  rw [core]
  exact Models.Network.coreTotal_le_coreJoining_add_rises pq heldOk counted nextOk totalOk pulledOk

end EthLib.Consensus.Models.Network
