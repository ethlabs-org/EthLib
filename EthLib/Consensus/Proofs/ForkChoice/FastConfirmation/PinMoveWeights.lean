module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointRun
-- The private rules that evaluate a branch's coefficient at one end.
import all EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJointRun

/-!
# How much one validator's rise or fall can weigh over both branches

The weights are read at the ends of epochs that each branch crosses after the split.

One validator can move on both branches, so its two weights are bounded together.

Different validators can move on each branch, so each weight is also bounded alone.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinJointRun

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The largest weights of a key's rises and falls on both branches.

`n` is the number of ends that the call's branch crosses.

`riseA` and `fallA` weigh the call's branch, `riseB` and `fallB` the counted one. -/
def MoveWeights (n : ℕ) (riseA fallA riseB fallB : ℤ) : Prop :=
  riseA ≤ 2 ∧ riseB ≤ 3 ∧ riseA + riseB ≤ 3 ∧ (n = 0 → fallA ≤ 0) ∧ (n = 0 → fallB ≤ 2) ∧
    (n ≤ 1 → fallA ≤ 4 ∧ fallB ≤ 3 ∧ fallA + fallB ≤ 7) ∧
    fallA ≤ 5 ∧ fallB ≤ 5 ∧ fallA + fallB ≤ 9

instance (n : ℕ) (riseA fallA riseB fallB : ℤ) :
    Decidable (MoveWeights n riseA fallA riseB fallB) := by
  unfold MoveWeights; infer_instance

/-- The counted branch's drift weight is at least `-2`. -/
theorem weightB_low (other counted : Bool) : -2 ≤ PinJoint.weightB other counted := by
  decide +revert

/-- With no update on either branch, and one end on the call's. -/
theorem move_no_update (prev cur next voter other counted : Bool)
    (voterCur : (!voter || cur) = true)
    (otherIn : (!other || !voter) = true) :
    MoveWeights 1
      (max (PinJoint.weightA prev cur next voter) 0)
      (max (-(PinJoint.weightA prev cur next voter)) 0)
      (max (PinJoint.weightB other counted) 0)
      (max (-(PinJoint.weightB other counted)) 0) := by
  unfold MoveWeights
  revert voterCur otherIn; decide +revert

/-- At depth 3 with the counted state after the call. -/
theorem move_depth3 (prev cur next voter counted other activeB : Bool)
    (voterCur : (!voter || cur) = true)
    (otherIn : (!other || (!voter && (counted || cur))) = true) :
    MoveWeights 1
      (max (PinJoint.weightA prev cur next voter) 0)
      (max (-(PinJoint.weightA prev cur next voter)) 0)
      (max (max (PinJoint.weightB other counted + eventB cur counted activeB)
        (PinJoint.weightB other counted)) 0)
      (max (max (-(PinJoint.weightB other counted + eventB cur counted activeB))
        (-(PinJoint.weightB other counted))) 0) := by
  unfold MoveWeights
  revert voterCur otherIn; decide +revert

/-- At depth 4 with the counted state in the call's epoch. -/
theorem move_depth4_same (prev cur next voter counted other activeB : Bool)
    (voterCur : (!voter || cur) = true)
    (otherIn : (!other || (!voter && (counted || prev))) = true) :
    MoveWeights 2
      (max (max (PinJoint.weightA prev cur next voter + eventA prev cur)
        (PinJoint.weightA prev cur next voter)) 0)
      (max (max (-(PinJoint.weightA prev cur next voter + eventA prev cur))
        (-(PinJoint.weightA prev cur next voter))) 0)
      (max (max (PinJoint.weightB other counted + eventB prev counted activeB)
        (PinJoint.weightB other counted)) 0)
      (max (max (-(PinJoint.weightB other counted + eventB prev counted activeB))
        (-(PinJoint.weightB other counted))) 0) := by
  unfold MoveWeights
  revert voterCur otherIn; decide +revert

/-- At depth 4 with the counted state after the call. -/
theorem move_depth4 (prev cur next voter atB counted other activeB activeB' : Bool)
    (voterCur : (!voter || cur) = true)
    (otherIn : (!other || (!voter && (counted || atB))) = true) :
    MoveWeights 2
      (max (max (PinJoint.weightA prev cur next voter + eventA prev cur)
        (PinJoint.weightA prev cur next voter)) 0)
      (max (max (-(PinJoint.weightA prev cur next voter + eventA prev cur))
        (-(PinJoint.weightA prev cur next voter))) 0)
      (max (max (max (PinJoint.weightB other counted + eventB prev atB activeB +
          eventB atB counted activeB')
        (PinJoint.weightB other counted + eventB atB counted activeB'))
        (PinJoint.weightB other counted)) 0)
      (max (max (max (-(PinJoint.weightB other counted + eventB prev atB activeB +
          eventB atB counted activeB'))
        (-(PinJoint.weightB other counted + eventB atB counted activeB')))
        (-(PinJoint.weightB other counted))) 0) := by
  unfold MoveWeights
  revert voterCur otherIn; decide +revert

/-- **A key's largest rises and falls weigh at most these amounts on the two branches.**

Each maximum is over the ends that the branch can cross, in the order of the epochs.

From PQ within depth 4 a branch crosses at most two ends before the call, and one more after. -/
theorem moveKeyWeights (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {g : ForkedBeaconState preset}
    {split pulled counted : BeaconState preset .pq}
    (toG : Run config checks g ⟨.pq, split⟩) (runA : Run config checks ⟨.pq, split⟩ ⟨.pq, pulled⟩)
    (runB : Run config checks ⟨.pq, split⟩ ⟨.pq, counted⟩) (pq : .pq ≤ Fork.pq)
    {updatesA updatesB : List (BeaconState preset .pq)}
    (branchA : PinBranchUpdates config checks pq split pulled updatesA)
    (branchB : PinBranchUpdates config checks pq split counted updatesB)
    (later : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch counted).toNat)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch pulled).toNat + 1)
    (shallow : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch split).toNat + 2)
    (voters : Finset ValidatorIndex)
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled))
    (v : ValidatorIndex) :
    MoveWeights ((getCurrentEpoch pulled).toNat - (getCurrentEpoch split).toNat)
      (max (max (branchCoef (getCurrentEpoch pulled).toNat (wA pq pulled voters v) updatesA
        (evA (config := config) pq v) (getCurrentEpoch split).toNat)
      (branchCoef (getCurrentEpoch pulled).toNat (wA pq pulled voters v) updatesA
        (evA (config := config) pq v) ((getCurrentEpoch split).toNat + 1))) 0)
      (max (max (-branchCoef (getCurrentEpoch pulled).toNat (wA pq pulled voters v) updatesA
        (evA (config := config) pq v) (getCurrentEpoch split).toNat)
      (-branchCoef (getCurrentEpoch pulled).toNat (wA pq pulled voters v) updatesA
        (evA (config := config) pq v) ((getCurrentEpoch split).toNat + 1))) 0)
      (max (max (max (branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updatesB
        (evB (config := config) pq v) (getCurrentEpoch split).toNat)
      (branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updatesB
        (evB (config := config) pq v) ((getCurrentEpoch split).toNat + 1)))
      (branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updatesB
        (evB (config := config) pq v) ((getCurrentEpoch split).toNat + 2))) 0)
      (max (max (max (-branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updatesB
        (evB (config := config) pq v) (getCurrentEpoch split).toNat)
      (-branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updatesB
        (evB (config := config) pq v) ((getCurrentEpoch split).toNat + 1)))
      (-branchCoef (getCurrentEpoch counted).toNat (wB pq counted voters v) updatesB
        (evB (config := config) pq v) ((getCurrentEpoch split).toNat + 2))) 0) := by
  have shA := shapeA window twoSlots toG runA pq branchA shallow
  have shB := shapeB window twoSlots toG runB pq branchB (by omega)
  set c0 := (getCurrentEpoch split).toNat with hc0
  set Pp := coreSetAt pulled pq (getPreviousEpoch pulled) with hPp
  set Pc := coreSetAt pulled pq (getCurrentEpoch pulled) with hPc
  set Pn := coreSetAt pulled pq (getCurrentEpoch pulled + 1) with hPn
  set O := quorumVoters counted \ voters with hO
  set Cc := coreSetAt counted pq (getCurrentEpoch counted) with hCc
  have hwA : wA pq pulled voters v = PinJoint.weightA (decide (v ∈ Pp)) (decide (v ∈ Pc))
      (decide (v ∈ Pn)) (decide (v ∈ voters)) := rfl
  have hwB : wB pq counted voters v =
      PinJoint.weightB (decide (v ∈ O)) (decide (v ∈ Cc)) := by
    simp only [wB, ← hO, ← hCc]
  have vc : (!decide (v ∈ voters) || decide (v ∈ Pc)) = true := by
    by_cases h : v ∈ voters
    · simp [h, voting h]
    · simp [h]
  have otherIn : v ∈ O → v ∉ voters ∧
      (v ∈ Cc ∨ v ∈ coreSetAt counted pq (getPreviousEpoch counted)) := fun member => by
    refine ⟨(Finset.mem_sdiff.mp member).2, ?_⟩
    have := quorumVoters_subset_pq pq counted (Finset.mem_sdiff.mp member).1
    simpa [Finset.mem_union] using this
  rw [hwA, hwB]
  rcases shA with ⟨rfl, shortA⟩ | ⟨a0, rfl, twoA, epochA, readA0, writtenA0⟩ <;>
    rcases shB with ⟨rfl, shortB⟩ | ⟨b0, rfl, twoB, epochB, readB0, writtenB0⟩ |
      ⟨b0, b1, rfl, threeB, epochB0, epochB1, readB0, writtenB0, readB1, writtenB1⟩
  · -- No update on either branch.
    simp only [branchCoef_nil,
      show ¬ c0 + 1 < (getCurrentEpoch pulled).toNat by omega,
      show ¬ c0 + 1 < (getCurrentEpoch counted).toNat by omega,
      show ¬ c0 + 2 < (getCurrentEpoch counted).toNat by omega, ↓reduceIte]
    have fall := move_no_update (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn))
      (decide (v ∈ voters)) (decide (v ∈ O)) (decide (v ∈ Cc)) vc (by
        by_cases o : v ∈ O
        · simp [o, (otherIn o).1]
        · simp [o])
    have low := weightB_low (decide (v ∈ O)) (decide (v ∈ Cc))
    unfold MoveWeights at fall ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> split_ifs <;> omega
  · -- Depth 3, the counted state after the call.
    have kept : coreSetAt counted pq (getPreviousEpoch counted) = Pc := by
      have k1 : coreSetAt counted pq (getPreviousEpoch counted) =
          coreSetAt split pq (getCurrentEpoch split + 1) := by
        rw [← readB0]
        exact branchB.read_zero (by simp)
      have k2 : Pc = coreSetAt split pq (getCurrentEpoch split + 1) := by
        have farS := getCurrentEpoch_succ_lt_farFuture twoSlots split
        have far : FAR_FUTURE_EPOCH.toNat < 2 ^ 64 := UInt64.toNat_lt _
        have nextNat : (getCurrentEpoch split + 1).toNat = (getCurrentEpoch split).toNat + 1 := by
          rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
        rw [hPc, coreSetAt_congr pq (t' := getCurrentEpoch split + 1) (by omega)]
        exact coreSetAt_kept window pq runA (hi := (getCurrentEpoch pulled).toNat)
          (fun E lo hi => by rw [nextNat]; omega) le_rfl
      rw [k1, k2]
    simp only [branchCoef_nil, branchCoef_one,
      show ¬ c0 + 1 < (getCurrentEpoch pulled).toNat by omega,
      show c0 < (getCurrentEpoch counted).toNat by omega,
      show c0 + 1 < (getCurrentEpoch counted).toNat by omega,
      show ¬ c0 + 2 < (getCurrentEpoch counted).toNat by omega,
      show c0 < (getCurrentEpoch b0).toNat + 1 by omega,
      show ¬ c0 + 1 < (getCurrentEpoch b0).toNat + 1 by omega,
      show ¬ c0 + 2 < (getCurrentEpoch b0).toNat + 1 by omega, ↓reduceIte, add_zero,
      evB_eq (v := v) (readB0.trans kept) writtenB0]
    have others : (!decide (v ∈ O) || (!decide (v ∈ voters) &&
        (decide (v ∈ Cc) || decide (v ∈ Pc)))) = true := (by
        by_cases o : v ∈ O
        · obtain ⟨nv, inC⟩ := otherIn o
          rw [kept] at inC
          rcases inC with x | x <;> simp [o, nv, x]
        · simp [o])
    have fall := move_depth3 (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn))
      (decide (v ∈ voters)) (decide (v ∈ Cc)) (decide (v ∈ O))
      (isActiveAt b0 (getCurrentEpoch b0 + 2) v.toNat) vc others
    unfold MoveWeights at fall ⊢
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> (try split_ifs) <;> omega
  · omega
  · omega
  · -- Depth 4, the counted state in the call's epoch.
    have kA := branchA.read_zero (by simp)
    have kB := branchB.read_zero (by simp)
    simp only [List.getElem_cons_zero] at kA kB
    have same : coreSetAt counted pq (getPreviousEpoch counted) = Pp := by
      rw [← readB0, kB, ← kA, readA0]
    simp only [branchCoef_one,
      show c0 < (getCurrentEpoch pulled).toNat by omega,
      show c0 + 1 < (getCurrentEpoch pulled).toNat by omega,
      show c0 < (getCurrentEpoch a0).toNat + 1 by omega,
      show ¬ c0 + 1 < (getCurrentEpoch a0).toNat + 1 by omega,
      show c0 < (getCurrentEpoch counted).toNat by omega,
      show c0 + 1 < (getCurrentEpoch counted).toNat by omega,
      show ¬ c0 + 2 < (getCurrentEpoch counted).toNat by omega,
      show c0 < (getCurrentEpoch b0).toNat + 1 by omega,
      show ¬ c0 + 1 < (getCurrentEpoch b0).toNat + 1 by omega,
      show ¬ c0 + 2 < (getCurrentEpoch b0).toNat + 1 by omega, ↓reduceIte, add_zero,
      evA_eq (v := v) readA0 writtenA0, evB_eq (v := v) (readB0.trans same) writtenB0]
    have others : (!decide (v ∈ O) || (!decide (v ∈ voters) &&
        (decide (v ∈ Cc) || decide (v ∈ Pp)))) = true := (by
        by_cases o : v ∈ O
        · obtain ⟨nv, inC⟩ := otherIn o
          rw [same] at inC
          rcases inC with x | x <;> simp [o, nv, x]
        · simp [o])
    have fall := move_depth4_same (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn))
      (decide (v ∈ voters)) (decide (v ∈ Cc)) (decide (v ∈ O))
      (isActiveAt b0 (getCurrentEpoch b0 + 2) v.toNat) vc others
    have two : (getCurrentEpoch pulled).toNat - c0 = 2 := by omega
    rw [two]
    refine Eq.mp ?_ fall
    simp only [neg_zero, le_max_right, max_eq_left]
  · -- Depth 4, the counted state after the call.
    have kA := branchA.read_zero (by simp)
    have kB := branchB.read_zero (by simp)
    simp only [List.getElem_cons_zero] at kA kB
    have sameK : coreSetAt split pq (getCurrentEpoch split + 1) = Pp := by
      rw [← kA, readA0]
    simp only [branchCoef_one, branchCoef_two,
      show c0 < (getCurrentEpoch pulled).toNat by omega,
      show c0 + 1 < (getCurrentEpoch pulled).toNat by omega,
      show c0 < (getCurrentEpoch a0).toNat + 1 by omega,
      show ¬ c0 + 1 < (getCurrentEpoch a0).toNat + 1 by omega,
      show c0 < (getCurrentEpoch counted).toNat by omega,
      show c0 + 1 < (getCurrentEpoch counted).toNat by omega,
      show c0 + 2 < (getCurrentEpoch counted).toNat by omega,
      show c0 < (getCurrentEpoch b0).toNat + 1 by omega,
      show ¬ c0 + 1 < (getCurrentEpoch b0).toNat + 1 by omega,
      show ¬ c0 + 2 < (getCurrentEpoch b0).toNat + 1 by omega,
      show c0 < (getCurrentEpoch b1).toNat + 1 by omega,
      show c0 + 1 < (getCurrentEpoch b1).toNat + 1 by omega,
      show ¬ c0 + 2 < (getCurrentEpoch b1).toNat + 1 by omega, ↓reduceIte, add_zero, zero_add,
      evA_eq (v := v) readA0 writtenA0, evB_eq (v := v) (readB0.trans sameK) writtenB0,
      evB_eq (v := v) readB1 writtenB1]
    set prevB := coreSetAt counted pq (getPreviousEpoch counted) with hprevB
    have others : (!decide (v ∈ O) || (!decide (v ∈ voters) &&
        (decide (v ∈ Cc) || decide (v ∈ prevB)))) = true := by
      by_cases o : v ∈ O
      · obtain ⟨nv, inC⟩ := otherIn o
        rcases inC with x | x <;> simp [o, nv, x]
      · simp [o]
    have fall := move_depth4 (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn))
      (decide (v ∈ voters)) (decide (v ∈ prevB)) (decide (v ∈ Cc)) (decide (v ∈ O))
      (isActiveAt b0 (getCurrentEpoch b0 + 2) v.toNat)
      (isActiveAt b1 (getCurrentEpoch b1 + 2) v.toNat) vc others
    have two : (getCurrentEpoch pulled).toNat - c0 = 2 := by omega
    rw [two]
    refine Eq.mp ?_ fall
    simp only [add_assoc]

end EthLib.Consensus.Models.Network.PinJointRun
