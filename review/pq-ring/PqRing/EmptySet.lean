import PqRing.Model
import PqRing.EnterCoreControl
import EthLib.Consensus.Proofs.Transition.FfgStake
import EthLib.Base.Proofs.MapM

namespace EthLib.Consensus.Ring

open Base Uint64

variable {preset : Preset} {s : RingState preset} {rc : RingConfig} {epoch : Epoch}

private theorem orbit_length {pool orbit : List ValidatorIndex}
    (ok : computeOrbit rc s epoch pool = .ok orbit) :
    orbit.length = min rc.ORBIT_SIZE.toNat pool.length := by
  simp only [computeOrbit, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨_, _, _, _, drawn, draw, rfl⟩ := ok
  simpa using mapM_ok_length draw

/-- At construction, the set is empty exactly when the registry used to draw it has no active,
unslashed validator for the target epoch. Later slashings do not rewrite the saved set. -/
theorem computed_empty_iff {drawState : RingState preset} {core : List ValidatorIndex} {set : AttestingSet}
    (positive : 0 < rc.ORBIT_SIZE.toNat) (noCore : getAttestingCandidates s epoch = [] → core = [])
    (ok : computeAttestingSet rc drawState epoch core (getAttestingCandidates s epoch) = .ok set) :
    set.core ++ set.orbit = [] ↔
      ∀ v ∈ s.beacon.validators.data.toList, ¬ (isActiveValidator v epoch = true ∧ v.slashed = false) := by
  simp only [computeAttestingSet, bind_ok_iff] at ok
  obtain ⟨orbit, draw, _, _, ok⟩ := ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  have len := orbit_length draw
  have empty : core ++ orbit = [] ↔ getAttestingCandidates s epoch = [] := by
    constructor
    · intro h
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h
      by_contra hn
      have hp : 0 < (getAttestingCandidates s epoch).length := List.length_pos_iff.mpr hn
      have := lt_min positive hp
      have zero : min rc.ORBIT_SIZE.toNat (getAttestingCandidates s epoch).length = 0 := by
        simpa using len.symm
      omega
    · intro h
      have hc := noCore h
      simp_all
  change core ++ orbit = [] ↔ _
  rw [empty]
  simp only [getAttestingCandidates, List.filterMap_eq_nil_iff, Prod.forall, List.mk_mem_zipIdx_iff_getElem?]
  constructor
  · intro h v hv both
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv
    simpa [both.1, both.2] using h v j hj
  · intro h v j hj
    have := h v (List.mem_iff_getElem?.mpr ⟨j, hj⟩)
    split <;> simp_all

/-- At the upgrade the core consists of the highest-ranked non-exiting entrants. Every one
belongs to the candidate list; the orbit can still draw candidates with a pending exit. -/
theorem upgrade_empty_iff {set : AttestingSet} (positive : 0 < rc.ORBIT_SIZE.toNat)
    (ok : computeUpgradeAttestingSet rc s epoch = .ok set) :
    set.core ++ set.orbit = [] ↔
      ∀ v ∈ s.beacon.validators.data.toList, ¬ (isActiveValidator v epoch = true ∧ v.slashed = false) := by
  apply computed_empty_iff positive _ ok
  intro h
  simp [getCoreEntrants, h]

/-- At an ordinary update it suffices to check the empty-candidate branch of `updateCore`:
filtering then removes the entire previous core, and there are no entrants in either leak mode. -/
theorem updated_empty_iff {out : RingState preset} {core : List ValidatorIndex} {set : AttestingSet}
    (positive : 0 < rc.ORBIT_SIZE.toNat) {config : Config}
    (update : updateCore config rc s epoch (getAttestingCandidates s epoch) = .ok (out, core))
    (ok : computeAttestingSet rc out epoch core (getAttestingCandidates s epoch) = .ok set) :
    set.core ++ set.orbit = [] ↔
      ∀ v ∈ s.beacon.validators.data.toList, ¬ (isActiveValidator v epoch = true ∧ v.slashed = false) := by
  apply computed_empty_iff positive _ ok
  intro none
  rw [none] at update
  simp only [updateCore, bind_ok_iff] at update
  obtain ⟨_, _, _, _, _, _, h⟩ := update
  split at h
  · simpa using (congrArg Prod.snd (Except.ok.inj h)).symm
  · simp only [bind_ok_iff] at h
    obtain ⟨_, _, _, _, result, step, h⟩ := h
    simp [getCoreEntrants, admitEntrants, pure, Except.pure] at step
    subst result
    simpa using (congrArg Prod.snd (Except.ok.inj h)).symm

/-- At the first PQ boundary, the previous epoch precedes the fork. Its participants are empty
regardless of the participation flags carried from Heze. Its balance is exactly one increment. -/
theorem previous_target_at_fork (before : getPreviousEpoch s.beacon < s.beacon.forkVersions.epoch) :
    (do let voters ← getUnslashedParticipatingIndices s TIMELY_TARGET_FLAG_INDEX (getPreviousEpoch s.beacon)
        accessor (getTotalBalance s.beacon voters)) = .ok preset.EFFECTIVE_BALANCE_INCREMENT := by
  have floor : getTotalBalance s.beacon [] = .ok preset.EFFECTIVE_BALANCE_INCREMENT := by
    apply getTotalBalance_ok_iff_stake.mpr
    simp [Models.stake]
  simp [getUnslashedParticipatingIndices, getActiveValidatorIndices, getAttestingSet, before,
    AttestingSet.empty, List.filterM, bind, Except.bind, pure, Except.pure, accessor, floor, Except.mapError]

/-- On mainnet the pre-fork empty target passes the previous bit's checked comparison exactly
up to 1.5 ETH of reported current balance (equivalently, at 1 ETH for whole-ETH totals). -/
theorem previous_pass_iff {s : RingState Preset.mainnet} {total threshold weight : Gwei}
    (before : getPreviousEpoch s.beacon < s.beacon.forkVersions.epoch)
    (_totalRead : getTotalActiveBalance s = .ok total)
    (double : mulChecked total 2 = .ok threshold)
    (triple : (do let voters ← getUnslashedParticipatingIndices s TIMELY_TARGET_FLAG_INDEX (getPreviousEpoch s.beacon)
                  let previous ← accessor (getTotalBalance s.beacon voters)
                  arith (mulChecked previous 3)) = .ok weight) :
    threshold ≤ weight ↔ total.toNat ≤ 1500000000 := by
  have prev := previous_target_at_fork before
  rw [← bind_assoc, prev] at triple
  have value : weight = 3000000000 := (Except.ok.inj triple).symm
  have size : threshold.toNat = total.toNat * 2 := (mulChecked_ok_iff.mp double).2
  rw [value, UInt64.le_iff_toNat_le, size]
  change _ ≤ 3000000000 ↔ _
  omega

/-- One member of F's actual set supplies its own effective balance as a lower bound. This
uses the balance at weighing time, not the balance on activation or at the earlier draw. -/
theorem member_le_fork_total {active : List ValidatorIndex} {i : ValidatorIndex} {total : Gwei}
    (read : getActiveValidatorIndices s (getCurrentEpoch s.beacon) = .ok active) (member : i ∈ active)
    (got : getTotalActiveBalance s = .ok total) : balanceAt s.beacon i.toNat ≤ total.toNat := by
  simp only [getTotalActiveBalance, read, bind, Except.bind, accessor] at got
  cases h : getTotalBalance s.beacon active with
  | error => simp [h, Except.mapError] at got
  | ok b =>
    simp only [h, Except.mapError, Except.ok.injEq] at got
    rw [← got, (getTotalBalance_ok_iff_stake.mp h).2.2]
    exact le_trans (Finset.single_le_sum (f := fun j : ValidatorIndex => balanceAt s.beacon j.toNat)
      (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr member)) (le_max_right ..)

namespace BoundaryControl

/- First PQ boundary at the end of epoch 10. Only key 0 remains active; it is registered,
unslashed and scheduled to exit in epoch 12. This is a constructed state, not a genesis run. -/
private def bits (b : Gwei) := do
  let base := EnterCoreControl.s0
  let v := { EnterCoreControl.validatorWith 7 b with exitEpoch := 12 }
  let post := { base with
    slot := 87
    forkVersions := { base.forkVersions with epoch := 10 }
    validators := .ofData #[v] (fun h => absurd h (by decide)) }
  let s := (initialRingState post).withSet 10 ⟨10, [], [0], 1⟩
  let target (e : Epoch) := do
    let voters ← getUnslashedParticipatingIndices s TIMELY_TARGET_FLAG_INDEX e
    accessor (getTotalBalance s.beacon voters)
  let prev ← target 9
  let total ← getTotalActiveBalance s
  let after ← transition (weighJustificationAndFinalization post total prev (← target 10))
  return (getAttestingCandidates s 10, total, prev, after.justificationBits.bits[1],
    after.justificationBits.bits[0])

/-- With one 1 ETH member, both floored tests pass without votes. With one 2 ETH member,
neither passes. Bit 1 records the previous test even if the current checkpoint supersedes it. -/
theorem one_and_two_ether : (bits 1000000000).toOption = some ([0], 1000000000, 1000000000, true, true) ∧
    (bits 2000000000).toOption = some ([0], 2000000000, 1000000000, false, false) := by decide +kernel

end BoundaryControl
end EthLib.Consensus.Ring
