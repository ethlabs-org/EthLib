import PqRing.DrawSyncControl
import EthLib.Consensus.Proofs.Transition.Totality.PtcWindow

/-!
# From PQ the payload timeliness committee is drawn from the attesting set

This is the control for the PTC draw of the PQ-FORK section "Fork-aware draw contracts".

It is written for pq-orbit-swarm task 358.

It reuses the states of `DrawSyncControl`, on the mainnet preset, with draws queried for epoch 5.

Its registry is 32 copies of `electraV`, active, unslashed and at the Electra cap.

Every stored attesting set is the empty set of epoch 5.

- `ptc_pq_empty`: at PQ the beacon committee members of slot 160 are empty.
  So the PTC draw throws `noCandidates`, and the draws of epoch 5 do not end.
  At Heze the same registry draws, through `PtcDrawsEnd.of_atCap`.
- `old_of_eq_false`: so `PtcDrawsEnd.of_eq` needs the two forks on the same side of PQ.
- `old_room_not_new`: the room bound with `PTC_SIZE` does not imply the one with `ptcSize`.
- `room_presets`: it does on the mainnet and minimal presets.
-/

namespace EthLib.Consensus.DrawPtcControl

open Base DrawSyncControl

/-- 32 copies of `electraV`. -/
def registry : Array Validator := Array.replicate 32 electraV

/-- The PQ state with `registry`. -/
noncomputable abbrev pq32 := drawState .pq (by decide) registry

/-- The Heze state with `registry`. -/
noncomputable abbrev heze32 := drawState .hegota (by decide) registry

/-- Slot 160 is in epoch 5. -/
theorem slot160 : computeEpochAtSlot Preset.mainnet 160 = 5 := by decide

/-- At PQ the beacon committee members of slot 160 are empty. -/
theorem pq_members : slotCommitteeMembers pq32 160 = .ok #[] := by
  decide +kernel

/-- At PQ the PTC draws of epoch 5 do not end: at slot 160 the draw has no candidates. -/
theorem pq_not_ends : ¬ PtcDrawsEnd pq32 5 := by
  obtain ⟨seed, seedOk⟩ := getSeed_ok (state := pq32) (epoch := 5) DOMAIN_PTC_ATTESTER
    (by decide) (by decide)
  intro ends
  obtain ⟨_, drawn⟩ := ends seed seedOk 160 slot160 #[] pq_members
  simp [computeBalanceWeightedSelection, throw, throwThe, MonadExceptOf.throw, bind,
    Except.bind] at drawn

/-- At Heze the same registry ends its PTC draws: every validator is active and at the cap. -/
theorem heze_ends : PtcDrawsEnd heze32 5 := by
  have data : heze32.validators.data = registry := rfl
  have capped : ∀ validator ∈ heze32.validators.data,
      validator.effectiveBalance.toNat = drawCap Preset.mainnet .hegota := by
    intro validator member
    simp only [data, registry, Array.mem_replicate] at member
    rw [member.2]
    decide
  refine PtcDrawsEnd.of_atCap (by unfold DrawFits; decide)
    (fun validator member => Nat.le_of_eq (capped validator member))
    (PtcDrawable.full_of_active_atCap (fun pq => absurd pq (by decide))
      (fun pq => absurd pq (by decide)) (by decide) (by decide +kernel)
      (fun validator member _ => capped validator member))
    (by simp [data, registry]) (by simp [data, registry, ptcSize]; decide)
    (fun pq => absurd pq (by decide)) (fun pq => absurd pq (by decide))

/-- The current contract at PQ: the committee members are empty, and the PTC draw fails.

At Heze the same registry draws. -/
theorem ptc_pq_empty :
    slotCommitteeMembers pq32 160 = .ok #[] ∧ ¬ PtcDrawsEnd pq32 5 ∧ PtcDrawsEnd heze32 5 :=
  ⟨pq_members, pq_not_ends, heze_ends⟩

#print axioms ptc_pq_empty

/-- `PtcDrawsEnd.of_eq` from Heze to PQ, without the PQ premises, is false.

The members at PQ are empty, so this does not depend on the committee size. -/
theorem old_of_eq_false :
    ¬ ∀ (state : BeaconState Preset.mainnet .hegota) (other : BeaconState Preset.mainnet .pq)
      (epoch : Epoch), other.validators.data = state.validators.data →
      other.randaoMixes.elements = state.randaoMixes.elements →
      (.pectra ≤ Fork.pq ↔ .pectra ≤ Fork.hegota) →
      PtcDrawsEnd state epoch → PtcDrawsEnd other epoch := by
  intro old
  exact pq_not_ends (old heze32 pq32 5 rfl rfl (by decide) heze_ends)

#print axioms old_of_eq_false

/-- The mainnet preset with a PQ committee of `2^63`. -/
def bigPtc : Preset := { Preset.mainnet with PTC_SIZE_PQ := 2 ^ 63 }

/-- With two validators the room bound with `PTC_SIZE` holds and the one with `ptcSize` fails. -/
theorem old_room_not_new :
    bigPtc.PTC_SIZE.toNat * 2 < 2 ^ 64 ∧ ¬ (ptcSize bigPtc .pq).toNat * 2 < 2 ^ 64 := by
  unfold ptcSize
  decide

#print axioms old_room_not_new

/-- On the mainnet and minimal presets the PQ committee is no larger than `PTC_SIZE`. -/
theorem room_presets :
    (ptcSize Preset.mainnet .pq).toNat ≤ Preset.mainnet.PTC_SIZE.toNat ∧
      (ptcSize Preset.minimal .pq).toNat ≤ Preset.minimal.PTC_SIZE.toNat := by
  unfold ptcSize
  decide

#print axioms room_presets

end EthLib.Consensus.DrawPtcControl
