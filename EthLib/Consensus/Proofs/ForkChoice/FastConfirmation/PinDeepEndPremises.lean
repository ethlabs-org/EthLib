module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepTransport
public import EthLib.Consensus.Proofs.CoreEntryProgress

/-!
# The per-end premises of the outside rise on a branch run

pq-orbit-swarm task 518, item C1 of task 350's scope list.

`gatedOutsideRise_end_le_carry` takes three premises at an end of input `z`.

- `room`: the end's fixed epoch is below the largest epoch.
  A crossing proves it (`room_of_crossing`).
  From Electra the registry update computes `e + 1 + MAX_SEED_LOOKAHEAD` for its epoch `e`, checked.
- `activeOrIdle`: a key with a positive rise weight is active at `z`, or idle before it.
- `held`: such a key, with an assigned exit, is not withdrawable by `z`'s next epoch.

A positive rise weight on a branch makes the key active at the branch's last state.

That holds from `z`'s epoch on, and gives both key premises (`held_of_active_later`).

`held` holds only for keys with a positive weight, so the premises read `U.filter (0 < ρ ·)`.

The end bound reads only those keys.

So the corollaries `gatedOutsideRise_end_le_carry_riseWeightA` and `…B` state it over any `U`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety PinDeepJoint

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **From PQ, an end's fixed epoch is below the largest epoch.**

The epoch transition of the end runs the registry update.

From Electra that update computes `e + 1 + MAX_SEED_LOOKAHEAD` for the end's epoch `e`, checked. -/
theorem room_of_crossing {z : BeaconState preset .pq} {w : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (crossing : getCurrentEpoch z < getCurrentEpoch w.state) :
    (activityFixedEpoch z).toNat < 2 ^ 64 - 1 := by
  obtain ⟨after, afterOk, rfl⟩ := advanceSlotAcross_of_pq (Nat.le_refl _) ok
  obtain ⟨run, rfl⟩ := advanceSlot_steps afterOk
  dsimp only at crossing
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  obtain ⟨_, epochedOk⟩ | ⟨inside, same⟩ := epochIfLast_cases run.epochedOk
  · obtain ⟨epoch⟩ := (processEpoch_trace epochedOk).through_payments
    have justifiedSlot := (EpochStage.action_cases.mp epoch.justifiedOk).slot_eq
    have scoredSlot := (EpochStage.action_cases.mp epoch.scoredOk).slot_eq
    have rewardedSlot := (EpochStage.action_cases.mp epoch.rewardedOk).slot_eq
    have registered : processRegistryUpdates config epoch.rewarded = .ok epoch.registered :=
      EpochStage.action_cases.mp epoch.registeredOk
    simp only [processRegistryUpdates, show Fork.pectra ≤ Fork.pq by decide, ↓reduceIte,
      bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at registered
    obtain ⟨activation, activationOk, -⟩ := registered
    have fits := (computeActivationExitEpoch_ok_iff.mp activationOk).1
    have epochEq : getCurrentEpoch epoch.rewarded = getCurrentEpoch z := by
      simp only [getCurrentEpoch, rewardedSlot, scoredSlot, justifiedSlot, cachedEq]
    rw [epochEq] at fits
    rw [activityFixedEpoch_toNat]
    omega
  · -- Inside an epoch the slot keeps the epoch, against the crossing.
    exfalso
    have sum : run.next.toNat = z.slot.toNat + 1 := run.next_toNat
    have rem : run.next.toNat % preset.SLOTS_PER_EPOCH.toNat ≠ 0 := fun zero =>
      inside (UInt64.toNat_inj.mp (by simpa only [UInt64.toNat_mod, UInt64.toNat_zero] using zero))
    have lt := UInt64.lt_iff_toNat_lt.mp crossing
    simp only [getCurrentEpoch_toNat] at lt
    rw [sum, Nat.succ_div] at lt
    rw [sum] at rem
    split at lt
    · rename_i divides
      exact rem (Nat.mod_eq_zero_of_dvd divides)
    · omega

/-- **A key active at a later state from `z`'s epoch on is not withdrawable by `z`'s next epoch.**

Its exit at `z`, if assigned, is after `z`'s epoch, and it withdraws no earlier than it exits. -/
theorem held_of_active_later {g : ForkedBeaconState preset} {z : BeaconState preset .pq}
    {X : ForkedBeaconState preset} (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨.pq, z⟩) (run : Run config checks ⟨.pq, z⟩ X)
    {v : ValidatorIndex} {t : Epoch} (later : isActiveAt X.state t v.toNat = true)
    (from_ : getCurrentEpoch z ≤ t) :
    ∀ old, z.validators.data[v.toNat]? = some old → old.exitEpoch ≠ FAR_FUTURE_EPOCH →
      ¬ old.withdrawableEpoch < getCurrentEpoch z + 1 := by
  intro old found _ early
  have exits := exits_after_of_active_later (history.invariant genesis.invariant) run
    (Nat.le_refl _) found later from_
  have ordered := history.exitWithdrawableOrder genesis old (Array.mem_of_getElem? found)
  have exitsNat : (getCurrentEpoch z).toNat < old.exitEpoch.toNat := UInt64.lt_iff_toNat_lt.mp exits
  have orderedNat := UInt64.le_iff_toNat_le.mp ordered
  have earlyNat := UInt64.lt_iff_toNat_lt.mp early
  have top := old.withdrawableEpoch.toNat_lt
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)] at earlyNat
  omega

/-- A positive rise weight on A makes a key active at the call's state from the end's epoch on. -/
private theorem active_later_of_riseWeightA_pos (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split pulled : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (wf : AttestingSetsWellFormed pulled) {voters : Finset ValidatorIndex}
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled)) {v : ValidatorIndex}
    {E : ℕ} (pos : 0 < riseWeightA pq pulled voters updates v E) :
    ∃ t : Epoch, E ≤ t.toNat ∧ isActiveAt pulled t v.toNat = true := by
  rcases riseWeightA_pos pos with ⟨early, voter⟩ | credited
  · exact ⟨_, Nat.le_of_lt early, PinBranchDrift.active_of_coreSetAt pq wf (voting voter)⟩
  · exact active_later_of_credited window twoSlots genesis pre branch credited

/-- A positive rise weight on B makes a key active at the counted state from the end's epoch on. -/
private theorem active_later_of_riseWeightB_pos (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split counted : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split counted updates)
    (wf : AttestingSetsWellFormed counted) {voters : Finset ValidatorIndex} {v : ValidatorIndex}
    {E : ℕ} (pos : 0 < riseWeightB pq counted voters updates v E) :
    ∃ t : Epoch, E ≤ t.toNat ∧ isActiveAt counted t v.toNat = true := by
  rcases riseWeightB_pos pos with ⟨early, voter⟩ | credited
  · rcases Finset.mem_union.mp (quorumVoters_subset_pq pq counted (Finset.mem_sdiff.mp voter).1)
      with current | previous
    · exact ⟨_, Nat.le_of_lt early, PinBranchDrift.active_of_coreSetAt pq wf current⟩
    · have prevNat := getPreviousEpoch_toNat counted
      exact ⟨_, by omega, PinBranchDrift.active_of_coreSetAt pq wf previous⟩
  · exact active_later_of_credited window twoSlots genesis pre branch credited

/-- The three per-end premises, from a key's activity at a later state. -/
private theorem endPremises_of_active_later {g : ForkedBeaconState preset}
    {z : BeaconState preset .pq} {w X : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨.pq, z⟩) (toX : Run config checks ⟨.pq, z⟩ X)
    (ok : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (crossing : getCurrentEpoch z < getCurrentEpoch w.state)
    (U : Finset ValidatorIndex) (ρ : ValidatorIndex → ℤ)
    (later : ∀ v, 0 < ρ v →
      ∃ t : Epoch, (getCurrentEpoch z).toNat ≤ t.toNat ∧ isActiveAt X.state t v.toNat = true) :
    (activityFixedEpoch z).toNat < 2 ^ 64 - 1 ∧
      (∀ v ∈ U.filter (0 < ρ ·), 0 < ρ v → isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
        isActiveAt z (getPreviousEpoch z) v.toNat = false) ∧
      ∀ v ∈ U.filter (0 < ρ ·), ∀ old, z.validators.data[v.toNat]? = some old →
        old.exitEpoch ≠ FAR_FUTURE_EPOCH → ¬ old.withdrawableEpoch < getCurrentEpoch z + 1 := by
  have holds := history.invariant genesis.invariant
  refine ⟨room_of_crossing ok crossing, fun v _ pos => ?_, fun v member => ?_⟩
  · obtain ⟨t, from_, active⟩ := later v pos
    cases prev : isActiveAt z (getPreviousEpoch z) v.toNat
    · exact .inr rfl
    · exact .inl (active_now_of_prev_of_later (x := ⟨.pq, z⟩) holds toX (Nat.le_refl _) prev
        active (UInt64.le_iff_toNat_le.mpr from_))
  · obtain ⟨t, from_, active⟩ := later v (Finset.mem_filter.mp member).2
    exact held_of_active_later genesis history toX active (UInt64.le_iff_toNat_le.mpr from_)

/-- **The per-end premises of the outside rise on branch A, for keys with a positive rise weight.**

The end of input `z` is on the run to the call's state `pulled`.

The weight is `riseWeightA` at `z`'s epoch. -/
theorem endPremises_of_riseWeightA (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split pulled z : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    {w : ForkedBeaconState preset} (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (wf : AttestingSetsWellFormed pulled) (history : Run config checks g ⟨.pq, z⟩)
    (toPulled : Run config checks ⟨.pq, z⟩ ⟨.pq, pulled⟩) {voters : Finset ValidatorIndex}
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled))
    (ok : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (crossing : getCurrentEpoch z < getCurrentEpoch w.state) (U : Finset ValidatorIndex) :
    let ρ := fun v => riseWeightA pq pulled voters updates v (getCurrentEpoch z).toNat
    (activityFixedEpoch z).toNat < 2 ^ 64 - 1 ∧
      (∀ v ∈ U.filter (0 < ρ ·), 0 < ρ v → isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
        isActiveAt z (getPreviousEpoch z) v.toNat = false) ∧
      ∀ v ∈ U.filter (0 < ρ ·), ∀ old, z.validators.data[v.toNat]? = some old →
        old.exitEpoch ≠ FAR_FUTURE_EPOCH → ¬ old.withdrawableEpoch < getCurrentEpoch z + 1 :=
  endPremises_of_active_later genesis history toPulled ok crossing U _ fun _ pos =>
    active_later_of_riseWeightA_pos window twoSlots genesis pre branch wf voting pos

/-- **The per-end premises of the outside rise on branch B, for keys with a positive rise weight.**

The end of input `z` is on the run to the counted state.

The weight is `riseWeightB` at `z`'s epoch. -/
theorem endPremises_of_riseWeightB (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split counted z : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    {w : ForkedBeaconState preset} (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split counted updates)
    (wf : AttestingSetsWellFormed counted) (history : Run config checks g ⟨.pq, z⟩)
    (toCounted : Run config checks ⟨.pq, z⟩ ⟨.pq, counted⟩) {voters : Finset ValidatorIndex}
    (ok : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (crossing : getCurrentEpoch z < getCurrentEpoch w.state) (U : Finset ValidatorIndex) :
    let ρ := fun v => riseWeightB pq counted voters updates v (getCurrentEpoch z).toNat
    (activityFixedEpoch z).toNat < 2 ^ 64 - 1 ∧
      (∀ v ∈ U.filter (0 < ρ ·), 0 < ρ v → isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
        isActiveAt z (getPreviousEpoch z) v.toNat = false) ∧
      ∀ v ∈ U.filter (0 < ρ ·), ∀ old, z.validators.data[v.toNat]? = some old →
        old.exitEpoch ≠ FAR_FUTURE_EPOCH → ¬ old.withdrawableEpoch < getCurrentEpoch z + 1 :=
  endPremises_of_active_later genesis history toCounted ok crossing U _ fun _ pos =>
    active_later_of_riseWeightB_pos window twoSlots genesis pre branch wf pos

/-- The end bound reads only keys with a positive weight, so it holds over any `U`. -/
private theorem gatedOutsideRise_end_le_carry_filter {g w : ForkedBeaconState preset}
    {z : BeaconState preset .pq} (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g ⟨.pq, z⟩)
    (ok : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (crossing : getCurrentEpoch z < getCurrentEpoch w.state)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (U : Finset ValidatorIndex) (ρ : ValidatorIndex → ℤ)
    (premises : (activityFixedEpoch z).toNat < 2 ^ 64 - 1 ∧
      (∀ v ∈ U.filter (0 < ρ ·), 0 < ρ v → isActiveAt z (getCurrentEpoch z) v.toNat = true ∨
        isActiveAt z (getPreviousEpoch z) v.toNat = false) ∧
      ∀ v ∈ U.filter (0 < ρ ·), ∀ old, z.validators.data[v.toNat]? = some old →
        old.exitEpoch ≠ FAR_FUTURE_EPOCH → ¬ old.withdrawableEpoch < getCurrentEpoch z + 1) :
    let M := U.filter fun v => 0 < (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0)
    ∑ v ∈ U, (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0) + fundingCarry w ≤
      ∑ v ∈ M, (actualBalanceAt ⟨.pq, z⟩ v.toNat - effectiveAt ⟨.pq, z⟩ v.toNat) +
        ∑ v ∈ M, ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then
            consolidationGain z (getCurrentEpoch z + 1) c
          else 0).sum +
        fundingCarry ⟨.pq, z⟩ + depositChurnCap config Fork.pq := by
  obtain ⟨room, activeOrIdle, held⟩ := premises
  have bound := gatedOutsideRise_end_le_carry genesis history ok crossing delay delays lookahead
    room (U.filter (0 < ρ ·)) ρ activeOrIdle held
  -- Keys with a nonpositive weight add nothing, and are not in `M`.
  have sumEq : ∑ v ∈ U.filter (0 < ρ ·),
      (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0) =
      ∑ v ∈ U, (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ => by split <;> simp [*]
  have filterEq : (U.filter (0 < ρ ·)).filter (fun v =>
      0 < (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0)) =
      U.filter (fun v => 0 < (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0)) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun v _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    by_contra not
    simp [not] at h
  dsimp only at bound ⊢
  rw [sumEq, filterEq] at bound
  exact bound

open PinDeepJoint in
/-- **On branch A, an end's gated outside rise and carry fit its slack, carry and churn.**

It is `gatedOutsideRise_end_le_carry` over the caller's own `U`, with the rise weight `riseWeightA`.

`endPremises_of_riseWeightA` discharges its three premises. -/
theorem gatedOutsideRise_end_le_carry_riseWeightA (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split pulled z : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    {w : ForkedBeaconState preset} (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split pulled updates)
    (wf : AttestingSetsWellFormed pulled) (history : Run config checks g ⟨.pq, z⟩)
    (toPulled : Run config checks ⟨.pq, z⟩ ⟨.pq, pulled⟩) {voters : Finset ValidatorIndex}
    (voting : voters ⊆ coreSetAt pulled pq (getCurrentEpoch pulled))
    (ok : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (crossing : getCurrentEpoch z < getCurrentEpoch w.state)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (U : Finset ValidatorIndex) :
    let ρ := fun v => riseWeightA pq pulled voters updates v (getCurrentEpoch z).toNat
    let M := U.filter fun v => 0 < (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0)
    ∑ v ∈ U, (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0) + fundingCarry w ≤
      ∑ v ∈ M, (actualBalanceAt ⟨.pq, z⟩ v.toNat - effectiveAt ⟨.pq, z⟩ v.toNat) +
        ∑ v ∈ M, ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then
            consolidationGain z (getCurrentEpoch z + 1) c
          else 0).sum +
        fundingCarry ⟨.pq, z⟩ + depositChurnCap config Fork.pq :=
  gatedOutsideRise_end_le_carry_filter genesis history ok crossing delay delays lookahead U _
    (endPremises_of_riseWeightA window twoSlots genesis pre branch wf history toPulled voting ok
      crossing U)

open PinDeepJoint in
/-- **On branch B, an end's gated outside rise and carry fit its slack, carry and churn.**

It is `gatedOutsideRise_end_le_carry` over the caller's own `U`, with the rise weight `riseWeightB`.

`endPremises_of_riseWeightB` discharges its three premises. -/
theorem gatedOutsideRise_end_le_carry_riseWeightB (window : RingWindow preset)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {pq : .pq ≤ Fork.pq}
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    {split counted z : BeaconState preset .pq} {updates : List (BeaconState preset .pq)}
    {w : ForkedBeaconState preset} (pre : Run config checks g ⟨.pq, split⟩)
    (branch : PinBranchUpdates config checks pq split counted updates)
    (wf : AttestingSetsWellFormed counted) (history : Run config checks g ⟨.pq, z⟩)
    (toCounted : Run config checks ⟨.pq, z⟩ ⟨.pq, counted⟩) {voters : Finset ValidatorIndex}
    (ok : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    (crossing : getCurrentEpoch z < getCurrentEpoch w.state)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (U : Finset ValidatorIndex) :
    let ρ := fun v => riseWeightB pq counted voters updates v (getCurrentEpoch z).toNat
    let M := U.filter fun v => 0 < (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0)
    ∑ v ∈ U, (if 0 < ρ v then outsideRise deepUp v ⟨.pq, z⟩ w else 0) + fundingCarry w ≤
      ∑ v ∈ M, (actualBalanceAt ⟨.pq, z⟩ v.toNat - effectiveAt ⟨.pq, z⟩ v.toNat) +
        ∑ v ∈ M, ((z.pendingConsolidations (by decide)).data.toList.map fun c =>
          if c.targetIndex.toNat = v.toNat then
            consolidationGain z (getCurrentEpoch z + 1) c
          else 0).sum +
        fundingCarry ⟨.pq, z⟩ + depositChurnCap config Fork.pq :=
  gatedOutsideRise_end_le_carry_filter genesis history ok crossing delay delays lookahead U _
    (endPremises_of_riseWeightB window twoSlots genesis pre branch wf history toCounted ok
      crossing U)

end EthLib.Consensus.Models.Network
