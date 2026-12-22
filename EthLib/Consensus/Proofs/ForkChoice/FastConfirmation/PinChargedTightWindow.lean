module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinChargedBookingInterval
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ExitReserveBound
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumReserve

/-!
# The first call that charges a source: one booking epoch

`Run.pinChargedBookingInterval` places each charge after the split's lookahead, `D` before the call.

When the call is one epoch past `Run.pinChargedEarlyCall`'s bound, the two ends meet.

Every charge then lands in the epoch after the lookahead, so the bookings fit one epoch's churn.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **At the first call that can charge a source, every charge lands in one epoch.**

That epoch is `epoch(split) + MAX_SEED_LOOKAHEAD + 1`, when the call is `D` epochs after it. -/
theorem Run.pinChargedTightWindow (pq : .pq ≤ fork) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (fits : config.UpgradeDelayFits)
    {split fin : BeaconState preset fork} (history : Run config checks g ⟨fork, split⟩)
    (call : BeaconState preset fork)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (empty : (split.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList = [])
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (tight : (getCurrentEpoch call).toNat = (getCurrentEpoch split).toNat +
      preset.MAX_SEED_LOOKAHEAD.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat + 1) :
    ∀ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
      (∃ charge ∈ run.departureCharges, charge.index = v.toNat) ∧
      ∀ charge ∈ run.departureCharges, charge.index = v.toNat →
        charge.epoch = (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat + 1 := by
  intro v member
  obtain ⟨exists_, interval⟩ := Run.pinChargedBookingInterval pq genesis fits history call run
    empty delay v member
  refine ⟨exists_, fun charge charged index => ?_⟩
  -- The charge lands after the lookahead, and at most `D` before the call.
  have bounds := interval charge charged index
  omega

/-- **At the first call that can charge a source, the bookings fit one epoch's churn.**

Each consolidation churn of the run is at most `C`, and each charge of a source at most `M`.

The bookings then fit one overshoot, one churn and the split's carry excess. -/
theorem Run.pinChargedTightWindow_le (pq : .pq ≤ fork) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (fits : config.UpgradeDelayFits)
    {split fin : BeaconState preset fork} (history : Run config checks g ⟨fork, split⟩)
    (call : BeaconState preset fork)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (empty : (split.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList = [])
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (tight : (getCurrentEpoch call).toNat = (getCurrentEpoch split).toNat +
      preset.MAX_SEED_LOOKAHEAD.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat + 1)
    (C M : Nat)
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ C)
    (amounts : ∀ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
      ∀ charge ∈ run.departureCharges, charge.index = v.toNat → charge.amount ≤ M) :
    ∃ booked : ValidatorIndex → ℕ,
      PinPostBooked config checks run ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset
        booked ∧
      stake booked ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset ≤
        M + C + consolidationCarryExcess C split := by
  classical
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  set S := ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset with SEq
  set e := (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
  have landed := Run.pinChargedTightWindow pq genesis fits history call run empty delay tight
  obtain ⟨cons, trace, -, capped, bookings⟩ :=
    Run.firstExits_consolidationBookings run pq C rates delay
  -- Each source has its call in the one trace, landing at `e + 1`, at most `M`.
  have pick : ∀ v ∈ S, ∃ x ∈ cons, x.index = some v.toNat ∧ e < x.call.epoch.toNat ∧
      x.call.epoch.toNat ≤ e + 1 ∧ x.call.amount.toNat ≤ M ∧
      ∃ charge ∈ run.departureCharges, charge.index = v.toNat ∧
        charge.amount = x.call.amount.toNat := by
    intro v member
    obtain ⟨entry, present, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
    have inQueue : entry ∈ (fin.pendingConsolidations electra).data.toList := by
      simp only [pinInflowQueue, electra, ↓reduceDIte, pinInflowEntries] at present
      exact List.mem_of_mem_filter present
    obtain ⟨x, xIn, xIndex, -, charged, -, -⟩ := bookings entry.sourceIndex.toNat
      (fun other old => by rw [empty] at old; exact absurd old List.not_mem_nil)
      ⟨entry, inQueue, rfl⟩
    have epoch := (landed _ member).2 _ charged rfl
    have bounded := amounts _ member _ charged rfl
    dsimp only at epoch bounded
    exact ⟨x, xIn, xIndex, by omega, by omega, bounded, _, charged, rfl, rfl⟩
  by_cases emptyS : S = ∅
  · exact ⟨fun _ => 0, by simp [emptyS, PinPostBooked], by simp [emptyS, stake]⟩
  obtain ⟨v0, inS0⟩ := Finset.nonempty_iff_ne_empty.mpr emptyS
  obtain ⟨x0, -⟩ := pick v0 inS0
  have : Nonempty (IndexedDepartureCall preset config) := ⟨x0⟩
  choose! call' callIn callIndex callAfter callWithin callAmount callCharge using pick
  refine ⟨fun v => (call' v).call.amount.toNat, fun v member => callCharge v member, ?_⟩
  -- Distinct sources have distinct calls, since each call names its source.
  have injective : ∀ a ∈ S, ∀ b ∈ S, call' a = call' b → a = b := by
    intro a inA b inB same
    have indices :=
      (callIndex a inA).symm.trans ((congrArg (·.index) same).trans (callIndex b inB))
    exact UInt64.toNat_inj.mp (Option.some.inj indices)
  -- A queue that opens after `e` opens where the excess reads the carry.
  have carry : e < (split.earliestConsolidationEpoch electra).toNat →
      (split.consolidationBalanceToConsume electra).toNat ≤
        C + consolidationCarryExcess C split := by
    intro opens
    have reads : (getCurrentEpoch split).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
        (split.earliestConsolidationEpoch electra).toNat := by omega
    simp only [consolidationCarryExcess, electra, ↓reduceDIte, reads, ↓reduceIte]
    omega
  unfold stake
  rw [← Finset.sum_image (f := fun x : IndexedDepartureCall preset config =>
    x.call.amount.toNat) injective]
  have bound := trace_window_selected_carry_le (·.call) cons trace
    (fun x => decide (x ∈ S.image call')) e (e + 1) C M _ capped
    (fun x _ chosen => by
      obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp (of_decide_eq_true chosen)
      exact callAmount v inS)
    carry
  rw [show e + 1 - e = 1 by omega, Nat.one_mul] at bound
  refine Nat.le_trans (sum_le_list_sum _ (cons.filter fun x => decide (x ∈ S.image call') &&
    decide (e < x.call.epoch.toNat) && decide (x.call.epoch.toNat ≤ e + 1))
      (fun x => x.call.amount.toNat) fun x member => ?_) bound
  obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member
  refine List.mem_filter.mpr ⟨callIn v inS, ?_⟩
  simp only [member, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨callAfter v inS, callWithin v inS⟩

end EthLib.Consensus.Models.Network
