module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinChargedTightWindow

/-!
# The charged sources' bookings at any call epoch

`Run.pinChargedBookingInterval` places each charge after `e = epoch(split) + MAX_SEED_LOOKAHEAD`.

It also places it no later than `epoch(call) − D`.

So the bookings fit `w = (epoch(call) − D) − e` epochs of churn, one overshoot and the carry excess.

When `w = 0` no charge fits, and the booked stake is `0`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **At any call epoch, the bookings fit the window's width of churn.**

The width is `w = (epoch(call) − D) − (epoch(split) + MAX_SEED_LOOKAHEAD)`, in `Nat`.

The booked stake is `0` if `w = 0`, and at most `M + w · C + consolidationCarryExcess C split`. -/
theorem Run.pinChargedWindowWidth_le (pq : .pq ≤ fork) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (fits : config.UpgradeDelayFits)
    {split fin : BeaconState preset fork} (history : Run config checks g ⟨fork, split⟩)
    (call : BeaconState preset fork)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, fin⟩)
    (empty : (split.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList = [])
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (C M : Nat)
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ C)
    (amounts : ∀ v ∈ ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset,
      ∀ charge ∈ run.departureCharges, charge.index = v.toNat → charge.amount ≤ M) :
    ∃ booked : ValidatorIndex → ℕ,
      PinPostBooked config checks run ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset
        booked ∧
      ((getCurrentEpoch call).toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
          ((getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat) = 0 →
        stake booked ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset = 0) ∧
      stake booked ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset ≤
        M + ((getCurrentEpoch call).toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat -
          ((getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)) * C +
          consolidationCarryExcess C split := by
  classical
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  set S := ((pinInflowQueue call fin).map (·.sourceIndex)).toFinset with SEq
  set e := (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
  set H := (getCurrentEpoch call).toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat
  have interval := Run.pinChargedBookingInterval pq genesis fits history call run empty delay
  obtain ⟨cons, trace, -, capped, bookings⟩ :=
    Run.firstExits_consolidationBookings run pq C rates delay
  -- Each source has its call in the one trace, landing in `(e, H]`, at most `M`.
  have pick : ∀ v ∈ S, ∃ x ∈ cons, x.index = some v.toNat ∧ e < x.call.epoch.toNat ∧
      x.call.epoch.toNat ≤ H ∧ x.call.amount.toNat ≤ M ∧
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
    have bounds := (interval _ member).2 _ charged rfl
    have bounded := amounts _ member _ charged rfl
    dsimp only at bounds bounded
    exact ⟨x, xIn, xIndex, by omega, by omega, bounded, _, charged, rfl, rfl⟩
  by_cases emptyS : S = ∅
  · exact ⟨fun _ => 0, by simp [emptyS, PinPostBooked], fun _ => by simp [emptyS, stake],
      by simp [emptyS, stake]⟩
  obtain ⟨v0, inS0⟩ := Finset.nonempty_iff_ne_empty.mpr emptyS
  obtain ⟨x0, x0In, -, after0, within0, -⟩ := pick v0 inS0
  have : Nonempty (IndexedDepartureCall preset config) := ⟨x0⟩
  choose! call' callIn callIndex callAfter callWithin callAmount callCharge using pick
  refine ⟨fun v => (call' v).call.amount.toNat, fun v member => callCharge v member,
    fun zero => absurd zero (by omega), ?_⟩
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
    (fun x => decide (x ∈ S.image call')) e H C M _ capped
    (fun x _ chosen => by
      obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp (of_decide_eq_true chosen)
      exact callAmount v inS)
    carry
  refine Nat.le_trans (sum_le_list_sum _ (cons.filter fun x => decide (x ∈ S.image call') &&
    decide (e < x.call.epoch.toNat) && decide (x.call.epoch.toNat ≤ H))
      (fun x => x.call.amount.toNat) fun x member => ?_) bound
  obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member
  refine List.mem_filter.mpr ⟨callIn v inS, ?_⟩
  simp only [member, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨callAfter v inS, callWithin v inS⟩

end EthLib.Consensus.Models.Network
