module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ExitReserveBound
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq
public import EthLib.Consensus.Proofs.Transition.DepartureQueue.PqConsolidations

/-!
# The consolidation bookings of fresh queued sources in a window

From PQ, take sources that are queued at the end of a run and were not queued at its start.

One trace of the consolidation queue books all of them (`Run.firstExits_consolidationBookings`).

So the bookings that land in a window fit its consolidation churn, one overshoot and the carry.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **The consolidation bookings of fresh queued sources fit one window of consolidation churn.**

Each source of `S` is queued at `last` and not at `split`, and its charge lands in `(c, H]`.

Their booked amounts fit one overshoot `M`, a churn `C` per epoch past `c`, and the carry `X`. -/
theorem Run.pinConsolidationSpend_le (pq : .pq ≤ fork) {split last : BeaconState preset fork}
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (C : Nat)
    (rates : ∀ {u w : ForkedBeaconState preset} (step : Step config checks u w),
      run.Contains step → ∀ rate : Gwei,
        getConsolidationChurnLimit config u.state = .ok rate → rate.toNat ≤ C)
    (S : Finset ValidatorIndex)
    (fresh : ∀ v ∈ S, ∀ c ∈ (split.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList,
      c.sourceIndex ≠ v)
    (queued : ∀ v ∈ S,
      ∃ c ∈ (last.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList,
        c.sourceIndex = v)
    (c H M X : Nat)
    (window : ∀ v ∈ S, ∀ charge ∈ run.departureCharges, charge.index = v.toNat →
      c < charge.epoch ∧ charge.epoch ≤ H ∧ charge.amount ≤ M)
    (carry : c < (split.earliestConsolidationEpoch (Nat.le_trans (by decide) pq)).toNat →
      (split.consolidationBalanceToConsume (Nat.le_trans (by decide) pq)).toNat ≤ C + X) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks run S booked ∧
      stake booked S ≤ M + (H - c) * C + X := by
  classical
  obtain ⟨cons, trace, -, capped, bookings⟩ :=
    run.firstExits_consolidationBookings pq C rates delay
  -- Each source has its call in the one trace, and its charge carries the call's epoch and amount.
  have pick : ∀ v ∈ S, ∃ x ∈ cons, x.index = some v.toNat ∧ c < x.call.epoch.toNat ∧
      x.call.epoch.toNat ≤ H ∧ x.call.amount.toNat ≤ M ∧
      ∃ charge ∈ run.departureCharges, charge.index = v.toNat ∧
        charge.amount = x.call.amount.toNat := by
    intro v member
    obtain ⟨x, xIn, xIndex, -, charged, -, -⟩ := bookings v.toNat
      (fun entry present same => fresh v member entry present (UInt64.toNat_inj.mp same))
      (by
        obtain ⟨entry, present, same⟩ := queued v member
        exact ⟨entry, present, congrArg UInt64.toNat same⟩)
    obtain ⟨after, within, bounded⟩ := window v member _ charged rfl
    exact ⟨x, xIn, xIndex, after, within, bounded, _, charged, rfl, rfl⟩
  by_cases emptyS : S = ∅
  · exact ⟨fun _ => 0, by simp [emptyS, PinPostBooked], by simp [emptyS, stake]⟩
  obtain ⟨v0, inS0⟩ := Finset.nonempty_iff_ne_empty.mpr emptyS
  obtain ⟨x0, -⟩ := pick v0 inS0
  have : Nonempty (IndexedDepartureCall preset config) := ⟨x0⟩
  choose! call callIn callIndex callAfter callWithin callAmount callCharge using pick
  refine ⟨fun v => (call v).call.amount.toNat, fun v member => callCharge v member, ?_⟩
  -- Distinct sources have distinct calls, since each call names its source.
  have injective : ∀ a ∈ S, ∀ b ∈ S, call a = call b → a = b := by
    intro a inA b inB same
    have indices :=
      (callIndex a inA).symm.trans ((congrArg (·.index) same).trans (callIndex b inB))
    exact UInt64.toNat_inj.mp (Option.some.inj indices)
  unfold stake
  rw [← Finset.sum_image (f := fun x : IndexedDepartureCall preset config =>
    x.call.amount.toNat) injective]
  have bound := trace_window_selected_carry_le (·.call) cons trace
    (fun x => decide (x ∈ S.image call)) c H C M X capped
    (fun x _ chosen => by
      obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp (of_decide_eq_true chosen)
      exact callAmount v inS)
    carry
  refine Nat.le_trans (sum_le_list_sum _ (cons.filter fun x => decide (x ∈ S.image call) &&
    decide (c < x.call.epoch.toNat) && decide (x.call.epoch.toNat ≤ H))
      (fun x => x.call.amount.toNat) fun x member => ?_) bound
  obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member
  refine List.mem_filter.mpr ⟨callIn v inS, ?_⟩
  simp only [member, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨callAfter v inS, callWithin v inS⟩

end EthLib.Consensus.Models.Network
