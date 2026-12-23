module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCarriesDrain
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.ExitReserveBound
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinJustifiedPq
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDeepGeneric
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder

/-!
# The bookings that a branch makes after the split

A key with no exit at the split may get one on a branch, and land before the branch's end.

The run's departure queues price each such exit at its booking.

From PQ each churn reads at most `pinCoreTotal`, and `Run.pinCarries_within` bounds each carry.

So the bookings that land in a window fit its churns and one overshoot per queue.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Uint64 Models DirectSafety

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- **The bookings after the split land within the window's churns.**

Take keys with no exit at a PQ split, each of which gets one on a run to `last`.

Each exit lands after the split's epoch plus the seed lookahead, and by `last`'s epoch.

Then the amounts their bookings charge fit two caps of Izar and a churn per epoch past that
lookahead.

They also fit, once, what the queues of the finalized state `fin` carry above the PQ churns.

Each booking is a departure charge on the run, `PinPostBooked`.

The run's queue calls trace both queues from the split (`Run.departureCallTraces_seatsLowered`).

The split's carries fit a churn and their part of `pinCarryExcess fin` (`Run.pinCarries_within`).

An exit outside the queues would be at the PQ fork epoch, at or before the split's. -/
theorem Run.pinPostBookings_le {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (caps : CapOrder preset) (order : ExitChurnOrder config)
    -- From Izar the cap of Izar is at least that of Electra.
    (izarCap : .izar ≤ fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (fits : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat ≤ 2 * 10 ^ 17)
    (pq : .pq ≤ fork) {fin split last : BeaconState preset fork}
    (toFin : Run config checks g ⟨fork, fin⟩)
    (finToSplit : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (toLast : Run config checks ⟨fork, split⟩ ⟨fork, last⟩) (post : Finset ValidatorIndex)
    (fresh : ∀ v ∈ post, ∃ old w, split.validators.data[v.toNat]? = some old ∧
      old.exitEpoch = FAR_FUTURE_EPOCH ∧ last.validators.data[v.toNat]? = some w ∧
      w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat < w.exitEpoch.toNat ∧
      w.exitEpoch.toNat ≤ (getCurrentEpoch last).toNat) :
    ∃ booked : ValidatorIndex → ℕ, PinPostBooked config checks toLast post booked ∧
      stake booked post ≤ 2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
        ((getCurrentEpoch last).toNat -
            ((getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat)) *
          (pinExitChurn config preset + pinConsolidationChurn config preset) +
        pinCarryExcess (config := config) fin := by
  classical
  let toSplit := toFin.append finToSplit
  set c := (getCurrentEpoch split).toNat + preset.MAX_SEED_LOOKAHEAD.toNat
  set H := (getCurrentEpoch last).toNat
  set M := preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  -- The carries are bounded under the cap of Electra, which the cap of Izar is at least.
  have fitsElectra : (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) *
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤ 2 * 10 ^ 17 :=
    Nat.le_trans (Nat.mul_le_mul_left _ (UInt64.le_iff_toNat_le.mp
      (izarCap (Nat.le_trans (by decide) pq)))) fits
  -- An exit outside the queues is at the PQ fork epoch, at or before the split's.
  have pqLe : config.PQ_FORK_EPOCH.toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (toSplit.pqForkEpoch_le genesis pq)
  -- An exit outside the queues is at the Izar fork epoch, which the split has passed.
  have izarLe : config.IZAR_FORK_EPOCH.toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (toSplit.izarForkEpoch_le genesis (Nat.le_trans (by decide) pq))
  -- Each step of the run reads a total of at most `pinCoreTotal`.
  have stepTotals {a b : ForkedBeaconState preset} {step : Step config checks a b}
      (member : toLast.Contains step) :
      ∀ total, getTotalActiveBalance a.state = .ok total →
        total.toNat ≤ (pinCoreTotal config preset).toNat := by
    obtain ⟨pre, -, -⟩ := toLast.contains_split step member
    exact fun _ ok => pinCoreTotal_bounds genesis caps fitsElectra
      (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)) (toSplit.append pre) ok
  obtain ⟨exitsBefore, exitsAfter, consolidations, matched, exitCases, consolidationTrace,
      exitRates, consolidationRates⟩ :=
    DirectSafety.Run.departureCallTraces_seatsLowered toLast electra
      (consolidationCapAt config preset (pinCoreTotal config preset))
      (exitCapAt config preset (pinCoreTotal config preset))
      (fun step member => by
        obtain ⟨pre, -, -⟩ := toLast.contains_split step member
        exact (Run.invariant genesis.invariant (toSplit.append pre)).registryIndexable)
      (fun _ member _ computed => exitChurnLimit_le_exitCapAt order (stepTotals member) computed)
      (fun _ member _ _ computed =>
        consolidationChurnLimit_le_capAt order (stepTotals member) computed)
  -- The run stays at PQ, so one exit trace runs from the split.
  obtain ⟨-, empty, exitTrace⟩ := exitCases.resolve_right fun ⟨early, _⟩ =>
    absurd (Nat.lt_of_lt_of_le early (Nat.le_trans (by decide) pq)) (Nat.lt_irrefl _)
  subst empty
  rw [List.append_nil] at exitRates matched
  -- Each key has a call of its own, which its charge matches.
  have pick : ∀ v ∈ post, ∃ x ∈ exitsBefore ++ consolidations,
      x.index = some v.toNat ∧ c < x.call.epoch.toNat ∧ x.call.epoch.toNat ≤ H ∧
      x.call.amount.toNat ≤ M ∧
      ∃ charge ∈ toLast.departureCharges, charge.index = v.toNat ∧
        charge.amount = x.call.amount.toNat := by
    intro v member
    obtain ⟨old, w, found, unset, after, finite, landed, due⟩ := fresh v member
    obtain ⟨charge, charged, index, epoch⟩ :=
      departure_charge_of_assigned_lowered toLast v.toNat old w found after unset finite
    have epochEq : charge.epoch = w.exitEpoch.toNat := epoch.resolve_right fun ⟨_, atFork⟩ => by
      rw [atFork] at landed
      omega
    have amount : charge.amount ≤ M := by
      have bound := charge_amount_le genesis caps (toSplit.append toLast) izarCap charge
        (by rw [Run.departureCharges_append]; exact List.mem_append_right _ charged)
      simpa [capMaxAt_of_pq pq] using bound
    rcases matched charge charged with ⟨x, xIn, xIndex, xEpoch, xAmount⟩ | ⟨-, atFork⟩
    · refine ⟨x, xIn, by rw [xIndex, index], by omega, by omega, by omega,
        charge, charged, index, xAmount.symm⟩
    · omega
  by_cases emptyPost : post = ∅
  · exact ⟨fun _ => 0, by simp [emptyPost, PinPostBooked], by simp [emptyPost, stake]⟩
  obtain ⟨v0, inPost0⟩ := Finset.nonempty_iff_ne_empty.mpr emptyPost
  obtain ⟨x0, -⟩ := pick v0 inPost0
  have : Nonempty (IndexedDepartureCall preset config) := ⟨x0⟩
  choose! call callIn callIndex callAfter callWithin callAmount callCharge using pick
  refine ⟨fun v => (call v).call.amount.toNat, fun v member => ?_, ?_⟩
  · obtain ⟨charge, charged, index, amount⟩ := callCharge v member
    exact ⟨charge, charged, index, amount⟩
  have injective : ∀ a ∈ post, ∀ b ∈ post, call a = call b → a = b := by
    intro a inA b inB same
    have indices :=
      (callIndex a inA).symm.trans ((congrArg (·.index) same).trans (callIndex b inB))
    exact UInt64.toNat_inj.mp (Option.some.inj indices)
  -- The calls of one queue fit its churn over the window and one overshoot.
  have queueSum (xs : List (IndexedDepartureCall preset config)) {e0 e1 : Epoch} {a0 l1 : Gwei}
      (trace : DepartureQueueTrace e0 a0 (xs.map (·.call)) e1 l1) (cap : ℕ)
      (rates : ∀ x ∈ xs, x.call.rate.toNat ≤ cap) (X : ℕ)
      (carry : c < e0.toNat → a0.toNat ≤ cap + X)
      (S : Finset ValidatorIndex) (sub : S ⊆ post) (inXs : ∀ v ∈ S, call v ∈ xs) :
      ∑ v ∈ S, (call v).call.amount.toNat ≤ M + (H - c) * cap + X := by
    rw [← Finset.sum_image (f := fun x : IndexedDepartureCall preset config =>
      x.call.amount.toNat) (fun a inA b inB same => injective a (sub inA) b (sub inB) same)]
    have bound := trace_window_selected_carry_le (·.call) xs trace
      (fun x => decide (x ∈ S.image call)) c H cap M X rates
      (fun x _ chosen => by
        obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp (of_decide_eq_true chosen)
        exact callAmount v (sub inS))
      carry
    refine Nat.le_trans (sum_le_list_sum _ (xs.filter fun x => decide (x ∈ S.image call) &&
      decide (c < x.call.epoch.toNat) && decide (x.call.epoch.toNat ≤ H))
        (fun x => x.call.amount.toNat) fun x member => ?_) bound
    obtain ⟨v, inS, rfl⟩ := Finset.mem_image.mp member
    refine List.mem_filter.mpr ⟨inXs v inS, ?_⟩
    simp only [member, decide_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨callAfter v (sub inS), callWithin v (sub inS)⟩
  -- The split's carries, where they count, fit one churn and their part of the inherited carry.
  obtain ⟨exitCarry, consolidationCarry⟩ :=
    Run.pinCarries_within genesis caps order fitsElectra pq toFin finToSplit
  let inExit := fun v => call v ∈ exitsBefore
  have two : ∑ v ∈ post, (call v).call.amount.toNat =
      ∑ v ∈ post.filter inExit, (call v).call.amount.toNat +
        ∑ v ∈ post.filter (fun v => ¬ inExit v), (call v).call.amount.toNat :=
    (Finset.sum_filter_add_sum_filter_not post inExit _).symm
  have exitPart := queueSum exitsBefore exitTrace _ exitRates _
    (fun late => exitCarry (by simp only [c] at late; omega)) (post.filter inExit)
    (Finset.filter_subset _ _) (fun v member => (Finset.mem_filter.mp member).2)
  have consolidationPart := queueSum consolidations consolidationTrace _ consolidationRates _
    (fun late => consolidationCarry (by simp only [c] at late; omega))
    (post.filter fun v => ¬ inExit v) (Finset.filter_subset _ _)
    (fun v member => by
      obtain ⟨inPost, notExit⟩ := Finset.mem_filter.mp member
      rcases List.mem_append.mp (callIn v inPost) with inExits | inConsolidations
      · exact absurd inExits notExit
      · exact inConsolidations)
  unfold stake
  simp only [exitCapAt, consolidationCapAt] at exitPart consolidationPart
  simp only [pinCarryExcess, queueCarryExcess] at exitPart consolidationPart ⊢
  simp only [pinExitChurn, pinConsolidationChurn] at exitPart consolidationPart ⊢
  rw [Nat.mul_add]
  omega

/-- **The deep allowance's falls do not pay the repricing of a booking.**

A key that departs on B is outside B's counted core at its end, so its drift weight is `0`.

At each of B's ends the falls terms pay `2 + fallExtraB d e` per unit of the key's fall.

A key admitted to B's core after that fall spends `1` of it on the admission (`keyBridge_le`).

A key displaced and not admitted spends `2` on the displacement.

Either rest is below the `5` at which `pinDeepCoreCharge` weighs B's departures.

So `PinDeepBalanceDriftWithin` states the repricing on its own. -/
theorem bookingRepricing_exceeds_falls (d e : ℕ) :
    (2 + PinDeepGeneric.fallExtraB d e : ℤ) - -PinJoint.weightB false false -
        1 * PinJoint.bit true < 5 ∧
      (2 + PinDeepGeneric.fallExtraB d e : ℤ) - -PinJoint.weightB false false -
        2 * PinJoint.bit true < 5 := by
  have drift : -PinJoint.weightB false false = 0 := by decide
  have event : PinJoint.bit true = 1 := by decide
  rw [drift, event]
  unfold PinDeepGeneric.fallExtraB
  split <;> norm_num

end EthLib.Consensus.Models.Network
