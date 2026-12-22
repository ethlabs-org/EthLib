module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinKeyPath

/-!
# A charge's rise counted from its booking step

Each departure charge of a run has a step that charges it.

The run splits there: a prefix to that step's input, and a suffix that starts with the step.

At that input the key's effective balance is the charge's amount.

From PQ, the key rises from there by at most the suffix's end rises, not those before the booking.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **Each charge splits its run at its booking step, and the rise counts from there.**

The suffix starts at the charging step's input and keeps that step.

At that input the key's effective balance is the charge's amount; the key may be appended.

From PQ, its effective balance at the end exceeds that amount by at most the suffix's end rises. -/
theorem _root_.EthLib.Consensus.Run.departureCharge_suffix_rise
    {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (charge : DepartureCharge) (member : charge ∈ run.departureCharges) :
    ∃ (mid after : ForkedBeaconState preset) (pre : Run config checks x mid)
      (step : Step config checks mid after) (post : Run config checks after y),
      run = pre.append ((Run.nil.snoc step).append post) ∧
      charge ∈ step.departureCharges ∧
      effectiveAt mid charge.index = charge.amount ∧
      (.pq ≤ x.fork → effectiveAt y charge.index - charge.amount ≤
        ((Run.nil.snoc step).append post).keyEndRise charge.index) := by
  induction run with
  | nil => simp [Run.departureCharges] at member
  | @snoc middle last pre step ih =>
    -- The last step moves the key by at most its end rise there.
    have stepRise : .pq ≤ x.fork →
        effectiveAt last charge.index - effectiveAt middle charge.index ≤
          step.keyEndRise charge.index := fun pq => by
      have middlePq := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
      have := (Run.nil.snoc step).effectiveAt_sub_le_keyEndRise middlePq charge.index
      simpa only [Run.keyEndRise, Nat.zero_add] using this
    rcases List.mem_append.mp member with earlier | latest
    · -- An earlier charge keeps its split, and the suffix takes the last step.
      obtain ⟨mid, after, pre', step', post', split, charged, price, rise⟩ := ih earlier
      refine ⟨mid, after, pre', step', post'.snoc step, by rw [split]; rfl, charged, price,
        fun pq => ?_⟩
      have before := rise pq
      have now := stepRise pq
      have unfold : ((Run.nil.snoc step').append (post'.snoc step)).keyEndRise charge.index =
          ((Run.nil.snoc step').append post').keyEndRise charge.index +
            step.keyEndRise charge.index := by
        simp only [Run.append, Run.keyEndRise]
      omega
    · -- The last step charges the key at its effective balance at the step's input.
      have price : effectiveAt middle charge.index = charge.amount := by
        obtain ⟨⟨old, i⟩, present, added⟩ := List.mem_filterMap.mp latest
        dsimp only at added
        split at added
        · cases added
        · split at added
          · cases Option.some.inj added
            have found : middle.state.validators.data[i]? = some old := by
              simpa only [Array.getElem?_toList] using List.mem_zipIdx_iff_getElem?.mp present
            simp [effectiveAt, found]
          · cases added
      refine ⟨middle, last, pre, step, .nil, rfl, latest, price, fun pq => ?_⟩
      have now := stepRise pq
      have unfold : ((Run.nil.snoc step).append Run.nil).keyEndRise charge.index =
          step.keyEndRise charge.index := by
        simp only [Run.append, Run.keyEndRise, Nat.zero_add]
      omega

end EthLib.Consensus.Models.Network
