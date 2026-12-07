import EthLib.Consensus.Proofs.Transition.InactivityLeakVoter
import EthLib.Consensus.Transition.Withdrawals
import EthLib.Base.Proofs.Nat
import Batteries.Data.UInt
/-! Review-only: the voter run bound with a whole-number starting effective balance in place of
the upward band. The general step and run lemmas, proved, not tested. -/
namespace EthLib.Consensus
open Base
variable {preset : Preset} {fork : Base.Fork}
def cappedFloor (preset : Preset) (cap balance : Gwei) : Nat :=
  (min balance cap).toNat - (min balance cap).toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- An updated effective balance is at least the old one or the rounded capped balance.

The cap is the largest effective balance that the update takes. -/
theorem min_le_updatedEffectiveBalance {cap balance effective updated : Gwei}
    (computed : updatedEffectiveBalance preset cap balance effective = .ok updated) :
    min effective.toNat (cappedFloor preset cap balance) ≤ updated.toNat := by
  -- The effective balance stays, or becomes its rounded balance, at most its cap.
  rcases updatedEffectiveBalance_cases computed with rfl | rfl
  · exact Nat.min_le_left _ _
  refine Nat.le_trans (Nat.min_le_right _ _) ?_
  rw [cappedFloor, UInt64.toNat_min, UInt64.toNat_min, toNat_rounded]
  exact Nat.le_min.mpr ⟨rounded_mono _ (Nat.min_le_left _ _),
    Nat.le_trans (Nat.sub_le _ _) (Nat.min_le_right _ _)⟩

/-- A larger capped balance stays at least as large once rounded down to an increment. -/
theorem cappedFloor_mono {cap low high : Gwei} (le : min low cap ≤ min high cap) :
    cappedFloor preset cap low ≤ cappedFloor preset cap high :=
  rounded_mono _ (UInt64.le_iff_toNat_le.mp le)

/-- The cap of the sweep lies between the lesser and the larger of the largest effective balance
and the effective balance.

It is read from a validator with the same effective balance and credentials. -/
theorem sweepMaxEffectiveBalance_between {entry validator : Validator}
    (sameBalance : entry.effectiveBalance = validator.effectiveBalance)
    (sameCredentials : entry.withdrawalCredentials = validator.withdrawalCredentials) :
    min (withdrawalMaxEffectiveBalance preset fork validator) validator.effectiveBalance ≤
        sweepMaxEffectiveBalance preset fork entry ∧
      (sweepMaxEffectiveBalance preset fork entry ≤
          withdrawalMaxEffectiveBalance preset fork validator ∨
        sweepMaxEffectiveBalance preset fork entry ≤ validator.effectiveBalance) := by
  have cap : withdrawalMaxEffectiveBalance preset fork entry =
      withdrawalMaxEffectiveBalance preset fork validator := by
    unfold withdrawalMaxEffectiveBalance getMaxEffectiveBalance hasCompoundingWithdrawalCredential
    rw [sameCredentials]
  have lowLeft : min (withdrawalMaxEffectiveBalance preset fork validator)
      validator.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset fork validator :=
    UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_min]; exact Nat.min_le_left _ _)
  have lowRight : min (withdrawalMaxEffectiveBalance preset fork validator)
      validator.effectiveBalance ≤ validator.effectiveBalance :=
    UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_min]; exact Nat.min_le_right _ _)
  unfold sweepMaxEffectiveBalance
  split
  · rename_i pq
    unfold PqDeposits.effectiveBalanceCap
    split
    · -- A frozen cap is the effective balance.
      rw [sameBalance]
      exact ⟨lowRight, .inr (UInt64.le_refl _)⟩
    · -- From PQ the cap of the credentials is the largest effective balance of the fork.
      have electra : Base.Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
      have largest : getMaxEffectiveBalance preset entry =
          withdrawalMaxEffectiveBalance preset fork entry := by
        unfold withdrawalMaxEffectiveBalance
        simp only [electra, ↓reduceIte]
      rw [largest, cap]
      exact ⟨lowLeft, .inl (UInt64.le_refl _)⟩
  · rw [cap]
    exact ⟨lowLeft, .inl (UInt64.le_refl _)⟩

/-- One epoch of a leak keeps three bounds on the effective and capped balances of a voter.

Outside an `early` fork, the increment must be within the upward band. -/
theorem voterBounds_step_aligned {early : Prop}
    {initial first largest balance effective settled cap updated last : Gwei}
    (aligned : ¬early → initial.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    -- The bound starts from the effective balance `initial` and the balance `first`.
    --
    -- Before the epoch, the effective balance is at least that bound.
    (bounded : min initial.toNat (cappedFloor preset largest first) ≤ effective.toNat)
    -- The capped balance is at least the lesser of the starting one and the effective balance.
    (held : min (min first largest).toNat effective.toNat ≤ (min balance largest).toNat)
    -- In an `early` fork it is at least the starting one.
    (heldEarly : early → (min first largest).toNat ≤ (min balance largest).toNat)
    -- The epoch raises the balance.
    (raised : balance ≤ settled)
    -- Its cap is at least the lesser of the largest and the effective balance, at most one of them.
    (capLow : min largest effective ≤ cap) (capHigh : cap ≤ largest ∨ cap ≤ effective)
    (computed : updatedEffectiveBalance preset cap settled effective = .ok updated)
    -- The later steps keep the lesser of the balance, the largest and the new effective balance.
    (kept : min settled (min largest updated) ≤ min last (min largest updated))
    -- In an `early` fork they keep the capped balance itself.
    (keptEarly : early → min settled largest ≤ min last largest) :
    min initial.toNat (cappedFloor preset largest first) ≤ updated.toNat ∧
      min (min first largest).toNat updated.toNat ≤ (min last largest).toNat ∧
      (early → (min first largest).toNat ≤ (min last largest).toNat) := by
  have raisedNat := UInt64.le_iff_toNat_le.mp raised
  have capLowNat := UInt64.le_iff_toNat_le.mp capLow
  have keptNat := UInt64.le_iff_toNat_le.mp kept
  have capHighNat : cap.toNat ≤ largest.toNat ∨ cap.toNat ≤ effective.toNat :=
    capHigh.imp UInt64.le_iff_toNat_le.mp UInt64.le_iff_toNat_le.mp
  have keptEarlyNat := fun e => UInt64.le_iff_toNat_le.mp (keptEarly e)
  simp only [UInt64.toNat_min] at capLowNat keptNat keptEarlyNat held heldEarly ⊢
  unfold cappedFloor at bounded ⊢
  rw [UInt64.toNat_min] at bounded ⊢
  -- The rounded capped balance is at most the capped balance.
  have floorLow := Nat.sub_le (min first.toNat largest.toNat)
    (min first.toNat largest.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
  rcases updatedEffectiveBalance_split computed with ⟨rfl, -, -⟩ | ⟨rfl, leaves⟩
  · -- The effective balance stays.
    exact ⟨bounded, by omega, fun e => by have := heldEarly e; have := keptEarlyNat e; omega⟩
  -- The effective balance becomes the rounded balance, at most the cap.
  rw [UInt64.toNat_min, toNat_rounded] at keptNat ⊢
  clear kept computed capLow capHigh raised keptEarly
  generalize preset.upwardBand = up at *
  generalize preset.downwardBand = down at *
  generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat = inc at *
  by_cases grown : min first.toNat largest.toNat ≤ min settled.toNat largest.toNat
  · -- The capped balance is at least the starting one, and so are their rounded values.
    have floorUp := rounded_mono inc grown
    have roundedUp := rounded_mono inc
      (Nat.min_le_left settled.toNat largest.toNat)
    exact ⟨by omega, by omega, fun e => by have := keptEarlyNat e; omega⟩
  · -- Otherwise the fork is not early, and the balance is at least the effective balance.
    have notEarly : ¬early := fun e => grown (by have := heldEarly e; omega)
    have initialAligned := aligned notEarly
    -- The bound is a whole number of increments: the starting effective balance is, by premise,
    -- and so is a rounded value.
    have floorAligned : (min first.toNat largest.toNat -
        min first.toNat largest.toNat % inc) % inc = 0 :=
      Nat.sub_mod_eq_zero_of_mod_eq (Nat.mod_mod _ _).symm
    have boundAligned : min initial.toNat (min first.toNat largest.toNat -
        min first.toNat largest.toNat % inc) % inc = 0 := by
      rcases Nat.le_total initial.toNat (min first.toNat largest.toNat -
        min first.toNat largest.toNat % inc) with le | le
      · rw [Nat.min_eq_left le]; exact initialAligned
      · rw [Nat.min_eq_right le]; exact floorAligned
    -- The balance is at least the effective balance, so its rounded value is at least the bound.
    have boundLe : min initial.toNat (min first.toNat largest.toNat -
        min first.toNat largest.toNat % inc) ≤ settled.toNat := by omega
    have roundedUp := rounded_mono inc boundLe
    rw [boundAligned, Nat.sub_zero] at roundedUp
    clear aligned heldEarly keptEarlyNat initialAligned floorAligned boundAligned
    refine ⟨?_, ?_, fun e => absurd e notEarly⟩
    · clear leaves keptNat capHighNat
      omega
    · clear leaves roundedUp boundLe bounded floorLow
      have := Nat.sub_le settled.toNat (settled.toNat % inc)
      omega

/-- A run keeps the effective balance of a voter above a bound read at the start.

Outside an `early` fork, the increment must be within the upward band. -/
theorem effectiveBalance_ge_of_voterBounds_aligned {early : Prop}
    {states slotted : Nat → BeaconState preset fork} {epochs index : Nat}
    {key : Cryptography.Bls.BLSPubkey}
    -- Each epoch transition raises the balance of the voter and keeps its key and credentials.
    --
    -- It updates the effective balance with the sweep cap of a validator with the same credentials.
    (epochStep : ∀ t < epochs, ∀ current,
      (states t).validators.data[index]? = some current →
      ∃ before settled effective now, (states t).balances.data[index]? = some before ∧
        (slotted t).balances.data[index]? = some settled ∧ before ≤ settled ∧
        (∃ entry : Validator, entry.effectiveBalance = current.effectiveBalance ∧
          entry.withdrawalCredentials = current.withdrawalCredentials ∧
          updatedEffectiveBalance preset (sweepMaxEffectiveBalance preset fork entry) settled
            current.effectiveBalance = .ok effective) ∧
        (slotted t).validators.data[index]? = some now ∧ now.effectiveBalance = effective ∧
        now.pubkey = current.pubkey ∧ now.withdrawalCredentials = current.withdrawalCredentials)
    -- The later steps keep the key and the effective balance of the voter.
    --
    -- They keep the lesser of its balance, its largest effective balance and its effective balance.
    --
    -- In an `early` fork they keep the lesser of its balance and its largest effective balance.
    (between : ∀ t < epochs, ∀ now, (slotted t).validators.data[index]? = some now →
      now.pubkey = key →
      ∃ final, (states (t + 1)).validators.data[index]? = some final ∧ final.pubkey = key ∧
        final.effectiveBalance = now.effectiveBalance ∧
        withdrawalMaxEffectiveBalance preset fork final =
          withdrawalMaxEffectiveBalance preset fork now ∧
        (∀ earlier, (slotted t).balances.data[index]? = some earlier →
          ∃ later, (states (t + 1)).balances.data[index]? = some later ∧
            min earlier (min (withdrawalMaxEffectiveBalance preset fork now) now.effectiveBalance) ≤
              min later (min (withdrawalMaxEffectiveBalance preset fork now) now.effectiveBalance)) ∧
        (early → ∀ earlier, (slotted t).balances.data[index]? = some earlier →
          ∃ later, (states (t + 1)).balances.data[index]? = some later ∧
            min earlier (withdrawalMaxEffectiveBalance preset fork now) ≤
              min later (withdrawalMaxEffectiveBalance preset fork now)))
    {validator : Validator} (found : (states 0).validators.data[index]? = some validator)
    (keyed : validator.pubkey = key)
    {balance : Gwei} (held : (states 0).balances.data[index]? = some balance)
    (aligned : ¬early → validator.effectiveBalance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0) :
    ∃ now, (states epochs).validators.data[index]? = some now ∧
      min validator.effectiveBalance.toNat
        (cappedFloor preset (withdrawalMaxEffectiveBalance preset fork validator) balance) ≤
        now.effectiveBalance.toNat := by
  -- The voter keeps its key and its largest effective balance, and the three bounds of a step.
  have kept : ∀ t ≤ epochs, ∃ current later,
      (states t).validators.data[index]? = some current ∧ current.pubkey = key ∧
      withdrawalMaxEffectiveBalance preset fork current =
        withdrawalMaxEffectiveBalance preset fork validator ∧
      (states t).balances.data[index]? = some later ∧
      min validator.effectiveBalance.toNat
        (cappedFloor preset (withdrawalMaxEffectiveBalance preset fork validator) balance) ≤
        current.effectiveBalance.toNat ∧
      min (min balance (withdrawalMaxEffectiveBalance preset fork validator)).toNat
          current.effectiveBalance.toNat ≤
        (min later (withdrawalMaxEffectiveBalance preset fork validator)).toNat ∧
      (early → (min balance (withdrawalMaxEffectiveBalance preset fork validator)).toNat ≤
        (min later (withdrawalMaxEffectiveBalance preset fork validator)).toNat) := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨validator, balance, found, keyed, rfl, held, Nat.min_le_left _ _,
        Nat.min_le_left _ _, fun _ => Nat.le_refl _⟩
    | succ t step =>
      intro bound
      have during : t < epochs := by omega
      obtain ⟨current, later, atCurrent, currentKey, currentCap, atLater, bounded, low, lowEarly⟩ :=
        step (by omega)
      obtain ⟨before, settled, effective, now, atBefore, atSettled, raised,
        ⟨entry, entryBalance, entryCredentials, effectiveOk⟩, atNow, nowEffective, nowKey,
        nowCredentials⟩ := epochStep t during current atCurrent
      rw [atLater, Option.some.injEq] at atBefore
      subst atBefore
      obtain ⟨final, atFinal, finalKey, finalEffective, finalCap, capped, cappedEarly⟩ :=
        between t during now atNow (nowKey.trans currentKey)
      -- The largest effective balance follows the credentials, which the epoch keeps.
      have nowCap := (withdrawalMaxEffectiveBalance_of_credentials (preset := preset)
        (fork := fork) nowCredentials).trans currentCap
      rw [nowCap, nowEffective] at capped
      rw [nowCap] at cappedEarly
      obtain ⟨last, atLast, lastLow⟩ := capped settled atSettled
      have lastEarly : early → min settled (withdrawalMaxEffectiveBalance preset fork validator) ≤
          min last (withdrawalMaxEffectiveBalance preset fork validator) := fun e => by
        obtain ⟨last', atLast', low'⟩ := cappedEarly e settled atSettled
        rw [atLast, Option.some.injEq] at atLast'
        exact atLast' ▸ low'
      obtain ⟨capLow, capHigh⟩ := sweepMaxEffectiveBalance_between (preset := preset)
        (fork := fork) entryBalance entryCredentials
      rw [currentCap] at capLow capHigh
      obtain ⟨boundedNext, lowNext, lowEarlyNext⟩ := voterBounds_step_aligned aligned bounded low lowEarly
        raised capLow capHigh effectiveOk lastLow lastEarly
      refine ⟨final, last, atFinal, finalKey, finalCap.trans nowCap, atLast, ?_, ?_, lowEarlyNext⟩
      · rw [finalEffective, nowEffective]
        exact boundedNext
      · rw [finalEffective, nowEffective]
        exact lowNext
  obtain ⟨current, -, atCurrent, -, -, -, low, -⟩ := kept epochs (Nat.le_refl _)
  exact ⟨current, atCurrent, low⟩

end EthLib.Consensus
#print axioms EthLib.Consensus.voterBounds_step_aligned
#print axioms EthLib.Consensus.effectiveBalance_ge_of_voterBounds_aligned
