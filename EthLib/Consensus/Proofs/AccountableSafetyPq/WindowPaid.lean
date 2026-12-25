module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingCeiling
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.Transition.Chain

/-!
# The rewards of a window and the floor on its total, from their recurrences

`WindowPaid` (S5, S6) follows from two recurrences on what a window pays.

`TotalFloored` (S7) follows from `WindowLost` by induction on the prefixes of a tail.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **The recurrences of the rewards and the whistleblower payments of a window.**

Attesters earn on their base, on what they were paid, and on what slashings paid them.

A slashing pays a fixed share of a stake that the payments can have raised. -/
def WindowRecurrence (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x _} tail px _ _ W A events =>
    let o := stakeSeen config x px
    ∀ T, rootSpend config preset o W < Nat.sqrt T → FlooredBefore tail T →
      creditsOf .rewards events * Nat.sqrt T ≤ earned config preset o W A +
          (W + 2) * preset.BASE_REWARD_FACTOR.toNat * upliftWithin config preset o W *
            (creditsOf .rewards events + creditsOf .slashings events) ∧
        creditsOf .slashings events * (preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1) ≤
          o.registry + fundedWithin config preset o W A + creditsOf .rewards events

/-- The positions whose validator cannot withdraw yet: it becomes withdrawable after this epoch.

A position leaves this set for good, since the epoch only grows and a withdrawable epoch that has
passed is never moved. -/
def unwithdrawn (y : ForkedBeaconState preset) : Finset Nat :=
  (Finset.range y.state.validators.data.size).filter fun j =>
    (y.state.validators.data[j]?).any fun v =>
      decide (getCurrentEpoch y.state < v.withdrawableEpoch)

/-- **K2.** The keys that cannot withdraw yet were credited at most what the window funds and pays.

Only a withdrawn key takes a deposit outside the churn, and a withdrawn key stays withdrawn.

So every credit to a key that cannot withdraw yet came through a funded or paid source. -/
def CreditsFunded (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  CapOrder preset →
  preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR →
  RingWindow preset → preset.IncrementWithinUpwardBand → config.UpgradeDelayFits →
  1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat →
  2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  OnWindow config checks preset fun {x y} _ px _ _ W A events =>
    ∑ j ∈ unwithdrawn y, credits j events ≤
      fundedWithin config preset (stakeSeen config x px) W A +
        creditsOf .rewards events + creditsOf .slashings events

/-- The price of the seats of an epoch's orbit, before the window's credits.

While `x` holds the orbit it is the orbit's reserves at `x`.

A later orbit is priced at the seats, the displaced core members, and their bands. -/
def orbitSeatPrice (config : Config) (preset : Preset) (x : ForkedBeaconState preset)
    (px : .pq ≤ x.fork) (W A : Nat) (epoch : Epoch) : Nat :=
  if epoch.toNat ≤ (getCurrentEpoch x.state).toNat then reserveOf x (orbitPositions x px epoch)
  else (stakeSeen config x px).seats + entriesWithin config preset (stakeSeen config x px) W A / 2 +
    config.ORBIT_SIZE.toNat * preset.upwardBand

/-- **K3.** Each orbit seat has a price `ob`, and its member counts at most that and its credits.

The price is one function for the whole tail, so a bound that reads it only grows along the tail.

The prices of an orbit sum to at most `orbitSeatPrice`. -/
def OrbitKeys (config : Config) (checks : SignatureChecks) (preset : Preset) : Prop :=
  OnWindow config checks preset fun {x y} tail px _ high W A _ =>
    ∃ ob : Epoch → Nat → Nat, ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), pre.append rest = tail → ∀ (pm : .pq ≤ m.fork) before,
      pre.balanceEvents high = .ok before → ∀ epoch,
        (epoch = getPreviousEpoch m.state ∨ epoch = getCurrentEpoch m.state) →
        (∑ j ∈ orbitPositions m pm epoch, ob epoch j ≤
            orbitSeatPrice config preset x px W A epoch) ∧
          ∀ j ∈ orbitPositions m pm epoch, effectiveAt m j ≤ ob epoch j + credits j before

/-- **S5, S6 from the recurrences**, when the whistleblower quotient is at least 2. -/
theorem windowPaid_of_recurrence
    (quotient : 2 ≤ preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
    (recurrence : WindowRecurrence config checks preset) : WindowPaid config checks preset := by
  intro g x y genesis shared tail px py high A events fits cover replayed bounded
  dsimp only
  intro T enough floor
  obtain ⟨rewards, slashings⟩ :=
    recurrence genesis shared tail px py high A events fits cover replayed bounded T enough floor
  exact le_paidWithin_of_recurrence (by omega) enough rewards slashings

/-- The count of the steps of a run. -/
private def runLength {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | _, .snoc pre _ => runLength pre + 1

private theorem runLength_append {x m y : ForkedBeaconState preset} (one : Run config checks x m)
    (two : Run config checks m y) :
    runLength (one.append two) = runLength one + runLength two := by
  induction two with
  | nil => rfl
  | snoc two step ih =>
    show runLength (one.append two) + 1 = runLength one + (runLength two + 1)
    rw [ih]
    omega

/-- **S7 from `WindowLost`.**

Each total before the end is above the floor, by induction on the prefixes of the tail.

So `WindowLost` applies at the floor itself, and the losses leave at least half the kept stake. -/
theorem totalFloored_of_lost
    (quotients : preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1 ≤
      preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (churns : ExitChurnOrder config)
    (term : StakeFall.windowTerm preset ≤ 2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (lost : WindowLost config checks preset) : TotalFloored config checks preset := by
  intro g x y genesis shared tail px py high A events fits cover replayed bounded limit
  -- The claim for every tail from `x` of at most `n` steps.
  suffices key : ∀ n {y : ForkedBeaconState preset} (tail : Run config checks x y)
      (py : .pq ≤ y.fork) (events : List (BalanceEvent preset)), runLength tail ≤ n →
      (getCurrentEpoch y.state).toNat ≤ high + 1 → tail.balanceEvents high = .ok events →
      BoundedBefore tail (UInt64.ofNat A) → y.state.RegistryWithinLimit → ∀ d, 2 ≤ d → ∀ total,
        getBaseRewardTotal config y.state = .ok total →
        totalFloor config preset d (stakeSeen config x px)
          (high + 1 - (getCurrentEpoch x.state).toNat) A ≤ total.toNat from
    key _ tail py events (Nat.le_refl _) cover replayed bounded limit
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y tail py events short cover replayed bounded limit d two total totalOk
  unfold totalFloor
  dsimp only
  split
  · exact Nat.zero_le _
  rename_i open_
  obtain ⟨enough, half⟩ := not_or.mp open_
  -- Each total before the end is at least the floor, which is the kept stake over `d` here.
  have floor : FlooredBefore tail (keptBeforeFlags config preset (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) A / d) := by
    intro m _ pre step rest split mTotal mOk
    subst split
    have later : runLength pre < n := by
      have : runLength (pre.snoc step) = runLength pre + 1 := rfl
      rw [runLength_append, this] at short
      omega
    have pm : .pq ≤ m.fork := Nat.le_trans px (fork_le_of_chainSteps pre.chainSteps)
    have epoch : (getCurrentEpoch m.state).toNat ≤ high + 1 := Nat.le_trans
      (UInt64.le_iff_toNat_le.mp
        (currentEpoch_le_of_chainSteps ((Run.nil.snoc step).append rest).chainSteps))
      cover
    obtain ⟨before, beforeOk, -⟩ := Run.balanceEvents_prefix pre ((Run.nil.snoc step).append rest)
      high events (by rw [← Run.snoc_append_eq]; exact replayed)
    -- A strict prefix of `pre` is a strict prefix of the tail.
    have boundedPre : BoundedBefore pre (UInt64.ofNat A) := by
      intro a b pre' step' rest' same
      exact bounded pre' step' (rest'.append ((Run.nil.snoc step).append rest))
        (by rw [Run.append_assoc, same, ← Run.snoc_append_eq])
    -- The registry only grows, so the limit at the end holds at `m`.
    have limitPre : m.state.RegistryWithinLimit := Nat.le_trans
      (registryGrows_of_chainSteps ((Run.nil.snoc step).append rest).chainSteps) limit
    have prior := ih (runLength pre) later pre pm before (Nat.le_refl _) epoch beforeOk boundedPre
      limitPre d two mTotal mOk
    unfold totalFloor at prior
    dsimp only at prior
    rwa [ite_eq_right open_] at prior
  have loss := lost quotients caps bands churns term genesis shared tail px py high A events fits
    cover replayed bounded limit _ (Nat.lt_of_not_le enough) floor total totalOk
  have := Nat.div_le_div_left two (by omega)
    (a := keptBeforeFlags config preset (stakeSeen config x px)
      (high + 1 - (getCurrentEpoch x.state).toNat) A)
  omega

end EthLib.Consensus.DirectSafety
