module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBalanceDrift
public import EthLib.Consensus.Proofs.Transition.EffectiveRise
public import EthLib.Consensus.Proofs.Transition.BranchLedger
public import EthLib.Consensus.Proofs.Transition.EffectiveFall
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinPartialQueue
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.Genesis

/-!
# The PQ pin's branch drift from run facts

The drift of `PinBranchDriftWithin` splits into one term per key (pq-orbit-swarm task 324).

Each key's term is at most its rise and fall on each branch, at fixed weights, and its uplift.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinBranchDrift

/-- A bit as an integer. -/
def bit (x : Bool) : ℤ := if x then 1 else 0

/-- The weight of a key's change on branch A in the drift.

It is three for a voter, less one in the call's current core, less its turnover weight. -/
def weightA (prev cur next voter : Bool) : ℤ :=
  3 * bit voter - bit cur - (3 * bit (prev && !cur) + 2 * bit (cur && !next) + bit (next && !cur))

/-- The weight of a key's change on branch B in the drift.

It is three for a counted quorum voter outside the call's voters, less two in the counted core. -/
def weightB (other counted : Bool) : ℤ := 3 * bit other - 2 * bit counted

/-- One key's drift is at most its weighted rises and falls on both branches and its uplift.

The key is priced at `s + u`, its split balance `s` and its uplift `u`.

Its balances are `bP` at the call's state and `bQ` at the counted state.

A voter is in the call's current core.

A cohort key exits by the call's next epoch, so it is outside the call's next core.

A key outside the cohort has no uplift. -/
theorem key_le (prev cur next voter other counted cohort : Bool) (bP bQ s u : ℕ)
    (voterCur : voter = true → cur = true) (cohortNext : cohort = true → next = false)
    (flat : cohort = false → u = 0) :
    weightB other counted * ((bQ : ℤ) - (s + u)) +
        weightA prev cur next voter * ((bP : ℤ) - (s + u)) ≤
      2 * bit voter * ((bP - s : ℕ) : ℤ) + 4 * bit (prev || cur || next) * ((s - bP : ℕ) : ℤ) +
        3 * bit other * ((bQ - s : ℕ) : ℤ) + 2 * bit counted * ((s - bQ : ℕ) : ℤ) + 5 * u := by
  cases voter <;> cases cur <;> cases prev <;> cases next <;> cases other <;> cases counted <;>
    cases cohort <;> simp_all [weightA, weightB, bit] <;> omega

/-- A key in the call's previous and next cores, not in its current core, weighs `-4` on branch A.

So a fall on branch A costs it four times, not three (the review of EthLib PR 72). -/
theorem weightA_prev_next : weightA true false true false = -4 := by decide

/-- An unslashed counted quorum voter outside the call's voters and the counted core weighs `3`.

So a rise on branch B costs it three times, not once: the quorum spans two epochs. -/
theorem weightB_other : weightB true false = 3 := by decide


/-! ## The rise at one branch end, within the end's kept rise -/

open Base Uint64 Models

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- `C` is at most `⌈C / K⌉ * K`, for a positive `K`. -/
private theorem le_ceil_mul {C K : ℕ} (positive : 0 < K) : C ≤ (C + K - 1) / K * K := by
  have split := Nat.div_add_mod (C + K - 1) K
  have small := Nat.mod_lt (C + K - 1) positive
  rw [Nat.mul_comm] at split
  omega

/-- The pin's orbit factor is at least one. -/
private theorem one_le_pinOrbitScaleAt (state : BeaconState preset fork) (i : ℕ) :
    1 ≤ pinOrbitScaleAt state i := by
  unfold pinOrbitScaleAt
  split
  · split
    · split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- The attester factor of the reserve is at least one. -/
private theorem one_le_attesterScaleAt (state : BeaconState preset fork) (i : ℕ) :
    1 ≤ attesterScaleAt state i := by
  unfold attesterScaleAt
  split
  · refine (Nat.le_max_left _ _).trans' ?_
    dsimp only
    split
    · split
      · exact Nat.le_max_left _ _
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- From PQ, the attester factor covers `C / K` of each orbit that holds the attester. -/
private theorem le_attesterScaleAt (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {epoch : Epoch} (which : epoch = getPreviousEpoch state ∨ epoch = getCurrentEpoch state)
    {set : AttestingSet preset} (read : getAttestingSet state pq epoch = .ok set) {i : ℕ}
    (member : UInt64.ofNat i ∈ set.orbit.data) :
    set.orbitCandidateCount.toNat ≤ attesterScaleAt state i * set.orbit.data.size := by
  have positive : 0 < set.orbit.data.size := Array.size_pos_of_mem member
  have factor : (set.orbitCandidateCount.toNat + set.orbit.data.size - 1) /
      set.orbit.data.size ≤ attesterScaleAt state i := by
    unfold attesterScaleAt
    rw [dite_eq_left pq]
    dsimp only
    have hit : max 1 ((set.orbitCandidateCount.toNat + set.orbit.data.size - 1) /
        set.orbit.data.size) ≤ (match getAttestingSet state pq epoch with
        | .ok set => if set.orbit.data.contains (UInt64.ofNat i) then
            max 1 ((set.orbitCandidateCount.toNat + set.orbit.data.size - 1) /
              set.orbit.data.size) else 1
        | .error _ => 1) := by
      rw [read]
      simp only [Array.contains_iff_mem.mpr member, ↓reduceIte, le_refl]
    rcases which with rfl | rfl
    · exact (Nat.le_max_right _ _).trans (hit.trans (Nat.le_max_left _ _))
    · exact (Nat.le_max_right _ _).trans (hit.trans (Nat.le_max_right _ _))
  exact (le_ceil_mul positive).trans (Nat.mul_le_mul_right _ factor)

/-- A riser of the pin is active at some epoch from the state's on, up to the window's end.

The state's epoch is below the largest epoch, so its successor does not wrap. -/
theorem pinUpcomingAt_active {state : BeaconState preset fork} {windowEnd : Epoch} {i : ℕ}
    (noWrap : (getCurrentEpoch state).toNat + 1 < 2 ^ 64)
    (riser : pinUpcomingAt state windowEnd i = true) :
    ∃ ep, getCurrentEpoch state ≤ ep ∧ ep ≤ windowEnd ∧ isActiveAt state ep i = true := by
  have nextNat : (getCurrentEpoch state + 1).toNat = (getCurrentEpoch state).toNat + 1 := by
    rw [UInt64.toNat_add]
    simp only [UInt64.toNat_one]
    omega
  have below : getCurrentEpoch state ≤ getCurrentEpoch state + 1 := by
    rw [UInt64.le_iff_toNat_le, nextNat]
    omega
  unfold pinUpcomingAt at riser
  rcases Bool.or_eq_true_iff.mp riser with now | later
  · -- Active in the state's own epoch.
    simp only [Bool.and_eq_true, decide_eq_true_eq] at now
    exact ⟨_, UInt64.le_refl _, now.1, now.2⟩
  cases found : state.validators.data[i]? with
  | none => simp [found] at later
  | some v =>
  simp only [found, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at later
  obtain ⟨⟨⟨reach, activation⟩, exit⟩, order⟩ := later
  -- The epoch is the later of the next epoch and the activation.
  by_cases early : v.activationEpoch ≤ getCurrentEpoch state + 1
  · refine ⟨_, below, reach, isActiveAt_eq_true_iff.mpr ⟨v, found, ?_⟩⟩
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨early, exit⟩
  · refine ⟨v.activationEpoch, UInt64.le_trans below (UInt64.le_of_lt (UInt64.not_le.mp early)),
      activation, isActiveAt_eq_true_iff.mpr ⟨v, found, ?_⟩⟩
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨UInt64.le_refl _, order⟩

/-- From PQ, the pin's risers rise over one epoch end by at most the end's kept rise.

A riser may still be pending, which covers a key that departs a core it enters later.

The window must end within the epoch that the epoch's start already fixes. -/
theorem pinEndRise_le_keptRise {g y : ForkedBeaconState preset}
    {start z anc : BeaconState preset fork} {windowEnd : Epoch} (pq : .pq ≤ fork)
    (genesis : Genesis config checks g) (history : Run config checks g ⟨fork, start⟩)
    -- One run leads to `z` inside the epoch, another to `y` in the next epoch.
    (toZ : Run config checks ⟨fork, start⟩ ⟨fork, z⟩) (toY : Run config checks ⟨fork, start⟩ y)
    (within : y.state.RegistryWithinLimit) (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (hysteresis : Hysteresis start)
    (zEpoch : getCurrentEpoch z = getCurrentEpoch start)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch start).toNat + 1)
    -- The blocks up to `z` number at most one per slot of the epoch so far.
    (counted : toZ.blockCount ≤
      z.slot.toNat - (getCurrentEpoch z).toNat * preset.SLOTS_PER_EPOCH.toNat + 1)
    (fixed : windowEnd ≤ activityFixedEpoch start) (keys : Finset ℕ) :
    ∑ i ∈ Finset.range z.validators.data.size with
        pinUpcomingAt z windowEnd i = true ∧ i ∈ keys, (effectiveAt y i - balanceAt z i) ≤
      (pinEndGainLoss config z anc windowEnd).keptRise := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have capella : .shapella ≤ fork := Nat.le_trans (by decide) pq
  have notEarly : ¬ fork < .pq := Nat.not_lt.mpr pq
  have genesisBefore : g.fork < .pq := by rw [genesis.phase0]; decide
  have wfS : AttestingSetsWellFormed start :=
    AttestingSetsWellFormed.of_run_of_lt window.seedRoom history genesisBefore
  have invS := Run.invariant genesis.invariant history
  obtain ⟨debitedKeys, -, -, -, debitedCard, -, gainSide, -, -, -, -, -, -, -, capsKept, -, -⟩ :=
    toZ.balanceCorrections_of_same_epoch zEpoch invS.balancesMatch invS.exitsOrdered
      (fun _ => window.seedRoom) wfS
  -- The pin's orbit factor covers every member of the previous orbit.
  have orbitFit : ∀ (pq' : .pq ≤ fork) set,
      getAttestingSet z pq' (getPreviousEpoch z) = .ok set →
      ∀ i ∈ keys, UInt64.ofNat i ∈ set.orbit.data →
        set.orbitCandidateCount.toNat ≤ pinOrbitScaleAt z i * set.orbit.data.size := by
    intro pq' set read i _ member
    have positive : 0 < set.orbit.data.size := Array.size_pos_of_mem member
    have factor : (set.orbitCandidateCount.toNat + set.orbit.data.size - 1) /
        set.orbit.data.size ≤ pinOrbitScaleAt z i := by
      unfold pinOrbitScaleAt
      rw [dite_eq_left pq]
      simp only [read, Array.contains_iff_mem.mpr member, ↓reduceIte]
      exact Nat.le_max_right _ _
    exact (le_ceil_mul positive).trans (Nat.mul_le_mul_right _ factor)
  have bound := effectiveRise_le_pq_risers genesis history toZ toY caps withdrawDelay bands
    hysteresis within altair (fun _ => window.seedRoom) (fun _ => delays) zEpoch next
    (n := z.slot.toNat - (getCurrentEpoch z).toNat * preset.SLOTS_PER_EPOCH.toNat + 1)
    debitedKeys keys (scale := pinOrbitScaleAt z) (attesterScale := attesterScaleAt z) orbitFit
    (fun _ _ _ which read _ member => le_attesterScaleAt pq which read member)
    (pinUpcomingAt z windowEnd)
    (fun i riser => by
      obtain ⟨ep, low, high, active⟩ := pinUpcomingAt_active
        (by have := (getCurrentEpoch y.state).toNat_lt; rw [zEpoch]; omega) riser
      exact ⟨ep, low, UInt64.le_trans high fixed, active⟩)
    (debitedCard.trans (Nat.mul_le_mul_left _ counted))
    (fun v off => by
      -- From PQ no validator has a sync seat.
      have gain := (gainSide v off).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ counted) _)
      simp only [altair, notEarly, and_false, ↓reduceIte, ↓reduceDIte, syncSeats,
        Nat.mul_zero, Nat.zero_mul] at gain ⊢
      exact gain)
    capsKept
  have maxOrbit : ∀ i, max 1 (pinOrbitScaleAt z i) = pinOrbitScaleAt z i :=
    fun i => Nat.max_eq_right (one_le_pinOrbitScaleAt z i)
  have maxAttester : ∀ i, max 1 (attesterScaleAt z i) = attesterScaleAt z i :=
    fun i => Nat.max_eq_right (one_le_attesterScaleAt z i)
  simp only [toY.mergeGain_eq_zero_of_pq pq, Finset.sum_const_zero, Nat.add_zero, pq, altair,
    electra, capella, notEarly, and_false, ↓reduceIte, ↓reduceDIte, maxOrbit, maxAttester,
    capMaxAt, Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at bound
  unfold pinEndGainLoss reserveGainLoss reserveCredit
  simp (config := { zetaDelta := true }) only [pq, altair, electra, capella, notEarly,
    and_false, ↓reduceIte, ↓reduceDIte, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
  exact bound


/-! ## The fall at one branch end, within the end's loss -/

/-- A credit guard that reads a smaller credit, and the same slashed set, counts fewer blocks. -/
private theorem credited_guard {S P sr b n bd : ℕ} {E : Prop} [Decidable E] (le : S ≤ P)
    (counts : b ≤ n) :
    (if S = 0 ∧ E then 0 else b) ≤ (if P = 0 ∧ sr = 0 ∧ E then 0 else n) + bd := by
  split
  · exact Nat.zero_le _
  · rename_i notLeft
    split
    · rename_i right
      exact absurd ⟨by omega, right.2.2⟩ notLeft
    · omega

/-- From PQ, an attester's reward at a recent target is at most its base reward times its factor. -/
private theorem attesterReward_le (pq : .pq ≤ fork) {state : BeaconState preset fork}
    {total : Gwei} {i : ℕ} {epoch : Epoch}
    (which : epoch = getPreviousEpoch state ∨ epoch = getCurrentEpoch state) :
    ((attesterRewardAt state total (UInt64.ofNat i) epoch).toOption.getD 0).toNat ≤
      ((getBaseReward state total (UInt64.ofNat i)).toOption.getD 0).toNat *
        attesterScaleAt state i := by
  unfold attesterRewardAt
  rw [dite_eq_left pq]
  cases read : getAttesterBaseReward state pq total (UInt64.ofNat i) epoch with
  | error => exact Nat.zero_le _
  | ok reward =>
    simp only [Except.toOption, Option.getD_some]
    unfold getAttesterBaseReward at read
    obtain ⟨b, bOk, rest⟩ := bind_ok_iff.mp read
    obtain ⟨set, setOk, rest⟩ := bind_ok_iff.mp rest
    rw [bOk]
    simp only [Option.getD_some]
    have floor : b.toNat ≤ b.toNat * attesterScaleAt state i :=
      Nat.le_mul_of_pos_right _ (one_le_attesterScaleAt state i)
    split at rest
    · cases rest
      exact floor
    rename_i named
    have member : UInt64.ofNat i ∈ set.orbit.data := by simpa using named
    have fit := le_attesterScaleAt pq which setOk member
    simp only [liftArith, mapError_ok_iff, bind_ok_iff] at rest
    obtain ⟨product, productOk, size, sizeOk, quotientOk⟩ := rest
    obtain ⟨-, productValue⟩ := mulChecked_ok_iff.mp productOk
    obtain ⟨-, sizeValue⟩ := ofNatChecked_ok_iff.mp sizeOk
    obtain ⟨-, quotientValue⟩ := divChecked_ok_iff.mp quotientOk
    rw [quotientValue, productValue, sizeValue]
    rcases Nat.eq_zero_or_pos set.orbit.data.size with empty | nonempty
    · rw [empty, Nat.div_zero]
      exact Nat.zero_le _
    refine Nat.div_le_of_le_mul ?_
    calc b.toNat * set.orbitCandidateCount.toNat ≤
        b.toNat * (attesterScaleAt state i * set.orbit.data.size) := Nat.mul_le_mul_left _ fit
      _ = set.orbit.data.size * (b.toNat * attesterScaleAt state i) := by ac_rfl

/-- From PQ a validator's bound is its own cap: a compounding cap is at least Electra's. -/
private theorem capBoundAt_eq_of_pq (pq : .pq ≤ fork) (v : Validator) :
    capBoundAt preset fork v = withdrawalMaxEffectiveBalance preset fork v := by
  unfold capBoundAt
  split
  · rename_i both
    refine Std.LawfulOrderLeftLeaningMax.max_eq_left _ _ ?_
    rw [UInt64.le_iff_toNat_le]
    unfold withdrawalMaxEffectiveBalance
    simp only [both.2, decide_eq_true pq, Bool.and_self, ↓reduceIte]
    split
    · rename_i range
      have fits := Nat.lt_of_le_of_lt range.2 preset.MAX_EFFECTIVE_BALANCE_PQ.toNat_lt
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' fits]
      exact range.1
    · exact Nat.le_refl _
  · rfl

/-- A balance rounded down to an increment grows with the balance. -/
private theorem floor_mono {a b inc : ℕ} (le : a ≤ b) : a - a % inc ≤ b - b % inc := by
  rw [Nat.sub_eq_of_eq_add (Nat.div_add_mod a inc).symm,
    Nat.sub_eq_of_eq_add (Nat.div_add_mod b inc).symm]
  exact Nat.mul_le_mul_left _ (Nat.div_le_div_right le)

/-- The fall that a larger charge allows is larger. -/
private theorem fall_mono {E A band inc p q : ℕ} (le : p ≤ q) :
    (if E ≤ A - p + band then 0 else E - (A - p - (A - p) % inc)) ≤
      (if E ≤ A - q + band then 0 else E - (A - q - (A - q) % inc)) := by
  have floors := floor_mono (inc := inc) (Nat.sub_le_sub_left le A)
  split
  · exact Nat.zero_le _
  · split <;> omega

/-- The partials due to a key read as a list filter are its `dueAmount` at the epoch. -/
private theorem partials_eq_dueAmount (entries : List PendingPartialWithdrawal) (epoch : Epoch)
    (v : ValidatorIndex) :
    ((entries.filter fun w => w.validatorIndex.toNat = v.toNat ∧ w.withdrawableEpoch ≤ epoch).map
      (·.amount.toNat)).sum = PinPartialQueue.dueAmount epoch.toNat v entries := by
  unfold PinPartialQueue.dueAmount
  congr 2

/-- From PQ, the unslashed risers of an end fall over it by at most the end's loss.

A riser may be pending, so a key of a later core of the call is covered.

The partials read at `fin` cover those read at the epoch's start, within the withdrawal delay. -/
theorem pinEndFall_le_loss {g y : ForkedBeaconState preset}
    {fin start z : BeaconState preset fork} {windowEnd : Epoch} (pq : .pq ≤ fork)
    (genesis : Genesis config checks g) (history : Run config checks g ⟨fork, start⟩)
    (fromFin : Run config checks ⟨fork, fin⟩ ⟨fork, start⟩)
    (toZ : Run config checks ⟨fork, start⟩ ⟨fork, z⟩) (toY : Run config checks ⟨fork, start⟩ y)
    (within : y.state.RegistryWithinLimit) (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (hysteresis : Hysteresis start)
    (zEpoch : getCurrentEpoch z = getCurrentEpoch start)
    (next : (getCurrentEpoch y.state).toNat = (getCurrentEpoch start).toNat + 1)
    (counted : toZ.blockCount ≤
      z.slot.toNat - (getCurrentEpoch z).toNat * preset.SLOTS_PER_EPOCH.toNat + 1)
    -- The epoch's start is within the withdrawal delay of `fin`.
    (short : (getCurrentEpoch start).toNat < (getCurrentEpoch fin).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {keys : Finset ValidatorIndex}
    (fixed : windowEnd ≤ activityFixedEpoch start)
    (active : ∀ v ∈ keys, pinUpcomingAt z windowEnd v.toNat = true)
    (clean : ∀ v ∈ keys, ((y.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false) :
    ∑ v ∈ keys, (balanceAt z v.toNat - effectiveAt y v.toNat) ≤
      (pinEndGainLoss config z fin windowEnd).loss := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have notEarly : ¬ fork < .pq := Nat.not_lt.mpr pq
  have notHeze : ¬ fork < .hegota := Nat.not_lt.mpr (Nat.le_trans (by decide) pq)
  have genesisBefore : g.fork < .pq := by rw [genesis.phase0]; decide
  have wfS : AttestingSetsWellFormed start :=
    AttestingSetsWellFormed.of_run_of_lt window.seedRoom history genesisBefore
  have invS := Run.invariant genesis.invariant history
  -- The branch's corrections inside the epoch.
  obtain ⟨-, creditedKeys, pc, deposit, -, creditedCard, -, lossSide, zeroOff, electraZero, budget,
    -, -, -, -, -, -⟩ := toZ.balanceCorrections_of_same_epoch zEpoch invS.balancesMatch
      invS.exitsOrdered (fun _ => window.seedRoom) wfS
  -- The pin's orbit factor covers the epoch end's scaling of every previous-orbit member.
  obtain ⟨sc, scEq⟩ : ∃ sc : ValidatorIndex → ℕ, ∀ v, sc v = pinOrbitScaleAt z v.toNat :=
    ⟨_, fun _ => rfl⟩
  have scFit : ∀ (pq' : .pq ≤ fork) set,
      getAttestingSet z pq' (getPreviousEpoch z) = .ok set → ∀ i ∈ set.orbit.data,
        set.orbitCandidateCount.toNat ≤ max 1 (sc i) * set.orbit.data.size := by
    intro pq' set read i member
    rw [scEq, Nat.max_eq_right (one_le_pinOrbitScaleAt z _)]
    have positive : 0 < set.orbit.data.size := Array.size_pos_of_mem member
    have factor : (set.orbitCandidateCount.toNat + set.orbit.data.size - 1) /
        set.orbit.data.size ≤ pinOrbitScaleAt z i.toNat := by
      unfold pinOrbitScaleAt
      rw [dite_eq_left pq]
      simp only [read, UInt64.ofNat_toNat, Array.contains_iff_mem.mpr member, ↓reduceIte]
      exact Nat.le_max_right _ _
    exact (le_ceil_mul positive).trans (Nat.mul_le_mul_right _ factor)
  obtain ⟨below, owed, belowOff, belowSum, falls⟩ := effectiveFall_le_of_scales_risers
    (scale := sc) (m := toZ.blockCount)
    (n := z.slot.toNat - (getCurrentEpoch z).toNat * preset.SLOTS_PER_EPOCH.toNat + 1)
    genesis history Run.nil toZ toY caps bands withdrawDelay (fun _ => delays)
    (fun _ => window.seedRoom) scFit hysteresis within rfl zEpoch next (Nat.zero_le _)
    (by simpa only [Run.blockCount, Nat.zero_add] using counted)
    (fun v => pc v + deposit v) (pinUpcomingAt z windowEnd)
    (fun i riser => by
      obtain ⟨ep, low, high, act⟩ := pinUpcomingAt_active
        (by have := (getCurrentEpoch y.state).toNat_lt; rw [zEpoch]; omega) riser
      exact ⟨ep, low, UInt64.le_trans high fixed, act⟩)
    (fun v => (lossSide v).trans (by
      -- From PQ no validator has a sync seat.
      simp only [altair, notEarly, and_false, ↓reduceIte, ↓reduceDIte, syncSeats, Nat.mul_zero,
        Nat.zero_mul]
      omega))
  -- Each key's effective balance is within its cap at the epoch's start.
  have keptS : EffectiveKept start z := toZ.effectiveKept_of_same_epoch zEpoch
  have boundS := history.effectiveBalance_le_capBoundAt genesis caps
  have notAbove : ∀ v ∈ keys, ¬ ((start.validators.data[v.toNat]?).map fun w =>
      (withdrawalMaxEffectiveBalance preset fork w).toNat).getD 0 < balanceAt z v.toNat := by
    intro v key
    -- A riser is active at its epoch, which `start` fixes, so it is a position of `start`.
    obtain ⟨ep, -, high, activeZ⟩ := pinUpcomingAt_active
      (by have := (getCurrentEpoch y.state).toNat_lt; rw [zEpoch]; omega) (active v key)
    have activeS := (activeKept_of_chainSteps_of_pq toZ.chainSteps pq) ep
      (UInt64.le_trans high fixed) v.toNat
    rw [activeS] at activeZ
    obtain ⟨w, found, -⟩ := isActiveAt_eq_true_iff.mp activeZ
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    have kept := keptS v.toNat inside
    have capped := UInt64.le_iff_toNat_le.mp (boundS w (Array.mem_of_getElem? found))
    rw [capBoundAt_eq_of_pq pq] at capped
    simp only [effectiveAt, found, Option.map_some, Option.getD_some] at kept ⊢
    change balanceAt z v.toNat = _ at kept
    omega
  -- The partials due at the epoch's start are within those due at `fin`.
  have dueLe : ∀ v : ValidatorIndex,
      PinPartialQueue.dueAmount (getCurrentEpoch z).toNat v
          (start.pendingPartialWithdrawals electra).data.toList ≤
        PinPartialQueue.dueAmount (getCurrentEpoch z).toNat v
          (fin.pendingPartialWithdrawals electra).data.toList := by
    intro v
    have net := fromFin.pinPartialPaid_net_of_pq pq (getCurrentEpoch z).toNat
      (by rw [zEpoch]; exact short) (by rw [zEpoch]) v
    exact Nat.le_of_add_left_le net
  unfold pinEndGainLoss reserveGainLoss
  extract_lets epoch inc slots p positions validator effective actual cap capMax current before
    recent slashed baseTotal base seatReward seats sync depositChurn credit penalty syncProposer
    proposerCredit whistleblower depositCredit due dueStake proposers depositRecipients recipients
    nP debited transfers depositGain slashBack syncP blockDeposits creditedP creditMax joining
    crossing headroom keptRise gain partials fall syncPMax whistleblowerP maskBudget falls' loss
  show _ ≤ loss
  have lossEq : loss = ∑ i ∈ positions with pinUpcomingAt z windowEnd i = true, fall i +
      creditedP * (inc + 2 * preset.downwardBand + syncPMax) + maskBudget := rfl
  have syncZero : ∀ i, syncP i = 0 := by
    intro i
    simp only [syncP, sync, seats, notEarly, and_false, ↓reduceDIte, Nat.zero_mul, Nat.mul_zero]
  -- Each key loses at most its fall, and a band and its share if it was credited.
  have each : ∀ v ∈ keys, balanceAt z v.toNat - effectiveAt y v.toNat ≤ fall v.toNat +
      ((if v ∈ creditedKeys then inc + 2 * preset.downwardBand + syncPMax else 0) +
        min (pc v + deposit v) (below v)) := by
    intro v key
    have bound := falls v (active v key) (clean v key)
    have above := notAbove v key
    simp only [toY.mergeLoss_eq_zero_of_pq pq, Nat.add_zero, pq, true_and] at bound
    simp only [above, ↓reduceIte, Nat.add_zero] at bound
    have scV : max 1 (sc (UInt64.ofNat v.toNat)) = pinOrbitScaleAt z v.toNat := by
      rw [UInt64.ofNat_toNat, scEq, Nat.max_eq_right (one_le_pinOrbitScaleAt z _)]
    have due := dueLe v
    rw [← partials_eq_dueAmount, ← partials_eq_dueAmount] at due
    have fallen : balanceAt z v.toNat - effectiveAt y v.toNat ≤ fall v.toNat +
        (if pc v + deposit v = 0 then 0
         else inc + 2 * preset.downwardBand + syncP v.toNat +
           min (pc v + deposit v) (below v)) := by
      refine bound.trans (Nat.add_le_add ?_ ?_)
      · simp (config := { zetaDelta := true }) only [altair, electra, notEarly, and_false,
          ↓reduceIte, ↓reduceDIte, scV, reservePenalty] at due ⊢
        exact fall_mono (by omega)
      · rw [syncZero]
        simp (config := { zetaDelta := true }) only [notEarly, and_false, ↓reduceDIte,
          Nat.zero_mul, Nat.mul_zero, Nat.add_zero, le_refl]
    split at fallen
    · omega
    · rename_i credited
      have member : v ∈ creditedKeys := by
        by_contra outside
        exact credited (by rw [(zeroOff v outside).1, (zeroOff v outside).2])
      -- From PQ no key has a sync amount.
      have most : syncP v.toNat ≤ syncPMax := by rw [syncZero]; exact Nat.zero_le _
      simp only [member, ↓reduceIte]
      omega
  simp only [notEarly, notHeze, and_false, ↓reduceIte, ↓reduceDIte, Nat.add_zero, true_and]
    at creditedCard budget
  have keySum := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at keySum
  have fallSum := voters_sum_le fall
    (positions := positions.filter fun i => pinUpcomingAt z windowEnd i = true)
    fun v key => by
      obtain ⟨_, -, -, activeZ⟩ := pinUpcomingAt_active
        (by have := (getCurrentEpoch y.state).toNat_lt; rw [zEpoch]; omega) (active v key)
      obtain ⟨_, found, -⟩ := isActiveAt_eq_true_iff.mp activeZ
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1, active v key⟩
  -- The credited keys number at most the credited validators of the branch.
  have creditedLe : creditedKeys.card ≤ creditedP := by
    refine creditedCard.trans ?_
    show _ ≤ (if proposerCredit = 0 ∧ seatReward = 0 ∧ positions.filter (slashed ·) = ∅ then 0
      else nP) + blockDeposits
    refine credited_guard ((Finset.sum_le_sum fun i _ => ?_).trans (Nat.le_add_right _ _))
      (by simpa only [Run.blockCount, Nat.zero_add] using counted)
    exact Nat.max_le.mpr ⟨attesterReward_le pq (.inl rfl), attesterReward_le pq (.inr rfl)⟩
  have bandSum : ∑ v ∈ keys, (if v ∈ creditedKeys then
      inc + 2 * preset.downwardBand + syncPMax else 0) ≤
      creditedP * (inc + 2 * preset.downwardBand + syncPMax) := by
    refine (Finset.sum_le_sum_of_ne_zero (t := creditedKeys) fun v _ nonzero =>
      by_contra fun outside => nonzero (by simp [outside])).trans ?_
    rw [Finset.sum_ite_of_true fun v member => member, Finset.sum_const,
      nsmul_eq_mul, Nat.cast_id]
    exact Nat.mul_le_mul_right _ creditedLe
  -- The credits that hide a queued payment fit the mask budget.
  have budget' : ∑ v ∈ creditedKeys, pc v ≤ proposerCredit + whistleblowerP := by
    refine budget.trans (Nat.add_le_add
      ((Finset.sum_le_sum fun i _ => ?_).trans (Nat.le_add_right _ _)) (le_refl _))
    exact Nat.max_le.mpr ⟨attesterReward_le pq (.inl rfl), attesterReward_le pq (.inr rfl)⟩
  have maskSum : ∑ v ∈ keys, min (pc v + deposit v) (below v) ≤ maskBudget := by
    have byBelow : ∑ v ∈ keys, min (pc v + deposit v) (below v) ≤ ∑ v ∈ owed, below v :=
      (Finset.sum_le_sum fun v _ => Nat.min_le_right _ _).trans
        (Finset.sum_le_sum_of_ne_zero fun v _ nonzero =>
          by_contra fun outside => nonzero (belowOff v outside))
    have byCredit : ∑ v ∈ keys, min (pc v + deposit v) (below v) ≤
        ∑ v ∈ creditedKeys, pc v := by
      refine (Finset.sum_le_sum fun v _ => Nat.min_le_left _ _).trans ?_
      refine (Finset.sum_le_sum_of_ne_zero (f := fun v => pc v + deposit v) (t := creditedKeys)
        fun v _ nonzero => by_contra fun outside =>
          nonzero (by simp [(zeroOff v outside).1, (zeroOff v outside).2])).trans
        (Finset.sum_le_sum fun v _ => by rw [electraZero electra v, Nat.add_zero])
    have maskEq : maskBudget = min (proposerCredit + whistleblowerP)
        (preset.MAX_PENDING_PARTIALS_PER_WITHDRAWALS_SWEEP.toNat *
          (preset.MAX_EFFECTIVE_BALANCE_PQ.toNat - preset.MIN_ACTIVATION_BALANCE.toNat)) := by
      simp only [maskBudget, capMax, electra, pq, ↓reduceIte]
    simp only [electra, pq, ↓reduceIte] at belowSum
    rw [maskEq]
    exact le_min (byCredit.trans budget') (byBelow.trans belowSum)
  rw [lossEq]
  omega

end EthLib.Consensus.Models.Network.PinBranchDrift
