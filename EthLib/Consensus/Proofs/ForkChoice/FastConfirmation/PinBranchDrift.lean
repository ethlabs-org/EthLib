module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBalanceDrift
public import EthLib.Consensus.Proofs.Transition.EffectiveRise
public import EthLib.Consensus.Proofs.Transition.BranchLedger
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

/-- A riser of the pin is active at some epoch after the state's, up to the window's end. -/
theorem pinUpcomingAt_active {state : BeaconState preset fork} {windowEnd : Epoch} {i : ℕ}
    (riser : pinUpcomingAt state windowEnd i = true) :
    ∃ ep, getCurrentEpoch state + 1 ≤ ep ∧ ep ≤ windowEnd ∧ isActiveAt state ep i = true := by
  unfold pinUpcomingAt at riser
  cases found : state.validators.data[i]? with
  | none => simp [found] at riser
  | some v =>
  simp only [found, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at riser
  have holds := riser
  obtain ⟨⟨⟨reach, activation⟩, exit⟩, order⟩ := holds
  -- The epoch is the later of the next epoch and the activation.
  by_cases early : v.activationEpoch ≤ getCurrentEpoch state + 1
  · refine ⟨_, UInt64.le_refl _, reach, isActiveAt_eq_true_iff.mpr ⟨v, found, ?_⟩⟩
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨early, exit⟩
  · refine ⟨v.activationEpoch, UInt64.le_of_lt (UInt64.not_le.mp early), activation,
      isActiveAt_eq_true_iff.mpr ⟨v, found, ?_⟩⟩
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
      obtain ⟨ep, low, high, active⟩ := pinUpcomingAt_active riser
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

end EthLib.Consensus.Models.Network.PinBranchDrift
