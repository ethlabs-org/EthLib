module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBalanceDrift
public import EthLib.Consensus.Proofs.Transition.EffectiveRise
public import EthLib.Consensus.Proofs.Transition.BranchLedger
public import EthLib.Consensus.Proofs.Transition.EffectiveFall
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound
import EthLib.Consensus.Proofs.ForkChoice.AttestingSetsHold
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.Genesis
import EthLib.Consensus.Proofs.Transition.EligibilityAppended
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.HistoricalStatements
import EthLib.Consensus.Proofs.ForkChoice.CheckpointAncestry
import EthLib.Consensus.Proofs.ForkChoice.CheckpointBlocks
import EthLib.Consensus.Proofs.ForkChoice.Network
import EthLib.Consensus.Proofs.Transition.ActiveKept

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

/-- From PQ, a run inside one epoch keeps the size of the registry: a PQ block appends none. -/
theorem size_of_same_epoch {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (pq : .pq ≤ x.fork) (same : getCurrentEpoch y.state = getCurrentEpoch x.state) :
    y.state.validators.data.size = x.state.validators.data.size := by
  refine Run.induction_of_same_epoch
    (fun z _ => z.state.validators.data.size = x.state.validators.data.size) rfl ?_ ?_ tail same
  · intro _ _ _ _ _ _ ok pre prior
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact (processBlock_validators_size (Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps))
      run.processedOk).trans prior
  · intro _ _ _ _ _ _ lastEq cachedOk _ prior
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior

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
    (within : z.RegistryWithinLimit) (bands : preset.IncrementWithinUpwardBand)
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
  -- Every state of the epoch has the registry of `z`.
  have bound := effectiveRise_le_pq_risers_inside genesis history toZ toY caps withdrawDelay bands
    hysteresis (fun run same _ => by
      show _ ≤ _
      rw [size_of_same_epoch run pq same, ← size_of_same_epoch toZ pq zEpoch]
      exact within) altair (fun _ => window.seedRoom) (fun _ => delays) zEpoch next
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

/-- From PQ, the pin's risers rise over an epoch end by at most its reward rise and deposit credit.

Each riser's rise is read less what `z` reads into it from the consolidations.

That is the end's kept rise without the due stake. -/
theorem pinEndRise_sub_inflow_le {g y : ForkedBeaconState preset}
    {start z anc : BeaconState preset fork} {windowEnd : Epoch} (pq : .pq ≤ fork)
    (genesis : Genesis config checks g) (history : Run config checks g ⟨fork, start⟩)
    -- One run leads to `z` inside the epoch, and the slot that ends it to `y`.
    (toZ : Run config checks ⟨fork, start⟩ ⟨fork, z⟩)
    (ok : advanceSlotAcross config checks ⟨fork, z⟩ = .ok y)
    (within : z.RegistryWithinLimit) (bands : preset.IncrementWithinUpwardBand)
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
        pinUpcomingAt z windowEnd i = true ∧ i ∈ keys,
        (effectiveAt y i - balanceAt z i - (if electra : .pectra ≤ fork then
          ((z.pendingConsolidations electra).data.toList.map fun c =>
            if c.targetIndex.toNat = i then consolidationGain z (getCurrentEpoch z + 1) c
            else 0).sum
        else 0)) ≤
      (pinEndGainLoss config z anc windowEnd).rewardRise + (if electra : .pectra ≤ fork then
        (z.depositBalanceToConsume electra).toNat +
          ((depositChurnLimit config z).toOption.getD 0).toNat
      else 0) := by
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
  -- Every state of the epoch has the registry of `z`.
  have bound := (effectiveRise_le_pq_risers_split genesis history toZ (toZ.snoc (Step.slot ok))
    caps withdrawDelay bands hysteresis (fun run same _ => by
      show _ ≤ _
      rw [size_of_same_epoch run pq same, ← size_of_same_epoch toZ pq zEpoch]
      exact within) altair (fun _ => window.seedRoom) (fun _ => delays) zEpoch next toZ ok .nil
    rfl (congrArg UInt64.toNat zEpoch) next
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
    capsKept).2
  have maxOrbit : ∀ i, max 1 (pinOrbitScaleAt z i) = pinOrbitScaleAt z i :=
    fun i => Nat.max_eq_right (one_le_pinOrbitScaleAt z i)
  have maxAttester : ∀ i, max 1 (attesterScaleAt z i) = attesterScaleAt z i :=
    fun i => Nat.max_eq_right (one_le_attesterScaleAt z i)
  simp only [(toZ.snoc (Step.slot ok)).mergeGain_eq_zero_of_pq pq, Finset.sum_const_zero,
    Nat.add_zero, pq, altair, electra, capella, notEarly, and_false, ↓reduceIte, ↓reduceDIte,
    maxOrbit, maxAttester,
    capMaxAt, Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at bound
  unfold pinEndGainLoss reserveGainLoss reserveCredit
  simp (config := { zetaDelta := true }) only [pq, altair, electra, capella, notEarly,
    and_false, ↓reduceIte, ↓reduceDIte, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
  omega


/-! ## The fall at one branch end, within the end's loss -/

/-- A balance rounded down to an increment grows with the balance. -/
private theorem floor_mono {a b inc : ℕ} (le : a ≤ b) : a - a % inc ≤ b - b % inc := by
  rw [Nat.sub_eq_of_eq_add (Nat.div_add_mod a inc).symm,
    Nat.sub_eq_of_eq_add (Nat.div_add_mod b inc).symm]
  exact Nat.mul_le_mul_left _ (Nat.div_le_div_right le)

/-- The fall that a larger balance read allows is smaller. -/
private theorem gap_anti {E band inc a b : ℕ} (le : a ≤ b) :
    (if E ≤ b + band then 0 else E - (b - b % inc)) ≤
      (if E ≤ a + band then 0 else E - (a - a % inc)) := by
  have floors := floor_mono (inc := inc) le
  split
  · exact Nat.zero_le _
  · split <;> omega

/-- From PQ, the unslashed risers of an end fall over it by at most the end's falls.

The epoch's last state `z` reads each fall, so the queue that `anc` holds only lowers the read.

A riser may be pending, so a key of a later core of the call is covered. -/
theorem pinEndFall_le_falls {g z' y : ForkedBeaconState preset}
    {z anc : BeaconState preset fork} {windowEnd : Epoch} (pq : .pq ≤ fork)
    (genesis : Genesis config checks g) (history : Run config checks g ⟨fork, z⟩)
    -- The slot that ends the epoch leads to `z'`, and a run inside the next epoch to `y`.
    (ok : advanceSlotAcross config checks ⟨fork, z⟩ = .ok z') (rest : Run config checks z' y)
    (same : getCurrentEpoch y.state = getCurrentEpoch z'.state)
    (next : (getCurrentEpoch z'.state).toNat = (getCurrentEpoch z).toNat + 1)
    (within : z.RegistryWithinLimit) (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    {keys : Finset ValidatorIndex}
    (active : ∀ v ∈ keys, pinUpcomingAt z windowEnd v.toNat = true)
    (clean : ∀ v ∈ keys, ((y.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false) :
    ∑ v ∈ keys, (balanceAt z v.toNat - effectiveAt y v.toNat) ≤
      (pinEndGainLoss config z anc windowEnd).falls := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have notEarly : ¬ fork < .pq := Nat.not_lt.mpr pq
  have edge := Run.nil.snoc (Step.slot ok)
  have growsZ' := registryGrows_of_chainSteps edge.chainSteps
  have withinZ : z.RegistryWithinLimit := within
  have noWrap : (getCurrentEpoch z).toNat + 1 < 2 ^ 64 := by
    have := (getCurrentEpoch z'.state).toNat_lt; omega
  -- The pin's orbit factor covers the epoch end's scaling of every previous-orbit member.
  obtain ⟨sc, scEq⟩ : ∃ sc : ValidatorIndex → ℕ, ∀ v, sc v = pinOrbitScaleAt z v.toNat :=
    ⟨_, fun _ => rfl⟩
  have scFit : ∀ set, getAttestingSet z pq (getPreviousEpoch z) = .ok set → ∀ i ∈ set.orbit.data,
      set.orbitCandidateCount.toNat ≤ max 1 (sc i) * set.orbit.data.size := by
    intro set read i member
    rw [scEq, Nat.max_eq_right (one_le_pinOrbitScaleAt z _)]
    have positive : 0 < set.orbit.data.size := Array.size_pos_of_mem member
    have factor : (set.orbitCandidateCount.toNat + set.orbit.data.size - 1) /
        set.orbit.data.size ≤ pinOrbitScaleAt z i.toNat := by
      unfold pinOrbitScaleAt
      rw [dite_eq_left pq]
      simp only [read, UInt64.ofNat_toNat, Array.contains_iff_mem.mpr member, ↓reduceIte]
      exact Nat.le_max_right _ _
    exact (le_ceil_mul positive).trans (Nat.mul_le_mul_right _ factor)
  unfold pinEndGainLoss reserveGainLoss
  extract_lets epoch inc slots p positions validator effective actual cap capMax current before
    recent slashed baseTotal base seatReward seats sync depositChurn credit penalty syncProposer
    proposerCredit whistleblower depositCredit due dueStake proposers depositRecipients recipients
    nP debited transfers depositGain slashBack syncP blockDeposits creditedP creditMax joining
    crossing headroom keptRise gain partials fall syncPMax whistleblowerP maskBudget falls' loss
  show _ ≤ falls'
  have fallsEq : falls' = ∑ i ∈ positions with pinUpcomingAt z windowEnd i = true, fall i := rfl
  have syncZero : ∀ i, syncP i = 0 := by
    intro i
    simp only [syncP, sync, seats, notEarly, and_false, ↓reduceDIte, Nat.zero_mul, Nat.mul_zero]
  -- Each riser falls over the end by at most its fall, read at `z`.
  have each : ∀ v ∈ keys, balanceAt z v.toNat - effectiveAt y v.toNat ≤ fall v.toNat := by
    intro v key
    obtain ⟨ep, low, -, activeZ⟩ := pinUpcomingAt_active noWrap (active v key)
    obtain ⟨old, found, isActive⟩ := isActiveAt_eq_true_iff.mp activeZ
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at isActive
    have exits : getCurrentEpoch z < old.exitEpoch := UInt64.lt_of_le_of_lt low isActive.2
    -- From PQ every validator keeps within its own cap, exited or not (pq-orbit-swarm task 398).
    have capped := effectiveWithinThreshold history genesis caps pq old
      (Array.mem_of_getElem? found)
    have unslashed := PinDrift.Internal.unslashed_of_run (edge.append rest) found
      fun w read => by simpa [read] using clean v key
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    have effY : effectiveAt y v.toNat = effectiveAt z' v.toNat :=
      rest.effectiveKept_of_same_epoch same v.toNat (Nat.lt_of_lt_of_le inside growsZ')
    have effZ : balanceAt z v.toNat = old.effectiveBalance.toNat := by
      simp only [balanceAt, found, Option.map_some, Option.getD_some]
    have cross := effectiveFall_at_crossing_of_pq genesis history ok pq withinZ next bands
      withdrawDelay delays window.seedRoom (scale := sc) scFit found exits unslashed capped
      (penalty v.toNat)
    dsimp only at cross
    have penLe := cross (by
      simp only [penalty, reservePenalty, altair, notEarly, and_false, ↓reduceIte, ↓reduceDIte,
        Nat.zero_mul, Nat.mul_zero, Nat.add_zero, UInt64.ofNat_toNat, scEq,
        Nat.max_eq_right (one_le_pinOrbitScaleAt z _), balanceAt, found, Option.map_some,
        Option.getD_some]
      exact le_refl _)
    have lowLe : min (actual v.toNat - syncP v.toNat) (effective v.toNat) -
        (partials v.toNat + penalty v.toNat) ≤
          actualBalanceAt ⟨fork, z⟩ v.toNat - penalty v.toNat := by
      have : actual v.toNat = actualBalanceAt ⟨fork, z⟩ v.toNat := rfl
      omega
    have gap := gap_anti (E := old.effectiveBalance.toNat) (band := preset.downwardBand)
      (inc := inc) lowLe
    have fallEq : fall v.toNat = (if effective v.toNat ≤ min (actual v.toNat - syncP v.toNat)
        (effective v.toNat) - (partials v.toNat + penalty v.toNat) + preset.downwardBand then 0
        else effective v.toNat - ((min (actual v.toNat - syncP v.toNat) (effective v.toNat) -
          (partials v.toNat + penalty v.toNat)) - (min (actual v.toNat - syncP v.toNat)
            (effective v.toNat) - (partials v.toNat + penalty v.toNat)) % inc)) := rfl
    have effV : effective v.toNat = old.effectiveBalance.toNat := effZ
    have incEq : inc = preset.EFFECTIVE_BALANCE_INCREMENT.toNat := rfl
    rw [incEq] at gap fallEq
    rw [effV] at gap
    rw [fallEq, effV, effY, effZ]
    omega
  rw [fallsEq]
  refine (Finset.sum_le_sum each).trans (voters_sum_le fall
    (positions := positions.filter fun i => pinUpcomingAt z windowEnd i = true) fun v key => ?_)
  obtain ⟨_, -, -, activeZ⟩ := pinUpcomingAt_active noWrap (active v key)
  obtain ⟨_, found, -⟩ := isActiveAt_eq_true_iff.mp activeZ
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1, active v key⟩

/-! ## The ends of one branch -/

/-- One part of the pin-only end reserve at a slot step that ends an epoch; other steps add `0`. -/
def stepEndPart (config : Config) (anc : BeaconState preset fork) (windowEnd : Epoch)
    (part : ReserveParts → ℕ) : {x y : ForkedBeaconState preset} → Step config checks x y → ℕ
  | before, after, .slot _ =>
    if same : before.fork = fork then
      if getCurrentEpoch before.state < getCurrentEpoch after.state then
        part (pinEndGainLoss config (cast (congrArg (BeaconState preset) same) before.state) anc
          windowEnd)
      else 0
    else 0
  | _, _, .block .. => 0

/-- One part of the pin-only end reserve, summed over the epoch ends that a run crosses. -/
def runEndPart (config : Config) (anc : BeaconState preset fork) (windowEnd : Epoch)
    (part : ReserveParts → ℕ) : {x y : ForkedBeaconState preset} → Run config checks x y → ℕ
  | _, _, .nil => 0
  | _, _, .snoc pre step => runEndPart config anc windowEnd part pre +
      stepEndPart config anc windowEnd part step

/-- A reserve's kept rise is within its gain, and its falls within its loss. -/
theorem keptRise_le_gain (config : Config) (state anc : BeaconState preset fork)
    (windowEnd : Epoch) :
    (pinEndGainLoss config state anc windowEnd).keptRise ≤
        (pinEndGainLoss config state anc windowEnd).gain ∧
      (pinEndGainLoss config state anc windowEnd).falls ≤
        (pinEndGainLoss config state anc windowEnd).loss := by
  unfold pinEndGainLoss reserveGainLoss
  dsimp only
  omega

/-- A branch's weighted end reserves hold its kept rises and its falls at the branch's weights.

Branch A weighs them `2` and `4`, branch B `3` and `2`. -/
theorem runEndPart_le_pinEndReserve (config : Config) (fin : BeaconState preset fork)
    (lastEpoch : ℕ) (windowEnd : Epoch) {x y : ForkedBeaconState preset}
    (run : Run config checks x y) :
    2 * runEndPart config fin windowEnd (·.keptRise) run +
        4 * runEndPart config fin windowEnd (·.falls) run ≤
      run.pinEndReserve config fin true lastEpoch windowEnd ∧
    3 * runEndPart config fin windowEnd (·.keptRise) run +
        2 * runEndPart config fin windowEnd (·.falls) run ≤
      run.pinEndReserve config fin false lastEpoch windowEnd := by
  induction run with
  | nil => simp [runEndPart, Run.pinEndReserve]
  | @snoc middle last pre step ih =>
    simp only [runEndPart, Run.pinEndReserve]
    have one : 2 * stepEndPart config fin windowEnd (·.keptRise) step +
          4 * stepEndPart config fin windowEnd (·.falls) step ≤
        step.pinEndReserve config fin true lastEpoch windowEnd ∧
      3 * stepEndPart config fin windowEnd (·.keptRise) step +
          2 * stepEndPart config fin windowEnd (·.falls) step ≤
        step.pinEndReserve config fin false lastEpoch windowEnd := by
      cases step with
      | block => simp [stepEndPart, Step.pinEndReserve]
      | slot ok =>
        simp only [stepEndPart, Step.pinEndReserve]
        split
        · split
          · rename_i same _
            have parts := keptRise_le_gain config
              (cast (congrArg (BeaconState preset) same) middle.state) fin windowEnd
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨by omega, by omega⟩
          · simp
        · simp
    omega

/-- The only fork at or after PQ is PQ. -/
theorem eq_pq_of_le {f : Fork} (pq : .pq ≤ f) : f = .pq := by
  cases f <;> first | rfl | exact absurd pq (by decide)

/-- From PQ, a run inside one epoch keeps each effective balance, at every index. -/
theorem effectiveAt_of_same_epoch {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (pq : .pq ≤ x.fork) (same : getCurrentEpoch y.state = getCurrentEpoch x.state) (i : ℕ) :
    effectiveAt y i = effectiveAt x i := by
  by_cases inside : i < x.state.validators.data.size
  · exact tail.effectiveKept_of_same_epoch same i inside
  · have size := size_of_same_epoch tail pq same
    simp only [effectiveAt, Array.getElem?_eq_none (show x.state.validators.data.size ≤ i by omega),
      Array.getElem?_eq_none (show y.state.validators.data.size ≤ i by omega), Option.map_none,
      Option.getD_none]

/-- A slot that crosses an epoch lands on the first slot of the next epoch. -/
private theorem crossing_slot {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y)
    (cross : getCurrentEpoch x.state < getCurrentEpoch y.state) :
    preset.SLOTS_PER_EPOCH.toNat ∣ y.state.slot.toNat := by
  have moved := (advanceSlotAcross_cases ok).1
  have more := UInt64.lt_iff_toNat_lt.mp cross
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, moved, Nat.succ_div] at more
  by_contra outside
  rw [moved] at outside
  simp [outside] at more

-- The binder `capsAligned` stays, unused, so that the statement and its callers keep their form.
set_option linter.unusedVariables false in
/-- From PQ, a branch's keys rise and fall over its epoch ends by at most its kept rises and falls.

The keys of `V` and `C` are risers at each end, and those of `C` are unslashed at the last state.

The branch's first epoch starts at `b`, right after its epoch transition. -/
theorem branch_ends {g : ForkedBeaconState preset} {b split last anc : BeaconState preset fork}
    {windowEnd : Epoch} (pq : .pq ≤ fork) (genesis : Genesis config checks g)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    -- The preset's caps are whole numbers of increments, so a live validator keeps its own cap.
    (capsAligned : MaxEffectiveBalancesAligned preset)
    (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (toB : Run config checks g ⟨fork, b⟩) (toSplit : Run config checks ⟨fork, b⟩ ⟨fork, split⟩)
    (hysteresis : Hysteresis b)
    (startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat)
    (splitEpoch : getCurrentEpoch split = getCurrentEpoch b)
    (fixed : windowEnd ≤ activityFixedEpoch b)
    (full : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    -- Each state of the branch before its last epoch has its registry within the limit.
    (within : ∀ z, Run config checks ⟨fork, split⟩ ⟨fork, z⟩ →
      getCurrentEpoch z < getCurrentEpoch last → z.RegistryWithinLimit)
    (V C : Finset ValidatorIndex)
    (risers : ∀ z, Run config checks ⟨fork, split⟩ ⟨fork, z⟩ →
      getCurrentEpoch z < getCurrentEpoch last →
        ∀ v ∈ V ∪ C, pinUpcomingAt z windowEnd v.toNat = true)
    (clean : ∀ v ∈ C, (slashedFlagAt last v.toNat).getD false = false) :
    ∑ v ∈ V, (balanceAt last v.toNat - balanceAt split v.toNat) ≤
        runEndPart config anc windowEnd (·.keptRise) full ∧
      ∑ v ∈ C, (balanceAt split v.toNat - balanceAt last v.toNat) ≤
        runEndPart config anc windowEnd (·.falls) full := by
  obtain rfl : fork = .pq := eq_pq_of_le pq
  -- Walk the branch, keeping the first state of the current epoch.
  suffices main : ∀ {y : ForkedBeaconState preset} (run : Run config checks ⟨.pq, split⟩ y)
      (rest : Run config checks y ⟨.pq, last⟩),
      ∃ st : BeaconState preset .pq, Nonempty (Run config checks g ⟨.pq, st⟩) ∧
        Nonempty (Run config checks ⟨.pq, st⟩ y) ∧ Hysteresis st ∧
        st.slot.toNat = (getCurrentEpoch st).toNat * preset.SLOTS_PER_EPOCH.toNat ∧
        getCurrentEpoch y.state = getCurrentEpoch st ∧ windowEnd ≤ activityFixedEpoch st ∧
        ∑ v ∈ V, (effectiveAt y v.toNat - balanceAt split v.toNat) ≤
          runEndPart config anc windowEnd (·.keptRise) run ∧
        ∑ v ∈ C, (balanceAt split v.toNat - effectiveAt y v.toNat) ≤
          runEndPart config anc windowEnd (·.falls) run by
    obtain ⟨-, -, -, -, -, -, -, rise, fall⟩ := main full .nil
    exact ⟨rise, fall⟩
  intro y run
  induction run with
  | nil =>
    intro _
    refine ⟨b, ⟨toB⟩, ⟨toSplit⟩, hysteresis, startSlot, splitEpoch, fixed, ?_, ?_⟩ <;>
      simp [runEndPart, effectiveAt, balanceAt]
  | @snoc middle after pre step ih =>
    intro rest
    obtain ⟨st, ⟨toSt⟩, ⟨fromSt⟩, banded, slotSt, epochM, fixedSt, rise, fall⟩ :=
      ih ((Run.nil.snoc step).append rest)
    have middlePq : middle.fork = .pq := eq_pq_of_le (fork_le_of_chainSteps pre.chainSteps)
    have afterPq : after.fork = .pq :=
      eq_pq_of_le (fork_le_of_chainSteps (pre.snoc step).chainSteps)
    obtain ⟨mf, ms⟩ := middle
    obtain ⟨af, as⟩ := after
    dsimp only at middlePq afterPq
    subst middlePq
    subst afterPq
    have lastLe := currentEpoch_le_of_chainSteps rest.chainSteps
    have stepLe := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    have stepSucc := step.chainStep.epoch_le_succ
    by_cases cross : getCurrentEpoch ms < getCurrentEpoch as
    swap
    · -- Inside the epoch nothing moves and no end is crossed.
      have sameE : getCurrentEpoch as = getCurrentEpoch ms :=
        UInt64.le_antisymm (UInt64.not_lt.mp cross) (UInt64.le_iff_toNat_le.mpr stepLe)
      have effEq := effectiveAt_of_same_epoch (Run.nil.snoc step) (Nat.le_refl _) sameE
      have zero : ∀ part : ReserveParts → ℕ, stepEndPart config anc windowEnd part step = 0 := by
        intro part
        cases step <;> simp [stepEndPart, cross]
      refine ⟨st, ⟨toSt⟩, ⟨fromSt.snoc step⟩, banded, slotSt, sameE.trans epochM, fixedSt, ?_, ?_⟩
      · simpa only [runEndPart, zero, Nat.add_zero, effEq] using rise
      · simpa only [runEndPart, zero, Nat.add_zero, effEq] using fall
    -- The step ends the epoch of `ms`.
    obtain ⟨ok, rfl⟩ := step.eq_slot_of_crossing cross
    have crossNat := UInt64.lt_iff_toNat_lt.mp cross
    have nextNat : (getCurrentEpoch as).toNat = (getCurrentEpoch st).toNat + 1 := by
      have h1 : (getCurrentEpoch as).toNat ≤ (getCurrentEpoch ms).toNat + 1 := stepSucc
      have h2 : (getCurrentEpoch ms).toNat < (getCurrentEpoch as).toNat := crossNat
      have h3 : (getCurrentEpoch ms).toNat = (getCurrentEpoch st).toNat := congrArg _ epochM
      omega
    have before : getCurrentEpoch ms < getCurrentEpoch last :=
      UInt64.lt_of_lt_of_le cross lastLe
    have withinZ := within ms pre before
    have riseKeys := risers ms pre before
    have noWrap : (getCurrentEpoch ms).toNat + 1 < 2 ^ 64 := by
      have := (getCurrentEpoch as).toNat_lt; omega
    -- The blocks of the epoch so far fit its slots.
    have counted : fromSt.blockCount ≤
        ms.slot.toNat - (getCurrentEpoch ms).toNat * preset.SLOTS_PER_EPOCH.toNat + 1 := by
      have blocks := fromSt.blocks_le_slots (a := st.slot.toNat) (b := ms.slot.toNat) le_rfl le_rfl
      rw [slotSt, ← epochM] at blocks
      exact blocks
    -- The rise at this end.
    have endRise := pinEndRise_le_keptRise (anc := anc) (windowEnd := windowEnd) (Nat.le_refl _)
      genesis toSt
      fromSt (fromSt.snoc (.slot ok)) withinZ bands withdrawDelay caps window delays banded epochM
      nextNat counted fixedSt (V.image UInt64.toNat)
    have riseV : ∑ v ∈ V, (effectiveAt ⟨.pq, as⟩ v.toNat - balanceAt ms v.toNat) ≤
        (pinEndGainLoss config ms anc windowEnd).keptRise := by
      refine (voters_sum_le (fun i => effectiveAt ⟨.pq, as⟩ i - balanceAt ms i)
        (positions := (Finset.range ms.validators.data.size).filter
          fun i => pinUpcomingAt ms windowEnd i = true ∧ i ∈ V.image UInt64.toNat)
        fun v key => ?_).trans endRise
      have up := riseKeys v (Finset.mem_union_left _ key)
      obtain ⟨_, -, -, activeZ⟩ := pinUpcomingAt_active noWrap up
      obtain ⟨_, found, -⟩ := isActiveAt_eq_true_iff.mp activeZ
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1,
        up, Finset.mem_image_of_mem _ key⟩
    -- The fall at this end.
    have cleanAs : ∀ v ∈ C,
        ((as.validators.data[v.toNat]?).map (·.slashed)).getD false = false := by
      intro v key
      cases found : as.validators.data[v.toNat]? with
      | none => rfl
      | some a =>
        have flat := PinDrift.Internal.unslashed_of_run rest found fun w read => by
          have := clean v key
          simpa [slashedFlagAt, read] using this
        simp [flat]
    have fallC := pinEndFall_le_falls (anc := anc) (windowEnd := windowEnd) (Nat.le_refl _) genesis
      (toSt.append fromSt) ok .nil rfl (by rw [nextNat, epochM]) withinZ bands
          withdrawDelay
      caps
      window delays (keys := C) (fun v key => riseKeys v (Finset.mem_union_right _ key)) cleanAs
    have endEq : ∀ part : ReserveParts → ℕ,
        stepEndPart config anc windowEnd part (Step.slot ok) =
          part (pinEndGainLoss config ms anc windowEnd) := by
      intro part
      simp [stepEndPart, cross]
    -- The next epoch starts at `as`, right after the transition.
    have divides := crossing_slot ok cross
    have first : as.slot % preset.SLOTS_PER_EPOCH = 0 :=
      UInt64.toNat_inj.mp (by rw [UInt64.toNat_mod, Nat.mod_eq_zero_of_dvd divides]; rfl)
    -- The slot starts at PQ, so it crosses no upgrade and leaves no cap gap.
    have bandedAs := (hysteresis_of_run_slot genesis bands caps activation (toSt.append fromSt) ok
      first fun early => (Nat.lt_irrefl _ early).elim).hysteresis
        fun _ gap => (Nat.lt_irrefl _ gap.1).elim
    refine ⟨as, ⟨(toSt.append fromSt).snoc (.slot ok)⟩, ⟨.nil⟩, bandedAs, ?_, rfl,
      UInt64.le_trans fixedSt (activityFixedEpoch_mono (UInt64.le_iff_toNat_le.mpr (by omega))),
      ?_, ?_⟩
    · rw [getCurrentEpoch_toNat, Nat.div_mul_cancel divides]
    · have each : ∀ v ∈ V, effectiveAt ⟨.pq, as⟩ v.toNat - balanceAt split v.toNat ≤
          (effectiveAt ⟨.pq, ms⟩ v.toNat - balanceAt split v.toNat) +
            (effectiveAt ⟨.pq, as⟩ v.toNat - balanceAt ms v.toNat) := by
        intro v _
        have : effectiveAt ⟨.pq, ms⟩ v.toNat = balanceAt ms v.toNat := rfl
        omega
      have sum := (Finset.sum_le_sum each).trans_eq Finset.sum_add_distrib
      simp only [runEndPart, endEq]
      omega
    · have each : ∀ v ∈ C, balanceAt split v.toNat - effectiveAt ⟨.pq, as⟩ v.toNat ≤
          (balanceAt split v.toNat - effectiveAt ⟨.pq, ms⟩ v.toNat) +
            (balanceAt ms v.toNat - effectiveAt ⟨.pq, as⟩ v.toNat) := by
        intro v _
        have : effectiveAt ⟨.pq, ms⟩ v.toNat = balanceAt ms v.toNat := rfl
        omega
      have sum := (Finset.sum_le_sum each).trans_eq Finset.sum_add_distrib
      simp only [runEndPart, endEq]
      omega

/-! ## Facts the producer reads at the branches -/

/-- With two slots an epoch, a state's epoch is at most half the largest slot. -/
theorem epoch_twice_lt (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (state : BeaconState preset fork) : 2 * (getCurrentEpoch state).toNat < 2 ^ 64 := by
  rw [getCurrentEpoch_toNat]
  have := state.slot.toNat_lt
  have := Nat.div_mul_le_self state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  have := Nat.mul_le_mul_left (state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat) twoSlots
  omega

/-- A key active at an epoch from the state's on, up to the window's end, is a riser of the pin. -/
theorem pinUpcomingAt_of_active_between {state : BeaconState preset fork} {windowEnd ep : Epoch}
    {i : ℕ} (active : isActiveAt state ep i = true) (low : getCurrentEpoch state ≤ ep)
    (high : ep ≤ windowEnd) (reach : (getCurrentEpoch state).toNat + 1 ≤ windowEnd.toNat) :
    pinUpcomingAt state windowEnd i = true := by
  have nextNat : (getCurrentEpoch state + 1).toNat = (getCurrentEpoch state).toNat + 1 := by
    have := windowEnd.toNat_lt
    rw [UInt64.toNat_add, UInt64.toNat_one]
    omega
  rcases UInt64.lt_or_eq_of_le low with later | now
  · obtain ⟨v, found, live⟩ := isActiveAt_eq_true_iff.mp active
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
    unfold pinUpcomingAt
    refine Bool.or_eq_true_iff.mpr (.inr ?_)
    simp only [found, Option.any_some, Bool.and_eq_true, decide_eq_true_eq]
    simp only [UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt] at *
    rw [nextNat]
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  · subst now
    exact pinUpcomingAt_of_isActiveAt_current active
      (by rw [UInt64.le_iff_toNat_le, nextNat]; exact reach)

/-- From PQ, a member of a core of a state with well-formed sets is active at the core's epoch. -/
theorem active_of_coreSetAt (pq : .pq ≤ fork) {state : BeaconState preset fork}
    (wf : AttestingSetsWellFormed state) {ep : Epoch} {v : ValidatorIndex}
    (member : v ∈ coreSetAt state pq ep) : isActiveAt state ep v.toNat = true := by
  unfold coreSetAt at member
  split at member
  · rename_i set read
    have inMembers : v ∈ set.members :=
      (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_append_left _ (List.mem_toFinset.mp member))
    have inside := wf.inRange pq _ set read v inMembers
    obtain ⟨w, found⟩ : ∃ w, state.validators.data[v.toNat]? = some w :=
      ⟨_, Array.getElem?_eq_getElem inside⟩
    exact isActiveAt_eq_true_iff.mpr ⟨w, found, wf.active pq _ set read v inMembers w found⟩
  · simp at member

/-- Upgrades that cross into PQ run at the first slot of the PQ fork epoch.

This is the private `processUpgrades_epoch_of_crossing` of `QuorumDrift.lean`, restated here. -/
private theorem upgrades_epoch_of_crossing {forked after : ForkedBeaconState preset}
    (computed : processUpgrades config checks forked = .ok after) (early : forked.fork < .pq)
    (late : .pq ≤ after.fork) :
    computeEpochAtSlot preset forked.state.slot = config.PQ_FORK_EPOCH := by
  obtain ⟨-, crossed⟩ := processUpgrades_induction_due
    (property := fun s => s.state.slot = forked.state.slot ∧
      (s.fork < .pq ∨ computeEpochAtSlot preset forked.state.slot = config.PQ_FORK_EPOCH))
    (fun {pre post} due ⟨slot, held⟩ stepOk => by
      refine ⟨(upgradeFrame_upgradeNext stepOk).slot.trans slot, ?_⟩
      by_cases below : post.val.fork < .pq
      · exact .inl below
      · -- An upgrade that reaches PQ starts at Heze, whose next fork is PQ.
        right
        have reached := upgradeNext_fork stepOk
        have start := fork_lt_pq_of_upgradeNext stepOk
        obtain ⟨fork, state⟩ := pre
        dsimp only at slot reached start
        cases fork <;> simp only [Config.nextFork, Option.map_some, Option.map_none,
          Option.some.injEq, reduceCtorEq] at reached <;>
          first
            | exact absurd (reached ▸ (by decide : _ < Fork.pq)) below
            | (simp only [upgradeDue, Config.nextFork, Option.any_some, Bool.and_eq_true,
                beq_iff_eq] at due
               rw [← slot]
               exact due.2))
    ⟨rfl, .inl early⟩ computed
  rcases crossed with below | epoch
  · exact absurd late (Nat.not_le_of_lt below)
  · exact epoch

/-- From PQ after its fork epoch, a run from genesis passes the first state of its last epoch.

That state is right after the epoch transition, so the bands of hysteresis hold there. -/
theorem boundary_of_run {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (bands : preset.IncrementWithinUpwardBand) (caps : CapOrder preset)
    (activation : ActivationWithinMaxEffective preset) :
    ∀ {x : ForkedBeaconState preset}, Run config checks g x → .pq ≤ x.fork →
      config.PQ_FORK_EPOCH < getCurrentEpoch x.state →
      ∃ b : BeaconState preset x.fork, b.slot % preset.SLOTS_PER_EPOCH = 0 ∧
        getCurrentEpoch b = getCurrentEpoch x.state ∧ Hysteresis b ∧
        Nonempty (Run config checks g ⟨x.fork, b⟩) ∧
          Nonempty (Run config checks ⟨x.fork, b⟩ x) := by
  intro x run
  induction run with
  | nil =>
    intro pq _
    exact absurd (Nat.lt_of_lt_of_le genesis.before (Nat.le_trans (by decide) pq)) (Nat.lt_irrefl _)
  | @snoc middle last pre step ih =>
    intro pq settled
    cases step with
    | slot ok =>
      by_cases first : last.state.slot % preset.SLOTS_PER_EPOCH = 0
      · -- A slot that crosses into PQ ends at the upgrade epoch, which `settled` excludes.
        have noCross : ¬ (middle.fork < .pq ∧ .pq ≤ last.fork) := fun ⟨early, late⟩ => by
          obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp ok
          have epoch := upgrades_epoch_of_crossing upgraded early late
          simp only [getCurrentEpoch, processUpgrades_slot upgraded] at settled
          exact absurd (epoch ▸ settled) (UInt64.lt_irrefl _)
        refine ⟨last.state, first, rfl,
          (hysteresis_of_run_slot genesis bands caps activation pre ok first
            fun early late => (noCross ⟨early, late⟩).elim).hysteresis
              fun _ gap => noCross ⟨gap.1, gap.2.1⟩,
          ⟨pre.snoc (.slot ok)⟩, ⟨.nil⟩⟩
      · have next := (advanceSlotAcross_cases ok).1
        have notFirst : ¬ preset.SLOTS_PER_EPOCH.toNat ∣ middle.state.slot.toNat + 1 := by
          rw [Nat.dvd_iff_mod_eq_zero, ← next]
          intro zero
          exact first (UInt64.toNat_inj.mp (by rw [UInt64.toNat_mod, zero, UInt64.toNat_zero]))
        have same : getCurrentEpoch last.state = getCurrentEpoch middle.state := by
          apply UInt64.toNat_inj.mp
          rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, next, Nat.succ_div]
          simp [notFirst]
        obtain ⟨_, _, -, kept⟩ := advanceSlotAcross_of_same_epoch ok same
        have keptFork : last.fork = middle.fork := by rw [kept]
        obtain ⟨b, slotB, epoch, banded, toB, ⟨rest⟩⟩ :=
          ih (keptFork ▸ pq) (same ▸ settled)
        have extended := rest.snoc (.slot ok)
        have epochLast := epoch.trans same.symm
        subst kept
        exact ⟨b, slotB, epochLast, banded, toB, ⟨extended⟩⟩
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have kept := processBlock_slot blockRun.processedOk
      obtain ⟨b, slotB, epoch, banded, toB, ⟨rest⟩⟩ :=
        ih pq (by simpa only [getCurrentEpoch, kept] using settled)
      exact ⟨b, slotB, epoch.trans (by simp only [getCurrentEpoch, kept]), banded, toB,
        ⟨rest.snoc (.block engine signed due ok)⟩⟩

/-! ## The drift, key by key -/

/-- A sum over a set is the sum over a larger set of each key's bit times its term. -/
theorem sum_bit {ν : Type} [DecidableEq ν] {U X : Finset ν} (sub : X ⊆ U) (f : ν → ℤ) :
    ∑ v ∈ U, bit (decide (v ∈ X)) * f v = ∑ v ∈ X, f v := by
  simp only [bit, decide_eq_true_eq, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr sub]

/-- **The drift of `PinBranchDriftWithin` without its allowance is a sum of one term per key.**

Each key's term is its branch-B weight times its change at the counted state.

It adds its branch-A weight times its change at the call's state, both against its price `p`. -/
theorem drift_eq_sum_keys {ν : Type} [DecidableEq ν] {U V O Cc Pp Pc Pn : Finset ν}
    (hV : V ⊆ U) (hO : O ⊆ U) (hC : Cc ⊆ U) (hP : Pp ⊆ U) (hc : Pc ⊆ U) (hN : Pn ⊆ U)
    (p bP bQ : ν → ℕ) :
    ((3 * stake bQ O + 3 * stake bP V + 2 * stake p Cc + stake p Pc +
        (3 * stake p (Pp \ Pc) + 2 * stake p (Pc \ Pn) + stake p (Pn \ Pc)) : ℕ) : ℤ) -
      ((2 * stake bQ Cc + stake bP Pc + 3 * stake p O + 3 * stake p V +
        (3 * stake bP (Pp \ Pc) + 2 * stake bP (Pc \ Pn) + stake bP (Pn \ Pc)) : ℕ) : ℤ) =
    ∑ v ∈ U, (weightB (decide (v ∈ O)) (decide (v ∈ Cc)) * ((bQ v : ℤ) - p v) +
      weightA (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn)) (decide (v ∈ V)) *
        ((bP v : ℤ) - p v)) := by
  have sPc : Pp \ Pc ⊆ U := Finset.sdiff_subset.trans hP
  have sCn : Pc \ Pn ⊆ U := Finset.sdiff_subset.trans hc
  have sNc : Pn \ Pc ⊆ U := Finset.sdiff_subset.trans hN
  simp only [stake]
  push_cast
  rw [← sum_bit hO, ← sum_bit hV, ← sum_bit hC, ← sum_bit hc, ← sum_bit sPc, ← sum_bit sCn,
    ← sum_bit sNc, ← sum_bit hO (fun v => (p v : ℤ)), ← sum_bit hV (fun v => (p v : ℤ)),
    ← sum_bit hC (fun v => (bQ v : ℤ)), ← sum_bit hc (fun v => (bP v : ℤ)),
    ← sum_bit sPc (fun v => (bP v : ℤ)), ← sum_bit sCn (fun v => (bP v : ℤ)),
    ← sum_bit sNc (fun v => (bP v : ℤ))]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [weightA, weightB, bit, Finset.mem_sdiff]
  by_cases a : v ∈ O <;> by_cases b : v ∈ V <;> by_cases c : v ∈ Cc <;> by_cases d : v ∈ Pp <;>
    by_cases f : v ∈ Pc <;> by_cases h : v ∈ Pn <;> simp [a, b, c, d, f, h] <;> ring

/-- Summed over the keys, each key's term is at most the weighted rises, falls and uplift.

A voter is in the call's current core, and a key with an uplift is outside its next core. -/
theorem keys_sum_le {ν : Type} [DecidableEq ν] {U V O Cc Pp Pc Pn : Finset ν}
    (hV : V ⊆ U) (hO : O ⊆ U) (hC : Cc ⊆ U) (hP : Pp ⊆ U) (hc : Pc ⊆ U) (hN : Pn ⊆ U)
    (voterCur : V ⊆ Pc) (s u bP bQ : ν → ℕ) (upliftNext : ∀ v ∈ U, 0 < u v → v ∉ Pn) :
    ∑ v ∈ U, (weightB (decide (v ∈ O)) (decide (v ∈ Cc)) * ((bQ v : ℤ) - (s v + u v)) +
      weightA (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn)) (decide (v ∈ V)) *
        ((bP v : ℤ) - (s v + u v))) ≤
    ((2 * ∑ v ∈ V, (bP v - s v) + 4 * ∑ v ∈ Pp ∪ Pc ∪ Pn, (s v - bP v) +
      3 * ∑ v ∈ O, (bQ v - s v) + 2 * ∑ v ∈ Cc, (s v - bQ v) + 5 * ∑ v ∈ U, u v : ℕ) : ℤ) := by
  have hAll : Pp ∪ Pc ∪ Pn ⊆ U := Finset.union_subset (Finset.union_subset hP hc) hN
  refine (Finset.sum_le_sum fun v member => key_le (decide (v ∈ Pp)) (decide (v ∈ Pc))
    (decide (v ∈ Pn)) (decide (v ∈ V)) (decide (v ∈ O)) (decide (v ∈ Cc)) (decide (0 < u v))
    (bP v) (bQ v) (s v) (u v) (by simpa using fun voter => voterCur voter)
    (by simpa using upliftNext v member) (by simp)).trans (le_of_eq ?_)
  have union : ∀ v, (decide (v ∈ Pp) || decide (v ∈ Pc) || decide (v ∈ Pn)) =
      decide (v ∈ Pp ∪ Pc ∪ Pn) := by
    intro v
    simp only [Finset.mem_union]
    by_cases a : v ∈ Pp <;> by_cases b : v ∈ Pc <;> by_cases c : v ∈ Pn <;> simp [a, b, c]
  simp only [union]
  push_cast
  simp only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [sum_bit hV, sum_bit hAll, sum_bit hO, sum_bit hC]

/-! ## The producer -/

/-- A pin price is at least the split's effective balance. -/
theorem balanceAt_le_pinPrice (split pulled fin : BeaconState preset fork) (v : ValidatorIndex) :
    balanceAt split v.toNat ≤ pinPrice split pulled fin v := by
  unfold pinPrice
  split
  · exact Nat.le_max_right _ _
  · exact le_rfl

/-- The cohort's joint coefficient is at least five at every depth.

It keeps this name for existing callers; the proof is `Network.five_le_pinCohortCoeff`. -/
theorem five_le_pinCohortCoeff (depth : ℕ) : 5 ≤ pinCohortCoeff depth :=
  Network.five_le_pinCohortCoeff depth

/-- The drift is at most the branches' weighted rises and falls and the uplift charge.

`drift_eq_sum_keys` splits it per key, and `key_le` bounds each key. -/
theorem drift_le_of_ends {U V O Cc Pp Pc Pn : Finset ValidatorIndex}
    (hV : V ⊆ U) (hO : O ⊆ U) (hC : Cc ⊆ U) (hP : Pp ⊆ U) (hc : Pc ⊆ U) (hN : Pn ⊆ U)
    (voterCur : V ⊆ Pc) (s p bP bQ : ValidatorIndex → ℕ) (above : ∀ v, s v ≤ p v)
    (upliftNext : ∀ v ∈ U, s v < p v → v ∉ Pn) {kA fA kB fB X : ℕ}
    (hX : ∑ v ∈ V, (bP v - s v) ≤ kA) (hY : ∑ v ∈ Pp ∪ Pc ∪ Pn, (s v - bP v) ≤ fA)
    (hZ : ∑ v ∈ O, (bQ v - s v) ≤ kB) (hT : ∑ v ∈ Cc, (s v - bQ v) ≤ fB)
    (hU : 5 * ∑ v ∈ U, (p v - s v) ≤ X) :
    3 * stake bQ O + 3 * stake bP V + 2 * stake p Cc + stake p Pc +
        (3 * stake p (Pp \ Pc) + 2 * stake p (Pc \ Pn) + stake p (Pn \ Pc)) ≤
      2 * stake bQ Cc + stake bP Pc + 3 * stake p O + 3 * stake p V +
        (3 * stake bP (Pp \ Pc) + 2 * stake bP (Pc \ Pn) + stake bP (Pn \ Pc)) +
        (2 * kA + 4 * fA + 3 * kB + 2 * fB + X) := by
  have identity := drift_eq_sum_keys hV hO hC hP hc hN p bP bQ
  have keys := keys_sum_le hV hO hC hP hc hN voterCur s (fun v => p v - s v) bP bQ
    fun v member positive => upliftNext v member (by omega)
  have same : ∑ v ∈ U, (weightB (decide (v ∈ O)) (decide (v ∈ Cc)) * ((bQ v : ℤ) - p v) +
      weightA (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn)) (decide (v ∈ V)) *
        ((bP v : ℤ) - p v)) =
      ∑ v ∈ U, (weightB (decide (v ∈ O)) (decide (v ∈ Cc)) * ((bQ v : ℤ) - (s v + (p v - s v :
        ℕ))) + weightA (decide (v ∈ Pp)) (decide (v ∈ Pc)) (decide (v ∈ Pn)) (decide (v ∈ V)) *
        ((bP v : ℤ) - (s v + (p v - s v : ℕ)))) :=
    Finset.sum_congr rfl fun v _ => by
      have := above v
      rw [show ((s v : ℤ) + ((p v - s v : ℕ) : ℤ)) = p v by push_cast [Nat.cast_sub this]; ring]
  rw [same] at identity
  have bound : 2 * ∑ v ∈ V, (bP v - s v) + 4 * ∑ v ∈ Pp ∪ Pc ∪ Pn, (s v - bP v) +
      3 * ∑ v ∈ O, (bQ v - s v) + 2 * ∑ v ∈ Cc, (s v - bQ v) + 5 * ∑ v ∈ U, (p v - s v) ≤
      2 * kA + 4 * fA + 3 * kB + 2 * fB + X := by
    omega
  have total : ((3 * stake bQ O + 3 * stake bP V + 2 * stake p Cc + stake p Pc +
        (3 * stake p (Pp \ Pc) + 2 * stake p (Pc \ Pn) + stake p (Pn \ Pc)) : ℕ) : ℤ) -
      ((2 * stake bQ Cc + stake bP Pc + 3 * stake p O + 3 * stake p V +
        (3 * stake bP (Pp \ Pc) + 2 * stake bP (Pc \ Pn) + stake bP (Pn \ Pc)) : ℕ) : ℤ) ≤
      ((2 * kA + 4 * fA + 3 * kB + 2 * fB + X : ℕ) : ℤ) := by
    rw [identity]
    exact keys.trans (by exact_mod_cast bound)
  omega

section Execution

variable {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- **From PQ, the branches' drift follows from run facts** (pq-orbit-swarm task 324).

Each branch's keys move at its epoch ends by at most those ends' kept rises and falls.

`key_le` weighs each key's change, and `drift_eq_sum_keys` sums the keys back to the drift.

Every input is one of the PQ headline's.

It covers depth at most 4, which `PinBranchDriftWithin` reads; it proves nothing at depth 5. -/
theorem pinBranchDriftWithin_of_run {anchor : Store preset fork} {g : ForkedBeaconState preset}
    {horizon : Epoch} {last : ℕ} (pq : .pq ≤ fork) (genesis : Genesis config checks g)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (initial : ∀ x ∈ J, e.start x = anchor)
    (upgraded : config.PQ_FORK_EPOCH < getCurrentEpoch anchorState)
    (room : AnchorRegistryRoom preset anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    (long : 1 < preset.SLOTS_PER_EPOCH) (exitWindow : preset.SeedLookaheadAtLeastThree)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    -- The preset's caps are whole numbers of increments, so a live validator keeps its own cap.
    (capsAligned : MaxEffectiveBalancesAligned preset)
    (ringWindow : RingWindow preset) (delays : config.UpgradeDelayFits) :
    PinBranchDriftWithin (e := e) g last := by
  obtain rfl : fork = .pq := eq_pq_of_le pq
  intro pq' u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk finHeld
    finAnchor w receiver k root base counted split timeK held reach ⟨toFin⟩ ⟨fromFin⟩ toPulled
    toCounted finalized laterE near shallow cleanA cleanB voters voting
  have twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp long
    simp only [UInt64.toNat_one] at this
    omega
  have genesisBefore : g.fork < .pq := by rw [genesis.phase0]; decide
  -- The caller's store reaches the anchor, and its epoch bounds the call's.
  have forward := e.forwardReachableWith (anchorState := anchorState) (anchorBlock := anchorBlock)
    (fun a member => (initial a member) ▸ Store.ForwardReachableWith.anchor anchored) n u caller
  have pulledInside : getCurrentEpoch pulled ≤ horizon := by
    have parsed := pulledOk
    simp only [Store.getPulledUpHeadState, bind_ok_iff] at parsed
    obtain ⟨_, _, storeEpoch, epochOk, _⟩ := parsed
    rw [forward.forwardReachable.pulledUpHeadState_epoch (by omega) epochOk pulledOk]
    exact bounded u caller n storeEpoch time epochOk
  -- The anchor runs to the finalized state, so to the split.
  have toFinA : Nonempty (Run config checks ⟨.pq, anchorState⟩ ⟨.pq, fin⟩) := by
    by_cases later : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch
    · exact forward.reachable.nonempty_run_of_blockState forward.blockStatesFromParents
        (fun next member => by simp [Config.nextFork] at member) (finHeld later)
    · rw [finAnchor (UInt64.not_lt.mp later)]
      exact ⟨.nil⟩
  obtain ⟨anchorToFin⟩ := toFinA
  have anchorSplit : getCurrentEpoch anchorState ≤ getCurrentEpoch split :=
    currentEpoch_le_of_chainSteps (anchorToFin.append fromFin).chainSteps
  -- The split's epoch starts at a boundary state, right after its transition.
  obtain ⟨b, slotB, epochB, banded, ⟨toB⟩, ⟨toSplit⟩⟩ := boundary_of_run genesis bands caps
    activation (toFin.append fromFin) (Nat.le_refl _) (UInt64.lt_of_lt_of_le upgraded anchorSplit)
  have startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat := by
    have zero : b.slot.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
      rw [← UInt64.toNat_mod, slotB, UInt64.toNat_zero]
    rw [getCurrentEpoch_toNat, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero zero)]
  -- The epochs of the call, as numbers.
  have finSplit : (getCurrentEpoch fin).toNat ≤ (getCurrentEpoch split).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  have splitPulled : (getCurrentEpoch split).toNat ≤ (getCurrentEpoch pulled).toNat :=
    UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps toPulled.chainSteps)
  have pulledCounted : (getCurrentEpoch pulled).toNat ≤ (getCurrentEpoch counted).toNat :=
    UInt64.le_iff_toNat_le.mp laterE
  have smallP := epoch_twice_lt twoSlots pulled
  have splitB : getCurrentEpoch split = getCurrentEpoch b := epochB.symm
  have epochBNat : (getCurrentEpoch b).toNat = (getCurrentEpoch split).toNat :=
    congrArg UInt64.toNat epochB
  have depth : (getCurrentEpoch pulled).toNat + 2 - (getCurrentEpoch fin).toNat ≤ 4 := shallow
  have three : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := exitWindow
  have WNat : (getCurrentEpoch pulled + 1).toNat = (getCurrentEpoch pulled).toNat + 1 := by
    rw [UInt64.toNat_add, UInt64.toNat_one]
    omega
  have fixedB : (getCurrentEpoch pulled + 1) ≤ activityFixedEpoch b := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, WNat]
    omega
  have fixedS : (getCurrentEpoch pulled + 1) ≤ activityFixedEpoch split := by
    rw [UInt64.le_iff_toNat_le, activityFixedEpoch_toNat, WNat]
    omega
  -- Activity up to the window's end is that of the split, on both branches.
  have keep : ∀ {z : BeaconState preset .pq}, Run config checks ⟨.pq, split⟩ ⟨.pq, z⟩ →
      ∀ ep, ep ≤ (getCurrentEpoch pulled + 1) → ∀ i, isActiveAt z ep i = isActiveAt split ep i :=
    fun run ep le i =>
    activeKept_of_chainSteps_of_pq run.chainSteps (Nat.le_refl _) ep (UInt64.le_trans le fixedS) i
  -- Each state of a branch before the call's epoch ends has its registry within the limit.
  have within : ∀ {z : BeaconState preset .pq}, Run config checks ⟨.pq, split⟩ ⟨.pq, z⟩ →
      (getCurrentEpoch z).toNat ≤ (getCurrentEpoch pulled).toNat → z.RegistryWithinLimit :=
    fun run le => Run.registryWithinLimit_of_room ((anchorToFin.append fromFin).append run)
      (UInt64.le_trans (UInt64.le_iff_toNat_le.mpr le) pulledInside) fun _ => room
  have wfP : AttestingSetsWellFormed pulled := AttestingSetsWellFormed.of_run_of_lt
    ringWindow.seedRoom ((toFin.append fromFin).append toPulled) genesisBefore
  have wfC : AttestingSetsWellFormed counted := AttestingSetsWellFormed.of_run_of_lt
    ringWindow.seedRoom ((toFin.append fromFin).append toCounted) genesisBefore
  -- The key sets.
  let Pp := coreSetAt pulled pq' (getPreviousEpoch pulled)
  let Pc := coreSetAt pulled pq' (getCurrentEpoch pulled)
  let Pn := coreSetAt pulled pq' (getCurrentEpoch pulled + 1)
  let O := quorumVoters counted \ voters
  let Cc := coreSetAt counted pq' (getCurrentEpoch counted)
  have voterCur : voters ⊆ Pc := fun v member => (voting v member).2.1
  have prevNat := getPreviousEpoch_toNat pulled
  -- Branch A: the voters rise, the call's cores fall.
  have risersA : ∀ z, Run config checks ⟨.pq, split⟩ ⟨.pq, z⟩ →
      getCurrentEpoch z < getCurrentEpoch pulled →
        ∀ v ∈ voters ∪ heldCoreSets pulled pq',
          pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true := by
    intro z run before v member
    have zLt := UInt64.lt_iff_toNat_lt.mp before
    have atEp : ∀ ep, ep ≤ (getCurrentEpoch pulled + 1) → (getCurrentEpoch z).toNat ≤ ep.toNat →
        isActiveAt pulled ep v.toNat = true →
          pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true := by
      intro ep high low act
      rw [keep toPulled ep high, ← keep run ep high] at act
      exact pinUpcomingAt_of_active_between act (UInt64.le_iff_toNat_le.mpr low) high
        (by rw [WNat]; omega)
    have inCores : v ∈ Pp ∨ v ∈ Pc ∨ v ∈ Pn := by
      rcases Finset.mem_union.mp member with voter | core
      · exact .inr (.inl (voterCur voter))
      · simp only [heldCoreSets, Finset.mem_union] at core
        rcases core with (a | b) | c
        · exact .inl a
        · exact .inr (.inl b)
        · exact .inr (.inr c)
    rcases inCores with a | b | c
    · exact atEp _ (UInt64.le_iff_toNat_le.mpr (by rw [prevNat, WNat]; omega))
        (by rw [prevNat]; omega) (active_of_coreSetAt pq' wfP a)
    · exact atEp _ (UInt64.le_iff_toNat_le.mpr (by rw [WNat]; omega)) (by omega)
        (active_of_coreSetAt pq' wfP b)
    · exact atEp _ (UInt64.le_refl _) (by rw [WNat]; omega) (active_of_coreSetAt pq' wfP c)
  obtain ⟨riseA, fallA⟩ := branch_ends (anc := fin) (windowEnd := (getCurrentEpoch pulled + 1))
    (Nat.le_refl _) genesis bands
    withdrawDelay caps activation capsAligned ringWindow delays toB toSplit banded startSlot
        splitB fixedB
    toPulled (fun z run before => within run (UInt64.le_iff_toNat_le.mp (UInt64.le_of_lt before)))
    voters (heldCoreSets pulled pq') risersA
    fun v member => cleanA v (Finset.mem_union_right _ member)
  -- Branch B: the counted quorum outside the voters rises, the counted core falls.
  have prevQ := getPreviousEpoch_toNat counted
  have risersB : ∀ z, Run config checks ⟨.pq, split⟩ ⟨.pq, z⟩ →
      getCurrentEpoch z < getCurrentEpoch counted →
        ∀ v ∈ O ∪ Cc, pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true := by
    intro z run before v member
    have zLt := UInt64.lt_iff_toNat_lt.mp before
    have atEp : ∀ ep, ep ≤ getCurrentEpoch counted → (getCurrentEpoch z).toNat ≤ ep.toNat →
        isActiveAt counted ep v.toNat = true →
          pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true := by
      intro ep high low act
      have highW : ep ≤ (getCurrentEpoch pulled + 1) := UInt64.le_iff_toNat_le.mpr (by
        have := UInt64.le_iff_toNat_le.mp high; rw [WNat]; omega)
      rw [keep toCounted ep highW, ← keep run ep highW] at act
      exact pinUpcomingAt_of_active_between act (UInt64.le_iff_toNat_le.mpr low) highW
        (by rw [WNat]; omega)
    have cur : v ∈ coreSetAt counted pq' (getCurrentEpoch counted) →
        pinUpcomingAt z (getCurrentEpoch pulled + 1) v.toNat = true := fun core =>
      atEp _ (UInt64.le_refl _) (by omega) (active_of_coreSetAt pq' wfC core)
    rcases Finset.mem_union.mp member with other | core
    · rcases Finset.mem_union.mp (quorumVoters_subset_pq pq' counted (Finset.mem_sdiff.mp other).1)
        with now | earlier
      · exact cur now
      · exact atEp _ (UInt64.le_iff_toNat_le.mpr (by rw [prevQ]; omega)) (by rw [prevQ]; omega)
          (active_of_coreSetAt pq' wfC earlier)
    · exact cur core
  obtain ⟨riseB, fallB⟩ := branch_ends (anc := fin) (windowEnd := (getCurrentEpoch pulled + 1))
    (Nat.le_refl _) genesis bands
    withdrawDelay caps activation capsAligned ringWindow delays toB toSplit banded startSlot
        splitB fixedB
    toCounted (fun z run before => within run (by
      have := UInt64.lt_iff_toNat_lt.mp before; omega)) O Cc risersB
    fun v member => cleanB v (Finset.mem_union_right _ (by
      simp only [heldCoreSets, Finset.mem_union]; exact .inl (.inr member)))
  have endsA := (runEndPart_le_pinEndReserve config fin (getCurrentEpoch pulled).toNat
    (getCurrentEpoch pulled + 1) toPulled).1
  have endsB := (runEndPart_le_pinEndReserve config fin (getCurrentEpoch counted).toNat
    (getCurrentEpoch pulled + 1) toCounted).2
  -- The keys: every set of the drift, and the cohort.
  let K := ((Finset.range pulled.validators.data.size).filter
    fun i => pinCohortMember pulled fin i = true).image UInt64.ofNat
  let U := voters ∪ O ∪ Cc ∪ Pp ∪ Pc ∪ Pn ∪ K
  have hV : voters ⊆ U := fun v m => by simp only [U, Finset.mem_union, m, true_or]
  have hO : O ⊆ U := fun v m => by simp only [U, Finset.mem_union, m, true_or, or_true]
  have hC : Cc ⊆ U := fun v m => by simp only [U, Finset.mem_union, m, true_or, or_true]
  have hP : Pp ⊆ U := fun v m => by simp only [U, Finset.mem_union, m, true_or, or_true]
  have hc : Pc ⊆ U := fun v m => by simp only [U, Finset.mem_union, m, true_or, or_true]
  have hN : Pn ⊆ U := fun v m => by simp only [U, Finset.mem_union, m, true_or, or_true]
  let s := fun v : ValidatorIndex => balanceAt split v.toNat
  let p := pinPrice split pulled fin
  let up := fun v : ValidatorIndex => p v - s v
  let bP := fun v : ValidatorIndex => balanceAt pulled v.toNat
  let bQ := fun v : ValidatorIndex => balanceAt counted v.toNat
  -- A key with an uplift is in the cohort, which exits before the call's next core.
  have cohortOf : ∀ v, 0 < up v → pinCohortMember pulled fin v.toNat = true := by
    intro v positive
    by_contra outside
    simp only [up, p, s, pinPrice, outside, ↓reduceIte, Nat.sub_self] at positive
    exact Nat.lt_irrefl _ positive
  have upliftNext : ∀ v ∈ U, 0 < up v → v ∉ Pn := by
    intro v _ positive next
    have cohort := cohortOf v positive
    have act := active_of_coreSetAt pq' wfP next
    obtain ⟨val, found, live⟩ := isActiveAt_eq_true_iff.mp act
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at live
    unfold pinCohortMember at cohort
    simp only [found, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at cohort
    have exitLt := UInt64.lt_iff_toNat_lt.mp live.2
    rw [WNat] at exitLt
    omega
  -- The uplift of the keys is within the cohort's.
  have upliftLe : ∑ v ∈ U, up v ≤ pinUplift split pulled fin := by
    have filtered : ∑ v ∈ U, up v =
        ∑ v ∈ U.filter (fun v => pinCohortMember pulled fin v.toNat = true), up v :=
      (Finset.sum_filter_of_ne fun v _ nonzero => cohortOf v (Nat.pos_of_ne_zero nonzero)).symm
    rw [filtered]
    unfold pinUplift
    have price : ∀ v : ValidatorIndex, up v =
        pinPrice split pulled fin (UInt64.ofNat v.toNat) - balanceAt split v.toNat := fun v => by
      simp only [up, p, s, UInt64.ofNat_toNat]
    simp only [price]
    refine voters_sum_le (fun i => pinPrice split pulled fin (UInt64.ofNat i) - balanceAt split i)
      fun v member => ?_
    have cohort := (Finset.mem_filter.mp member).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, cohort⟩
    unfold pinCohortMember at cohort
    cases found : pulled.validators.data[v.toNat]? with
    | none => simp [found] at cohort
    | some _ => exact (Array.getElem?_eq_some_iff.mp found).1
  -- The turnovers are the three core changes of the call.
  have turnP : coreTurnoverAt p pulled pq' =
      3 * stake p (Pp \ Pc) + 2 * stake p (Pc \ Pn) + stake p (Pn \ Pc) := rfl
  have turnB : pinTurnover pulled pq' =
      3 * stake bP (Pp \ Pc) + 2 * stake bP (Pc \ Pn) + stake bP (Pn \ Pc) := rfl
  have uplift : 5 * pinUplift split pulled fin ≤ pinUpliftCharge split pulled fin := le_rfl
  have ends : runEndPart config fin (getCurrentEpoch pulled + 1) (·.keptRise) toPulled * 2 +
      runEndPart config fin (getCurrentEpoch pulled + 1) (·.falls) toPulled * 4 +
      (runEndPart config fin (getCurrentEpoch pulled + 1) (·.keptRise) toCounted * 3 +
        runEndPart config fin (getCurrentEpoch pulled + 1) (·.falls) toCounted * 2) ≤
      pinBranchEnds config fin split pulled counted toPulled toCounted := by
    unfold pinBranchEnds
    omega
  have hX : ∑ v ∈ voters, (bP v - s v) ≤
      runEndPart config fin (getCurrentEpoch pulled + 1) (·.keptRise) toPulled := riseA
  have hY : ∑ v ∈ Pp ∪ Pc ∪ Pn, (s v - bP v) ≤
      runEndPart config fin (getCurrentEpoch pulled + 1) (·.falls) toPulled := fallA
  have hZ : ∑ v ∈ O, (bQ v - s v) ≤
      runEndPart config fin (getCurrentEpoch pulled + 1) (·.keptRise) toCounted := riseB
  have hT : ∑ v ∈ Cc, (s v - bQ v) ≤
      runEndPart config fin (getCurrentEpoch pulled + 1) (·.falls) toCounted := fallB
  have h5 : 5 * ∑ v ∈ U, up v ≤ 5 * pinUplift split pulled fin :=
    Nat.mul_le_mul_left 5 upliftLe
  have main := drift_le_of_ends hV hO hC hP hc hN voterCur s p bP bQ
    (balanceAt_le_pinPrice split pulled fin)
    (fun v member below => upliftNext v member (by simp only [up]; omega)) hX hY hZ hT
    h5
  show 3 * stake bQ O + 3 * stake bP voters + 2 * stake p Cc + stake p Pc +
      coreTurnoverAt p pulled pq' ≤
    2 * stake bQ Cc + stake bP Pc + 3 * stake p O + 3 * stake p voters + pinTurnover pulled pq' +
      (pinBranchEnds config fin split pulled counted toPulled toCounted +
        pinUpliftCharge split pulled fin)
  rw [turnP, turnB]
  omega

/-- **From PQ, a fitting bridge gives the pin's balance drift** (pq-orbit-swarm task 324).

`pinBranchDriftWithin_of_run` gives the branches' drift, and `BridgeFits` pays the bridge. -/
theorem pinBalanceDriftWithin_of_bridgeFits_run {anchor : Store preset fork}
    {g : ForkedBeaconState preset} {horizon : Epoch} {last : ℕ} (pq : .pq ≤ fork)
    (genesis : Genesis config checks g)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (initial : ∀ x ∈ J, e.start x = anchor)
    (upgraded : config.PQ_FORK_EPOCH < getCurrentEpoch anchorState)
    (room : AnchorRegistryRoom preset anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    (long : 1 < preset.SLOTS_PER_EPOCH) (exitWindow : preset.SeedLookaheadAtLeastThree)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    -- The preset's caps are whole numbers of increments, so a live validator keeps its own cap.
    (capsAligned : MaxEffectiveBalancesAligned preset)
    (ringWindow : RingWindow preset) (delays : config.UpgradeDelayFits)
    (fits : BridgeFits (e := e) g last) :
    PinBalanceDriftWithin (e := e) g last :=
  pinBalanceDriftWithin_of_bridgeFits (pinBranchDriftWithin_of_run pq genesis anchored initial
    upgraded room bounded long exitWindow bands withdrawDelay caps activation capsAligned ringWindow
    delays)
    fits

end Execution

end EthLib.Consensus.Models.Network.PinBranchDrift
