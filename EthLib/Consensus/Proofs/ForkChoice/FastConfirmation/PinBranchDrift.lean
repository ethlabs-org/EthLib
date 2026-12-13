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


/-! ## The fall at one branch end, within the end's loss -/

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
  have boundZ := history.effectiveBalance_le_capBoundAt genesis caps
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
    have capped := boundZ old (Array.mem_of_getElem? found)
    rw [capBoundAt_eq_of_pq pq] at capped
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
        (partials v.toNat + penalty v.toNat) ≤ actualBalanceAt ⟨fork, z⟩ v.toNat - penalty v.toNat := by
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
theorem keptRise_le_gain (config : Config) (state anc : BeaconState preset fork) (windowEnd : Epoch) :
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
            exact ⟨by omega, by split <;> omega⟩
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

/-- From PQ, a branch's keys rise and fall over its epoch ends by at most its kept rises and falls.

The keys of `V` and `C` are risers at each end, and those of `C` are unslashed at the last state.

The branch's first epoch starts at `b`, right after its epoch transition. -/
theorem branch_ends {g : ForkedBeaconState preset} {b split last anc : BeaconState preset fork}
    {windowEnd : Epoch} (pq : .pq ≤ fork) (genesis : Genesis config checks g)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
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
    have endRise := pinEndRise_le_keptRise (anc := anc) (windowEnd := windowEnd) (Nat.le_refl _) genesis toSt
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
      (toSt.append fromSt) ok .nil rfl (by rw [nextNat, epochM]) withinZ bands withdrawDelay caps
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
    have bandedAs := hysteresis_of_run_slot genesis bands caps activation (toSt.append fromSt) ok
      first fun early => (Nat.lt_irrefl _ early).elim
    refine ⟨as, ⟨(toSt.append fromSt).snoc (.slot ok)⟩, ⟨.nil⟩, bandedAs, ?_, rfl,
      UInt64.le_trans fixedSt (activityFixedEpoch_mono (UInt64.le_iff_toNat_le.mpr (by omega))), ?_, ?_⟩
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

end EthLib.Consensus.Models.Network.PinBranchDrift
