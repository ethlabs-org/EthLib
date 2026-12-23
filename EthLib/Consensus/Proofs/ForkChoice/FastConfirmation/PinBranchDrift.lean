module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinBalanceDrift
public import EthLib.Consensus.Proofs.Transition.EffectiveRise
public import EthLib.Consensus.Proofs.Transition.BranchLedger
public import EthLib.Consensus.Proofs.Transition.EffectiveFall
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCapGap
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
# The PQ pin's rises and falls at one branch end, and its drift key by key

The drift of the pin splits into one term per key (pq-orbit-swarm task 324).

At one epoch end the keys rise by at most the end's kept rise.

They fall by at most the end's falls and the gaps to their lowered maxima.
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

/-- A run's first state is on its balance path. -/
private theorem start_mem_balancePath {x y : ForkedBeaconState preset}
    (run : Run config checks x y) : x ∈ run.balancePath :=
  List.mem_of_mem_head? (Run.balancePath_ends run).1

/-- From PQ, the pin's risers rise over one epoch end by at most the end's kept rise.

A riser may still be pending, which covers a key that departs a core it enters later.

The window must end within the epoch that the epoch's start already fixes. -/
theorem pinEndRise_le_keptRise {g y : ForkedBeaconState preset}
    {start z anc : BeaconState preset fork} {windowEnd : Epoch} (pq : .pq ≤ fork)
    (genesis : Genesis config checks g) (history : Run config checks g ⟨fork, start⟩)
    -- One run leads to `z` inside the epoch, and the slot that ends it to `y`.
    (toZ : Run config checks ⟨fork, start⟩ ⟨fork, z⟩)
    (ok : advanceSlotAcross config checks ⟨fork, z⟩ = .ok y)
    (within : z.RegistryWithinLimit) (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    -- From Izar the largest cap of Electra is at most that of Izar.
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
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
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  have notEarly : ¬ fork < .pq := Nat.not_lt.mpr pq
  have notIzar : ¬ fork < .izar := fun izar => notEarly (Nat.lt_trans izar (by decide))
  have genesisBefore : g.fork < .pq := by rw [genesis.phase0]; decide
  have wfS : AttestingSetsWellFormed start :=
    AttestingSetsWellFormed.of_run_of_lt window.seedRoom history genesisBefore
  have invS := Run.invariant genesis.invariant history
  obtain ⟨debitedKeys, -, -, -, debitedCard, -, gainSide, -, -, -, -, -, -, -, capsKept, stored,
    -, -⟩ :=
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
  have bound := effectiveRise_le_pq_risers_inside genesis history toZ (toZ.snoc (Step.slot ok))
    caps withdrawDelay bands hysteresis (fun run same _ => by
      show _ ≤ _
      rw [size_of_same_epoch run pq same, ← size_of_same_epoch toZ pq zEpoch]
      exact within) altair (fun _ => window.seedRoom) (fun _ => delays) (fun _ => order) zEpoch
    next (.of_izar_le izar) toZ ok .nil rfl (congrArg UInt64.toNat zEpoch) next
    (n := z.slot.toNat - (getCurrentEpoch z).toNat * preset.SLOTS_PER_EPOCH.toNat + 1)
    debitedKeys keys (scale := pinOrbitScaleAt z) (attesterScale := attesterScaleAt z) orbitFit
    (fun _ _ _ which read _ member => le_attesterScaleAt pq which read member)
    (pinUpcomingAt z windowEnd)
    (fun i riser => by
      obtain ⟨ep, low, high, active⟩ := pinUpcomingAt_active
        (by have := (getCurrentEpoch y.state).toNat_lt; rw [zEpoch]; omega) riser
      exact ⟨ep, low, UInt64.le_trans high fixed, active⟩)
    -- The call's state is `z` itself, so no maximum rises between them and none is charged.
    (fun _ => false) ⟨fork, start⟩ (fun _ => start_mem_balancePath toZ)
    (fun _ _ _ _ => .inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
    (debitedCard.trans (Nat.mul_le_mul_left _ counted))
    (fun v off => by
      -- From PQ no validator has a sync seat.
      have gain := (gainSide v off).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ counted) _)
      simp only [altair, notIzar, and_false, ↓reduceIte, ↓reduceDIte, syncSeats,
        Nat.mul_zero, Nat.zero_mul] at gain ⊢
      exact gain)
    capsKept fun late => stored late caps withdrawDelay
  have maxOrbit : ∀ i, max 1 (pinOrbitScaleAt z i) = pinOrbitScaleAt z i :=
    fun i => Nat.max_eq_right (one_le_pinOrbitScaleAt z i)
  have maxAttester : ∀ i, max 1 (attesterScaleAt z i) = attesterScaleAt z i :=
    fun i => Nat.max_eq_right (one_le_attesterScaleAt z i)
  simp only [Nat.add_zero, pq, altair, electra, capella, izar, notIzar, Bool.false_eq_true,
    false_and, and_false, Finset.filter_false, Finset.sum_empty, ↓reduceIte, ↓reduceDIte, maxOrbit,
    maxAttester, capMaxAt, Nat.zero_mul, Nat.mul_zero] at bound
  unfold pinEndGainLoss reserveGainLoss reserveCredit
  simp (config := { zetaDelta := true }) only [pq, altair, electra, capella, izar,
    notIzar, and_false, ↓reduceIte, ↓reduceDIte, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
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
    -- From Izar the largest cap of Electra is at most that of Izar.
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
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
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  have notEarly : ¬ fork < .pq := Nat.not_lt.mpr pq
  have notIzar : ¬ fork < .izar := fun izar => notEarly (Nat.lt_trans izar (by decide))
  have genesisBefore : g.fork < .pq := by rw [genesis.phase0]; decide
  have wfS : AttestingSetsWellFormed start :=
    AttestingSetsWellFormed.of_run_of_lt window.seedRoom history genesisBefore
  have invS := Run.invariant genesis.invariant history
  obtain ⟨debitedKeys, -, -, -, debitedCard, -, gainSide, -, -, -, -, -, -, -, capsKept, stored,
    -, -⟩ :=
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
      exact within) altair (fun _ => window.seedRoom) (fun _ => delays) (fun _ => order) zEpoch
    next (.of_izar_le izar) toZ ok .nil rfl (congrArg UInt64.toNat zEpoch) next
    (n := z.slot.toNat - (getCurrentEpoch z).toNat * preset.SLOTS_PER_EPOCH.toNat + 1)
    debitedKeys keys (scale := pinOrbitScaleAt z) (attesterScale := attesterScaleAt z) orbitFit
    (fun _ _ _ which read _ member => le_attesterScaleAt pq which read member)
    (pinUpcomingAt z windowEnd)
    (fun i riser => by
      obtain ⟨ep, low, high, active⟩ := pinUpcomingAt_active
        (by have := (getCurrentEpoch y.state).toNat_lt; rw [zEpoch]; omega) riser
      exact ⟨ep, low, UInt64.le_trans high fixed, active⟩)
    -- The call's state is `z` itself, so no maximum rises between them and none is charged.
    (fun _ => false) ⟨fork, start⟩ (fun _ => start_mem_balancePath toZ)
    (fun _ _ _ _ => .inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
    (debitedCard.trans (Nat.mul_le_mul_left _ counted))
    (fun v off => by
      -- From PQ no validator has a sync seat.
      have gain := (gainSide v off).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ counted) _)
      simp only [altair, notIzar, and_false, ↓reduceIte, ↓reduceDIte, syncSeats,
        Nat.mul_zero, Nat.zero_mul] at gain ⊢
      exact gain)
    capsKept fun late => stored late caps withdrawDelay).2
  have maxOrbit : ∀ i, max 1 (pinOrbitScaleAt z i) = pinOrbitScaleAt z i :=
    fun i => Nat.max_eq_right (one_le_pinOrbitScaleAt z i)
  have maxAttester : ∀ i, max 1 (attesterScaleAt z i) = attesterScaleAt z i :=
    fun i => Nat.max_eq_right (one_le_attesterScaleAt z i)
  simp only [Nat.add_zero, pq, altair, electra, capella, izar, notIzar, Bool.false_eq_true,
    false_and, and_false, Finset.filter_false, Finset.sum_empty, ↓reduceIte, ↓reduceDIte, maxOrbit,
    maxAttester, capMaxAt, Nat.zero_mul, Nat.mul_zero] at bound
  unfold pinEndGainLoss reserveGainLoss reserveCredit
  simp (config := { zetaDelta := true }) only [pq, altair, electra, capella, izar,
    notIzar, and_false, ↓reduceIte, ↓reduceDIte, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
  omega


/-! ## The fall at one branch end, within the end's loss -/

/-- From PQ, the unslashed risers of an end fall over it by at most the end's falls and gaps.

A gap is the drop to a lowered maximum that the due partials do not pay, `PinCapGap.gapRead`.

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
    (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    (quarter : 4 * preset.downwardBand ≤ preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (aligned : MaxEffectiveBalancesAligned preset) (params : IzarAlignment preset fork)
    {keys : Finset ValidatorIndex}
    -- The finalized state `anc` holds each key.
    (known : ∀ v ∈ keys, v.toNat < anc.validators.data.size)
    (active : ∀ v ∈ keys, pinUpcomingAt z windowEnd v.toNat = true)
    (clean : ∀ v ∈ keys, ((y.state.validators.data[v.toNat]?).map (·.slashed)).getD false = false) :
    ∑ v ∈ keys, (balanceAt z v.toNat - effectiveAt y v.toNat -
        PinCapGap.gapRead ⟨fork, anc⟩ ⟨fork, z⟩ z' v.toNat) ≤
      (pinEndGainLoss config z anc windowEnd).falls := by
  have altair : .altair ≤ fork := Nat.le_trans (by decide) pq
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  have notEarly : ¬ fork < .pq := Nat.not_lt.mpr pq
  have notIzar : ¬ fork < .izar := fun izar => notEarly (Nat.lt_trans izar (by decide))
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
  have small : preset.downwardBand < preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
    have := bands.1; omega
  have whole := (Run.invariant genesis.invariant history).aligned aligned params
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
    simp only [syncP, sync, seats, notIzar, and_false, ↓reduceDIte, Nat.zero_mul, Nat.mul_zero]
  -- Each riser falls over the end by at most its fall, read at `z`.
  have each : ∀ v ∈ keys, balanceAt z v.toNat - effectiveAt y v.toNat -
      PinCapGap.gapRead ⟨fork, anc⟩ ⟨fork, z⟩ z' v.toNat ≤ fall v.toNat := by
    intro v key
    obtain ⟨ep, low, -, activeZ⟩ := pinUpcomingAt_active noWrap (active v key)
    obtain ⟨old, found, isActive⟩ := isActiveAt_eq_true_iff.mp activeZ
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at isActive
    have exits : getCurrentEpoch z < old.exitEpoch := UInt64.lt_of_le_of_lt low isActive.2
    have unslashed := PinDrift.Internal.unslashed_of_run (edge.append rest) found
      fun w read => by simpa [read] using clean v key
    have inside := (Array.getElem?_eq_some_iff.mp found).1
    have effY : effectiveAt y v.toNat = effectiveAt z' v.toNat :=
      rest.effectiveKept_of_same_epoch same v.toNat (Nat.lt_of_lt_of_le inside growsZ')
    have effZ : balanceAt z v.toNat = old.effectiveBalance.toNat := by
      simp only [balanceAt, found, Option.map_some, Option.getD_some]
    have cross := effectiveFall_at_crossing_of_pq genesis history ok pq withinZ next bands
      withdrawDelay delays window.seedRoom small aligned params (scale := sc) scFit found exits
      unslashed (penalty v.toNat)
    dsimp only at cross
    have penLe := cross (by
      simp only [penalty, reservePenalty, altair, notIzar, and_false, ↓reduceIte, ↓reduceDIte,
        Nat.zero_mul, Nat.mul_zero, Nat.add_zero, UInt64.ofNat_toNat, scEq,
        Nat.max_eq_right (one_le_pinOrbitScaleAt z _), balanceAt, found, Option.map_some,
        Option.getD_some]
      exact le_refl _)
    have wholeE : old.effectiveBalance.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
      have one := congrArg UInt64.toNat (whole.1 old (Array.mem_of_getElem? found))
      rwa [UInt64.toNat_mod] at one
    have wholeC : StakeFall.capAt ⟨fork, z⟩ v.toNat %
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
      have one := congrArg UInt64.toNat (whole.2 izar old (Array.mem_of_getElem? found))
      rw [UInt64.toNat_mod] at one
      simpa [StakeFall.capAt, found, withdrawalMaxEffectiveBalance, izar] using one
    -- The drop is the reserve's fall and what the due partials do not pay of the gap.
    have split := PinCapGap.fall_split (E := old.effectiveBalance.toNat)
      (C := StakeFall.capAt ⟨fork, z⟩ v.toNat) (act := actual v.toNat) (pen := penalty v.toNat)
      (due := partials v.toNat) (band := preset.downwardBand)
      (inc := preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
      (drop := old.effectiveBalance.toNat - effectiveAt z' v.toNat) quarter bands.1 wholeE wholeC
      (by
        have same : actual v.toNat = actualBalanceAt ⟨fork, z⟩ v.toNat := rfl
        rw [same]
        omega)
    have fallEq : fall v.toNat = (if effective v.toNat ≤ min (actual v.toNat - syncP v.toNat)
        (effective v.toNat) - (partials v.toNat + penalty v.toNat) + preset.downwardBand then 0
        else effective v.toNat - ((min (actual v.toNat - syncP v.toNat) (effective v.toNat) -
          (partials v.toNat + penalty v.toNat)) - (min (actual v.toNat - syncP v.toNat)
            (effective v.toNat) - (partials v.toNat + penalty v.toNat)) %
              preset.EFFECTIVE_BALANCE_INCREMENT.toNat)) := rfl
    have effV : effective v.toNat = old.effectiveBalance.toNat := effZ
    -- The key is live at `z`, so a gap that opens is the one that `gapRead` reads.
    have live : PinCapGap.liveAt ⟨fork, z⟩ v.toNat = true := by
      simp only [PinCapGap.liveAt, found, Option.any_some, unslashed, Bool.not_false,
        Bool.true_and, decide_eq_true_eq]
      exact exits
    have effZ' : effectiveAt ⟨fork, z⟩ v.toNat = old.effectiveBalance.toNat := effZ
    have dueEq : PinCapGap.dueBy ⟨fork, anc⟩ (getCurrentEpoch z) v.toNat = partials v.toNat := rfl
    have gapEq : PinCapGap.gapRead ⟨fork, anc⟩ ⟨fork, z⟩ z' v.toNat =
        if effectiveAt z' v.toNat < old.effectiveBalance.toNat ∧
          StakeFall.capAt ⟨fork, z⟩ v.toNat + preset.downwardBand + partials v.toNat <
            old.effectiveBalance.toNat then
          old.effectiveBalance.toNat - StakeFall.capAt ⟨fork, z⟩ v.toNat -
            (if partials v.toNat ≤ preset.downwardBand then 0 else partials v.toNat)
        else 0 := by
      have inside := known v key
      simp only [PinCapGap.gapRead, inside, live, effZ', dueEq, true_and]
    rw [fallEq, effV, effY, effZ, gapEq, syncZero, Nat.sub_zero]
    by_cases drops : effectiveAt z' v.toNat < old.effectiveBalance.toNat
    · simp only [drops, true_and]
      omega
    · omega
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
      (Base.mergeSort_perm _ _).mem_iff.mpr (List.mem_append_left _ (List.mem_toFinset.mp member))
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
    computeEpochAtSlot preset forked.state.slot = config.IZAR_FORK_EPOCH := by
  obtain ⟨-, crossed⟩ := processUpgrades_induction_due
    (property := fun s => s.state.slot = forked.state.slot ∧
      (s.fork < .pq ∨ computeEpochAtSlot preset forked.state.slot = config.IZAR_FORK_EPOCH))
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
      config.IZAR_FORK_EPOCH < getCurrentEpoch x.state →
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
      · exact ⟨last.state, first, rfl,
          hysteresis_of_run_slot genesis bands caps activation pre ok first,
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

end EthLib.Consensus.Models.Network.PinBranchDrift
