module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinKeyEnds
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.ExitCharges
import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.QuorumDriftBound

/-!
# The PQ pin's per-end bounds at each epoch end of a branch run

The joint producer needs the bounds one end at a time, since its weights differ by end.

`end_bounds` gives them at each slot step of a branch run that ends an epoch.

The risers of the end rise over it by at most its kept rise (`pinEndRise_le_keptRise`).

They fall by at most its falls and the balances whose slashing penalty it charges.

That is `pinEndFall_le_falls`.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinBranchDrift

open Base Uint64 Models DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A slot that crosses an epoch lands on the first slot of the next epoch. -/
private theorem slot_dvd_of_crossing {x y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks x = .ok y)
    (cross : getCurrentEpoch x.state < getCurrentEpoch y.state) :
    preset.SLOTS_PER_EPOCH.toNat ∣ y.state.slot.toNat := by
  have moved := (advanceSlotAcross_cases ok).1
  have more := UInt64.lt_iff_toNat_lt.mp cross
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, moved, Nat.succ_div] at more
  by_contra outside
  rw [moved] at outside
  simp [outside] at more

/-- From PQ, each state of a branch run has a first state of its epoch, right after its transition.

That state is `b` or follows it, and it starts its epoch.

It keeps the hysteresis band and fixes the activity of the window. -/
theorem epochStart_of_branch {g : ForkedBeaconState preset} {b split : BeaconState preset .pq}
    -- The state `g` is a genesis state.
    {windowEnd : Epoch} (genesis : Genesis config checks g)
    -- The increment is positive and within the upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The preset orders its caps, and the activation balance is at most the cap before Electra.
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    -- A run goes from `g` to `b` at Izar, and on to `split`.
    (toB : Run config checks g ⟨.pq, b⟩) (toSplit : Run config checks ⟨.pq, b⟩ ⟨.pq, split⟩)
    -- The state `b` is within the bands of hysteresis.
    (hysteresis : Hysteresis b)
    -- The state `b` is at the first slot of its epoch.
    (startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The state `split` is in the epoch of `b`.
    (splitEpoch : getCurrentEpoch split = getCurrentEpoch b)
    -- The window ends by the epoch whose activity `b` already fixes.
    (fixed : windowEnd ≤ activityFixedEpoch b) :
    -- Take any run from `split` to a state `y`.
    ∀ {y : ForkedBeaconState preset} (_ : Run config checks ⟨.pq, split⟩ y),
      -- A state `st` follows `b`.
      ∃ st : BeaconState preset .pq, Nonempty (Run config checks ⟨.pq, b⟩ ⟨.pq, st⟩) ∧
        -- A run goes from `g` to `st`.
        Nonempty (Run config checks g ⟨.pq, st⟩) ∧
        -- A run goes from `st` to `y`, and `st` is within the bands of hysteresis.
        Nonempty (Run config checks ⟨.pq, st⟩ y) ∧ Hysteresis st ∧
        -- The state `st` is at the first slot of its epoch.
        st.slot.toNat = (getCurrentEpoch st).toNat * preset.SLOTS_PER_EPOCH.toNat ∧
        -- The state `y` is in the epoch of `st`, and `st` still fixes the activity of the window.
        getCurrentEpoch y.state = getCurrentEpoch st ∧ windowEnd ≤ activityFixedEpoch st := by
  intro y run
  induction run with
  | nil => exact ⟨b, ⟨.nil⟩, ⟨toB⟩, ⟨toSplit⟩, hysteresis, startSlot, splitEpoch, fixed⟩
  | @snoc middle after pre step ih =>
    obtain ⟨st, ⟨bToSt⟩, ⟨toSt⟩, ⟨fromSt⟩, banded, slotSt, epochM, fixedSt⟩ := ih
    have middlePq : middle.fork = .pq := eq_pq_of_le (fork_le_of_chainSteps pre.chainSteps)
    have afterPq : after.fork = .pq :=
      eq_pq_of_le (fork_le_of_chainSteps (pre.snoc step).chainSteps)
    obtain ⟨mf, ms⟩ := middle
    obtain ⟨af, as⟩ := after
    dsimp only at middlePq afterPq
    subst middlePq
    subst afterPq
    have stepLe := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    by_cases cross : getCurrentEpoch ms < getCurrentEpoch as
    swap
    · have sameE : getCurrentEpoch as = getCurrentEpoch ms :=
        UInt64.le_antisymm (UInt64.not_lt.mp cross) (UInt64.le_iff_toNat_le.mpr stepLe)
      exact ⟨st, ⟨bToSt⟩, ⟨toSt⟩, ⟨fromSt.snoc step⟩, banded, slotSt, sameE.trans epochM, fixedSt⟩
    obtain ⟨ok, rfl⟩ := step.eq_slot_of_crossing cross
    have crossNat := UInt64.lt_iff_toNat_lt.mp cross
    have divides := slot_dvd_of_crossing ok cross
    have first : as.slot % preset.SLOTS_PER_EPOCH = 0 :=
      UInt64.toNat_inj.mp (by rw [UInt64.toNat_mod, Nat.mod_eq_zero_of_dvd divides]; rfl)
    have bandedAs := hysteresis_of_run_slot genesis bands caps activation (toSt.append fromSt) ok
      first
    refine ⟨as, ⟨(bToSt.append fromSt).snoc (.slot ok)⟩, ⟨(toSt.append fromSt).snoc (.slot ok)⟩,
      ⟨.nil⟩, bandedAs, ?_, rfl, UInt64.le_trans fixedSt (activityFixedEpoch_mono
      (UInt64.le_iff_toNat_le.mpr
      (by
        have := congrArg UInt64.toNat epochM; dsimp only at this crossNat ⊢; omega)))⟩
    rw [getCurrentEpoch_toNat, Nat.div_mul_cancel divides]

/-- **From PQ, the bounds of one epoch end of a branch run.**

Take a slot step of the run that ends an epoch, from its input `z` to its output `w`.

Keys that are risers of the pin at `z` rise over it by at most the end's kept rise.

They fall over it by at most the end's falls.

A key whose slashing penalty the end charges is left out, by `pinSlashDue`.

At `b` every holder of a derived key has exited.

A riser's activity is fixed at `b`, so no late registration can take it. -/
theorem end_bounds {g : ForkedBeaconState preset} {b split last anc : BeaconState preset .pq}
    -- The state `g` is a genesis state.
    {windowEnd : Epoch} (genesis : Genesis config checks g)
    -- The increment is positive and within the upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawal delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- The preset orders its caps, and the activation balance is at most the cap before Electra.
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    -- The preset has the ring window, and the withdrawal delays fit the upgrade.
    (window : RingWindow preset) (delays : config.UpgradeDelayFits)
    -- The largest effective balance of Electra is at most that of Izar.
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- A run goes from `g` to `b` at Izar, and on to `split`.
    (toB : Run config checks g ⟨.pq, b⟩) (toSplit : Run config checks ⟨.pq, b⟩ ⟨.pq, split⟩)
    -- The state `b` is within the bands, and each unslashed holder of a derived key has exited.
    (hysteresis : Hysteresis b) (derivedExited : DerivedKeysExited b)
    -- The state `b` is at the first slot of its epoch.
    (startSlot : b.slot.toNat = (getCurrentEpoch b).toNat * preset.SLOTS_PER_EPOCH.toNat)
    -- The state `split` is in the epoch of `b`.
    (splitEpoch : getCurrentEpoch split = getCurrentEpoch b)
    -- The window ends by the epoch whose activity `b` already fixes.
    (fixed : windowEnd ≤ activityFixedEpoch b)
    -- A run goes from `split` to `last`.
    (full : Run config checks ⟨.pq, split⟩ ⟨.pq, last⟩)
    {z : BeaconState preset .pq} {w : ForkedBeaconState preset}
    -- Advancing `z` across one slot gives `w`.
    (computed : advanceSlotAcross config checks ⟨.pq, z⟩ = .ok w)
    -- That slot step is a step of the run to `last`.
    (member : full.Contains (Step.slot computed))
    -- The slot step ends the epoch of `z`.
    (cross : getCurrentEpoch z < getCurrentEpoch w.state)
    -- The registry of `z` is within its limit.
    (within : z.RegistryWithinLimit) :
    -- The upcoming validators of any set `V` rise by at most the kept rise of the epoch end.
    (∀ V : Finset ValidatorIndex, (∀ v ∈ V, pinUpcomingAt z windowEnd v.toNat = true) →
      ∑ v ∈ V, (effectiveAt w v.toNat - balanceAt z v.toNat) ≤
        (pinEndGainLoss config z anc windowEnd).keptRise) ∧
    -- Past their slashing dues, the upcoming validators of any set `C` fall by at most the falls.
    (∀ C : Finset ValidatorIndex, (∀ v ∈ C, pinUpcomingAt z windowEnd v.toNat = true) →
      ∑ v ∈ C, (balanceAt z v.toNat - effectiveAt w v.toNat -
          pinSlashDue ⟨.pq, z⟩ v.toNat) ≤
        (pinEndGainLoss config z anc windowEnd).falls) := by
  obtain ⟨pre, post, -⟩ := Run.contains_split full (Step.slot computed) member
  obtain ⟨st, ⟨bToSt⟩, ⟨toSt⟩, ⟨fromSt⟩, banded, slotSt, epochM, fixedSt⟩ :=
    epochStart_of_branch genesis bands caps activation toB toSplit hysteresis startSlot splitEpoch
      fixed pre
  have afterPq : w.fork = .pq :=
    eq_pq_of_le (fork_le_of_chainSteps (pre.snoc (Step.slot computed)).chainSteps)
  obtain ⟨wf, ws⟩ := w
  dsimp only at afterPq
  subst afterPq
  have stepSucc := (Step.slot computed).chainStep.epoch_le_succ
  have crossNat := UInt64.lt_iff_toNat_lt.mp cross
  have nextNat : (getCurrentEpoch ws).toNat = (getCurrentEpoch st).toNat + 1 := by
    have h3 : (getCurrentEpoch z).toNat = (getCurrentEpoch st).toNat := congrArg _ epochM
    dsimp only at stepSucc crossNat
    omega
  have noWrap : (getCurrentEpoch z).toNat + 1 < 2 ^ 64 := by
    have := (getCurrentEpoch ws).toNat_lt; dsimp only at crossNat; omega
  have counted : fromSt.blockCount ≤
      z.slot.toNat - (getCurrentEpoch z).toNat * preset.SLOTS_PER_EPOCH.toNat + 1 := by
    have blocks := fromSt.blocks_le_slots (a := st.slot.toNat) (b := z.slot.toNat) le_rfl le_rfl
    rw [slotSt, ← epochM] at blocks
    exact blocks
  -- A riser is active at an epoch that `b` fixes, so no late registration can take it.
  have fromB := toSplit.append pre
  have underived : ∀ i, pinUpcomingAt z windowEnd i = true → ∀ v : Validator,
      st.validators.data[i]? = some v → Unclaimable v := by
    intro i up v atSt
    obtain ⟨ep, low, high, active⟩ := pinUpcomingAt_active noWrap up
    have reached := UInt64.le_trans (currentEpoch_le_of_chainSteps fromB.chainSteps) low
    rw [activeKept_of_chainSteps_of_pq fromB.chainSteps
      (show Fork.izar ≤ Fork.pq by decide) ep
      (UInt64.le_trans high fixed) i] at active
    obtain ⟨o, atB, -⟩ := isActiveAt_eq_true_iff.mp active
    exact (derivedExited.unclaimable_of_active (.refl b) reached active atB).of_run bToSt
      (show Fork.izar ≤ Fork.pq by decide) atB atSt
  refine ⟨fun V risers => ?_, fun C risers => ?_⟩
  · have endRise := pinEndRise_le_keptRise (anc := anc) (windowEnd := windowEnd) (Nat.le_refl _)
      genesis toSt fromSt computed within bands withdrawDelay caps window delays order banded
      underived epochM nextNat counted fixedSt (V.image UInt64.toNat)
    refine (voters_sum_le (fun i => effectiveAt ⟨.pq, ws⟩ i - balanceAt z i)
      (positions := (Finset.range z.validators.data.size).filter
        fun i => pinUpcomingAt z windowEnd i = true ∧ i ∈ V.image UInt64.toNat)
      fun v key => ?_).trans endRise
    have up := risers v key
    obtain ⟨_, -, -, activeZ⟩ := pinUpcomingAt_active noWrap up
    obtain ⟨_, found, -⟩ := isActiveAt_eq_true_iff.mp activeZ
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).1,
      up, Finset.mem_image_of_mem _ key⟩
  · exact pinEndFall_le_falls (anc := anc) (windowEnd := windowEnd) (Nat.le_refl _) genesis
      (toSt.append fromSt) computed .nil rfl (by
        have h3 : (getCurrentEpoch z).toNat = (getCurrentEpoch st).toNat := congrArg _ epochM
        dsimp only; omega) within bands withdrawDelay caps window delays risers

end EthLib.Consensus.Models.Network.PinBranchDrift
