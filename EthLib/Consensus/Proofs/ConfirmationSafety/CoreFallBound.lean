module

public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveBranch
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreFall
import EthLib.Consensus.Proofs.Transition.InactivityLeakCore
import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.Transition.EpochPositive

/-!
# The core of a source loses at most `coreFall`

`member_moves` bounds what one validator's effective balance falls after a finalized state.

A source in the place of that state gives the bound for each member of its core.

`runUpdateFallWithin_coreFall` adds the members up.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {g : ForkedBeaconState preset} {source : BeaconState preset .pq}
  {history : Run config checks g ⟨.pq, source⟩} {J : Set ValidatorIndex} [DecidablePred (· ∈ J)]

/-- The moved source is at its later epoch, if some state is at that epoch. -/
theorem epochsLater_epoch (positive : 0 < preset.SLOTS_PER_EPOCH.toNat) {k : ℕ}
    {other : BeaconState preset .pq}
    (reached : (getCurrentEpoch other).toNat = (getCurrentEpoch source).toNat + k) :
    getCurrentEpoch (epochsLater source k) = getCurrentEpoch other := by
  have small := other.slot.toNat_lt
  have below := Nat.div_mul_le_self other.slot.toNat preset.SLOTS_PER_EPOCH.toNat
  rw [getCurrentEpoch_toNat other] at reached
  apply UInt64.toNat_inj.mp
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat other]
  show (UInt64.ofNat (((getCurrentEpoch source).toNat + k) *
    preset.SLOTS_PER_EPOCH.toNat)).toNat / _ = _
  rw [← reached, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt below small),
    Nat.mul_div_cancel _ positive]

/-- What slashings take from a validator up to an epoch end is within `coreSlashLoss`. -/
private theorem slashings_le {k : ℕ}
    -- The window from the source runs to its `k`-th later epoch.
    (setup : Setup history (epochsLater source k))
    -- A run from the source ends one epoch after that.
    {z : ForkedBeaconState preset} (run : Run config checks ⟨.pq, source⟩ z)
    -- That end is one epoch after the `k`-th later epoch.
    (ends : (getCurrentEpoch z.state).toNat =
      (getCurrentEpoch (epochsLater source k)).toNat + 1) {v : ValidatorIndex}
    -- The validator is in the source's registry.
    (inside : v.toNat < source.validators.data.size)
    -- An honest validator is unslashed at the end.
    (clean : v ∈ J → (slashedFlagAt z.state v.toNat).getD false = false) :
    -- The debits and the rounding that they cause are within the price.
    runSum (stepDebit v.toNat) run + runSum (stepFine v.toNat) run ≤
      coreSlashLoss J source k v := by
  have shallow := setup.shallow
  have found := Array.getElem?_eq_getElem inside
  set o := source.validators.data[v.toNat]
  unfold coreSlashLoss
  cases flag : o.slashed with
  | true =>
    rw [ite_eq_left (by simp [slashedFlagAt, found, flag])]
    refine (debit_slashed setup run found flag).trans ?_
    split
    · rename_i due
      rw [ite_eq_left]
      · exact le_rfl
      · simp only [pinCorrelationDue, found, Option.any_some, flag, Bool.true_and,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨due.1, by omega⟩
    · exact Nat.zero_le _
  | false =>
    rw [ite_eq_right (by simp [slashedFlagAt, found, flag])]
    obtain ⟨debits, fines⟩ := debit_unslashed setup run (by omega) found flag
    by_cases honest : v ∈ J
    · rw [ite_eq_right (by simp [clean honest])] at debits fines
      omega
    · rw [ite_eq_right honest]
      have price : PinTerms.capAt ⟨.pq, source⟩ v.toNat = capAt ⟨.pq, source⟩ v.toNat := rfl
      rw [price]
      generalize capAt ⟨.pq, source⟩ v.toNat /
        (parameters preset .pq).MIN_SLASHING_PENALTY_QUOTIENT.toNat = initial at debits ⊢
      split at debits <;> split at fines <;> omega

/-- **A member of the source's core loses at most `coreMemberLoss`.**

The run ends one epoch after the `k`-th epoch from the source's. -/
theorem coreMember_fall {k : ℕ}
    -- The window from the source runs to its `k`-th later epoch.
    (setup : Setup history (epochsLater source k))
    -- The preset's maximum effective balances are whole increments.
    (aligned : MaxEffectiveBalancesAligned preset) (params : IzarAlignment preset .pq)
    -- A run from the source ends at `y`.
    {y : BeaconState preset .pq} (run : Run config checks ⟨.pq, source⟩ ⟨.pq, y⟩)
    -- `epochsLater` is `k` epochs after the source, and the run ends one epoch later.
    (epoch : (getCurrentEpoch (epochsLater source k)).toNat = (getCurrentEpoch source).toNat + k)
    -- The run ends one epoch after the `k`-th later epoch.
    (ends : (getCurrentEpoch y).toNat = (getCurrentEpoch source).toNat + k + 1)
    -- The validator is active at the source's epoch.
    {v : ValidatorIndex} (active : isActiveAt source (getCurrentEpoch source) v.toNat = true)
    -- An honest validator is unslashed at the end.
    (clean : v ∈ J → (slashedFlagAt y v.toNat).getD false = false)
    -- No orbit that the window writes holds it at a later end.
    (apart : Apart run v.toNat) :
    -- Its effective balance falls by at most the price.
    balanceAt source v.toNat - balanceAt y v.toNat ≤
      coreMemberLoss config J (Nat.le_refl _) source k v := by
  have shallow := setup.shallow
  obtain ⟨m, z, pre, ok, tail, joined, next, same⟩ := last_end run (by dsimp only; omega)
  obtain ⟨mf, m⟩ := m
  obtain ⟨zf, z⟩ := z
  obtain rfl : mf = .pq := fork_eq_pq_of_le (Setup.pq pre)
  obtain rfl : zf = .pq := fork_eq_pq_of_le (Setup.pq (pre.snoc (.slot ok)))
  dsimp only at next same
  obtain ⟨o, found, -⟩ := isActiveAt_eq_true_iff.mp active
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  -- An active validator can't withdraw in the window, so its balance follows the ledger.
  have present := (present_of_active setup (Nat.le_refl _) (by omega) active).mono
    (sooner := (getCurrentEpoch z).toNat) (by omega)
  have moves := (member_moves setup pre ok (by omega) (by omega)
    (UInt64.lt_iff_toNat_lt.mpr (by omega)) inside present fun first second closed lt far =>
      apart first (second.append tail) (by rw [joined, closed, Run.append_assoc])
        (UInt64.lt_iff_toNat_lt.mpr (by
          have := UInt64.lt_iff_toNat_lt.mp lt
          dsimp only at this ⊢
          omega)) far).2
  have net := (pre.snoc (.slot ok)).effectiveAt_sub_le_keyEndFall (Nat.le_refl _) v.toNat
  have slashed := slashings_le (J := J) setup (pre.snoc (.slot ok)) (by dsimp only; omega) inside
    fun honest => by
      by_contra marked
      have late := flag_kept tail (i := v.toNat) (Bool.not_eq_false _ ▸ marked)
      simp [clean honest] at late
  -- The rest of the last epoch keeps the effective balance.
  have rest := tail.effectiveAt_sub_eq_keyEnd (Nat.le_refl _) v.toNat
  obtain ⟨noRise, noFall⟩ := keyEnd_zero tail (by dsimp only; omega) v.toNat
  rw [noRise, noFall] at rest
  have depth : pinDepth (epochsLater source k) source - 1 = k + 1 := by
    unfold pinDepth
    omega
  rw [depth] at moves
  have start : balanceAt source v.toNat = effectiveAt ⟨.pq, source⟩ v.toNat := rfl
  have last : balanceAt y v.toNat = effectiveAt ⟨.pq, y⟩ v.toNat := rfl
  -- The fall is a whole number of increments.
  have whole : preset.EFFECTIVE_BALANCE_INCREMENT.toNat ∣
      balanceAt source v.toNat - balanceAt y v.toNat :=
    Nat.dvd_sub
      (Nat.dvd_of_mod_eq_zero ((history.invariant setup.genesis.invariant).effective_aligned
        aligned params v.toNat))
      (Nat.dvd_of_mod_eq_zero (((history.append run).invariant
        setup.genesis.invariant).effective_aligned aligned params v.toNat))
  refine Nat.le_min.mpr ⟨Nat.sub_le _ _, ?_⟩
  obtain ⟨count, countEq⟩ := whole
  rw [countEq]
  refine Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le setup.bands.1).mpr ?_)
  rw [Nat.mul_comm, ← countEq]
  omega

/-- **The core of a source loses at most `coreFall` by each of the next three core updates.**

The source is on a run from genesis.

The premises are facts of the preset and of the configuration, as on mainnet and minimal. -/
theorem runUpdateFallWithin_coreFall
    -- A run leads from the genesis state `g` to the source.
    (history : Run config checks g ⟨.pq, source⟩) (genesis : Genesis config checks g)
    -- The caps of the forks are in order, and activation is within the first of them.
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    -- The largest cap of Electra is at most that of Izar.
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The ring window, the hysteresis bands and the upgrade delays fit.
    (window : RingWindow preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    -- A validator that exits can't withdraw within the window.
    (delay : 3 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has two slots, and activity is fixed three epochs ahead.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) (seed : preset.SeedLookaheadAtLeastThree)
    -- A new slashing's penalty comes after the window.
    (vector : 5 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    -- The randao mixes of the window stay apart.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The preset's maximum effective balances are whole increments.
    (aligned : MaxEffectiveBalancesAligned preset) (params : IzarAlignment preset .pq) :
    -- The bound asks only of updates where no validator of `J` is slashed.
    RunUpdateFallWithin config checks J source (coreFall config J source) := by
  intro update input clean
  have weights : ∀ (s : BeaconState preset .pq) v, effectiveBalanceNat s v = balanceAt s v.toNat :=
    effectiveBalanceNat_eq_balanceAt
  unfold balanceDrift coreFall
  simp only [weights, show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceDIte]
  split
  swap
  · exact Finset.sum_le_sum fun v _ => Nat.sub_le _ _
  rename_i room
  obtain ⟨mid, slotRun, after, ⟨run⟩, near, epochOk, head, updated⟩ := input
  -- The slot step that holds the update ends at a state with the update's registry.
  have ok : advanceSlotAcross config checks ⟨.pq, mid⟩ = .ok ⟨.pq, slotRun.result⟩ := by
    simp [advanceSlotAcross, advanceSlot, slotRun.liftedNextOk, slotRun.cachedOk,
      slotRun.epochedOk, processUpgrades, upgradeDue, Config.nextConsensusFork, bind,
      Except.bind, pure, Except.pure]
  have registry : slotRun.result.validators = update.validators := by
    obtain ⟨before, after', head', updated', tail⟩ := processEpoch_cut .attestingSetUpdate epochOk
    obtain rfl : update = before := Except.ok.inj
      ((EpochTrace.run_ok_iff.mpr head).symm.trans (EpochTrace.run_ok_iff.mpr head'))
    obtain rfl : after = after' := Except.ok.inj (updated.symm.trans updated')
    have edge := EpochStage.action_cases.mp updated
    simp only [EpochStage.Edge, show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceDIte] at edge
    have late : slotRun.epoched.validators = after.validators :=
      tail.transport (fun (s t : BeaconState preset .pq) => t.validators = s.validators)
        (fun _ => rfl) (fun one two => two.trans one)
        fun _ member _ _ stageOk => validators_of_tail member stageOk
    exact late.trans (processAttestingSetUpdate_validators edge)
  have same : ∀ i, balanceAt slotRun.result i = balanceAt update i := fun i => by
    unfold balanceAt
    rw [registry]
  have flags : ∀ i, slashedFlagAt slotRun.result i = slashedFlagAt update i := fun i => by
    unfold slashedFlagAt
    rw [registry]
  simp only [← same]
  simp only [← flags] at clean
  let whole := run.snoc (.slot ok)
  have low := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps whole.chainSteps)
  have step := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  have high := (Step.slot ok : Step config checks _ _).chainStep.epoch_le_succ
  dsimp only at low step high near
  by_cases moved : (getCurrentEpoch slotRun.result).toNat = (getCurrentEpoch source).toNat
  · -- Within the source's epoch every effective balance stays.
    refine le_trans (le_of_eq (Finset.sum_eq_zero fun v _ => ?_)) (Nat.zero_le _)
    have net := whole.effectiveAt_sub_le_keyEndFall (Nat.le_refl _) v.toNat
    rw [(keyEnd_zero whole (by dsimp only; omega) v.toNat).2] at net
    exact Nat.le_zero.mp net
  -- The step ends `k + 1` epochs after the source.
  obtain ⟨k, ends⟩ : ∃ k, (getCurrentEpoch slotRun.result).toNat =
      (getCurrentEpoch source).toNat + k + 1 :=
    ⟨(getCurrentEpoch slotRun.result).toNat - (getCurrentEpoch source).toNat - 1, by omega⟩
  obtain ⟨m, z, pre, ended, tail, -, next, sameEnd⟩ := last_end whole (by dsimp only; omega)
  obtain ⟨mf, m⟩ := m
  obtain rfl : mf = .pq := fork_eq_pq_of_le (fork_le_of_chainSteps pre.chainSteps)
  dsimp only at next sameEnd
  have reached : (getCurrentEpoch m).toNat = (getCurrentEpoch source).toNat + k := by omega
  have later : getCurrentEpoch (epochsLater source k) = getCurrentEpoch m :=
    epochsLater_epoch (by omega) reached
  have setup : Setup history (epochsLater source k) :=
    { genesis, caps, activation, order, window, bands, delays, delay, twoSlots, seed, vector, apart
      seedReach := by
        have : 3 ≤ preset.MAX_SEED_LOOKAHEAD.toNat := seed
        rw [later]; omega
      delayReach := by rw [later]; omega
      vectorReach := by rw [later]; omega
      positive := history.epoch_pos_of_altair genesis (show Fork.altair ≤ Fork.pq by decide)
      call := by rw [later]; omega
      shallow := by rw [later]; omega
      within := fun z' ⟨reach⟩ early => by
        -- The registry grows by at most the deposits of two epochs.
        have fork : z'.fork = .pq := fork_eq_pq_of_le (fork_le_of_chainSteps reach.chainSteps)
        have grown := (run_validators_size_le_of_gloas (by decide : Fork.glamsterdam ≤ Fork.pq)
          reach (by rw [fork]; exact Nat.le_refl _)).2
        dsimp only at grown
        rw [later] at early
        exact grown.trans ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans room) }
  refine le_trans (Finset.sum_le_sum fun v member => ?_)
    (Finset.le_sup (f := fun k => ∑ v ∈ sourceCore source,
      coreMemberLoss config J (Nat.le_refl _) source k v) (Finset.mem_range.mpr
        (by omega : k < 3)))
  -- A member of the source's core is active at the source's epoch.
  have active : isActiveAt source (getCurrentEpoch source) v.toNat = true := by
    refine PinBranchDrift.active_of_coreSetAt (Nat.le_refl _) (setup.wellFormed .nil) ?_
    simp only [sourceCore, justificationVoters, show Fork.pq ≤ Fork.pq from Nat.le_refl _,
      ↓reduceDIte] at member
    unfold coreSetAt
    split at member <;> simp_all
  exact coreMember_fall setup aligned params whole (by rw [later]; exact reached) ends
    active (clean v) (Apart.of_short (by dsimp only; omega))

end EthLib.Consensus.PinMove
