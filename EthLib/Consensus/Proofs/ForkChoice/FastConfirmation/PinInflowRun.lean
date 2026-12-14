module

public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinInflowForest
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinConsolidationQueue
public import EthLib.Consensus.Proofs.Transition.ValidatorCaps
public import EthLib.Consensus.Proofs.Transition.RegistryKept
public import EthLib.Consensus.Proofs.Transition.RunAttestingSets
public import EthLib.Consensus.Proofs.Transition.LookaheadActive

/-!
# A run's consolidation inflow into a key fits that key's share

pq-orbit-swarm task 349 charges each due source of fin's queue once, at `pinInflowMass`.

`Run.pinInflow T` reads what each epoch of a run moves into a key `T`, at `consolidationGain`.

From PQ, a run from fin that ends by the call's epoch reads at most `T`'s share.

That is `Run.pinInflow_le_share`.

The share of `T` sums the charged sources whose chain of targets first leaves them at `T`.

So the shares of distinct keys sum to at most the charge (`pinInflowShare_sum_le`).

The bound needs `pinDepth - 1 ≤ MIN_VALIDATOR_WITHDRAWABILITY_DELAY`, as task 349 ruled.

Then each charged source exits before fin's epoch, so it earns nothing of its own in the window.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A validator's bound is its own cap.

From PQ a compounding cap is at least `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
theorem capBoundAt_eq {fork : Fork} (v : Validator) :
    capBoundAt preset fork v = withdrawalMaxEffectiveBalance preset fork v := by
  unfold capBoundAt
  split
  · rename_i compounding
    suffices h :
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ withdrawalMaxEffectiveBalance preset fork v by
      rw [UInt64.max_def]
      split
      · exact UInt64.le_antisymm h ‹_›
      · rfl
    unfold withdrawalMaxEffectiveBalance
    simp only [compounding.1, compounding.2, decide_true, Bool.and_self, ↓reduceIte]
    split
    · rename_i range
      have fits : preset.MAX_EFFECTIVE_BALANCE_PQ.toNat < 2 ^ 64 :=
        preset.MAX_EFFECTIVE_BALANCE_PQ.toNat_lt
      have size : UInt64.size = 2 ^ 64 := rfl
      rw [UInt64.le_iff_toNat_le, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (by omega)]
      exact range.1
    · exact UInt64.le_refl _
  · rfl

/-- The inflow read of one step into a key `T`.

A slot step that ends an epoch from PQ reads each queued entry into `T` at its gain.

The gain is `consolidationGain` against the next epoch.

Any other step reads `0`. -/
noncomputable def Step.pinInflow {u w : ForkedBeaconState preset}
    (step : Step config checks u w) (T : ℕ) : ℕ :=
  match step with
  | .slot _ =>
    if pq : .pq ≤ u.fork then
      if (u.state.slot + 1) % preset.SLOTS_PER_EPOCH = 0 then
        (((u.state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList).map
          fun e => if e.targetIndex.toNat = T then
            consolidationGain u.state (getCurrentEpoch u.state + 1) e else 0).sum
      else 0
    else 0
  | .block _ _ _ _ => 0

/-- The inflow reads of a run's steps into a key `T`. -/
noncomputable def Run.pinInflow {x y : ForkedBeaconState preset} :
    Run config checks x y → ℕ → ℕ
  | .nil, _ => 0
  | .snoc pre step, T => pre.pinInflow T + step.pinInflow T

/-- A state's inflow potential for `counted`, or `0` before Electra. -/
def inflowPotentialAt (counted : ℕ → Prop) [DecidablePred counted]
    (x : ForkedBeaconState preset) : ℕ :=
  if electra : .pectra ≤ x.fork then
    inflowPotential counted x.state (x.state.pendingConsolidations electra).data.toList
  else 0

/-- **A run's inflow into a terminal fits its share.**

The run starts at the finalized state `fin`, from PQ, and ends no later than the call's epoch.

Each step's read into a key `T` outside the charged sources sums to at most `T`'s share.

The withdrawal delay covers the window: `pinDepth - 1 ≤ MIN_VALIDATOR_WITHDRAWABILITY_DELAY`.

So each charged source has exited before `fin`'s epoch, and earns nothing of its own.

An entry queued after `fin` exits at least one epoch later, so it is not charged. -/
theorem Run.pinInflow_le_share {g fin y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g fin) (run : Run config checks fin y) (pq : .pq ≤ fin.fork)
    (call : BeaconState preset fin.fork)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (delays : config.UpgradeDelayFits) (caps : CapOrder preset)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (depth : pinDepth call fin.state - 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (within : (getCurrentEpoch y.state).toNat ≤ (getCurrentEpoch call).toNat)
    {T : ℕ} (outside : ¬ pinInflowCharged call fin.state T) :
    run.pinInflow T ≤ pinInflowShare call fin.state T := by
  classical
  have electraF : .pectra ≤ fin.fork := Nat.le_trans (by decide) pq
  have delayPos : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by omega
  have short : (getCurrentEpoch call).toNat + 1 ≤
      (getCurrentEpoch fin.state).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
    unfold pinDepth at depth; omega
  have invF : Invariant fin.state := history.invariant genesis.invariant
  have orderedF := history.pendingConsolidationsOrdered genesis delayPos (fun _ => delays.delay)
  have distinctF : ((pinInflowQueue call fin.state).map (·.sourceIndex)).Nodup := by
    unfold pinInflowQueue pinInflowEntries
    simp only [electraF, ↓reduceDIte]
    exact ((orderedF.1 electraF).1).sublist (List.filter_sublist.map _)
  -- A charged source is unslashed at `fin`, exits, and withdraws by the call's epoch.
  have charged : ∀ i, pinInflowCharged call fin.state i → ∃ v,
      fin.state.validators.data[i]? = some v ∧ v.slashed = false ∧
      v.withdrawableEpoch.toNat ≤ (getCurrentEpoch call).toNat ∧
      v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
        v.withdrawableEpoch.toNat := by
    intro i chargedI
    unfold pinInflowCharged pinInflowQueue at chargedI
    simp only [electraF, ↓reduceDIte, List.any_eq_true, beq_iff_eq] at chargedI
    obtain ⟨e, member, rfl⟩ := chargedI
    unfold pinInflowEntries at member
    obtain ⟨inQueue, due⟩ := List.mem_filter.mp member
    obtain ⟨v, read, -, ordered, assigned⟩ := (orderedF.1 electraF).2 e inQueue
    unfold pinInflowDue pinInflowCutoff at due
    simp only [read, Option.any_some, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at due
    exact ⟨v, read, due.1, UInt64.le_iff_toNat_le.mp due.2, assigned, ordered⟩
  -- Along the run a charged source keeps its exit, and its withdrawable epoch while unslashed.
  have later : ∀ {x : ForkedBeaconState preset} (pre : Run config checks fin x), ∀ i,
      pinInflowCharged call fin.state i → ∃ w, x.state.validators.data[i]? = some w ∧
        w.exitEpoch.toNat + 1 ≤ (getCurrentEpoch fin.state).toNat ∧
        w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
    intro x pre i chargedI
    obtain ⟨v, found, -, due, exited, gap⟩ := charged i chargedI
    have kept := Run.registryKept invF pre (.inr pq)
    obtain ⟨w, wFound, life⟩ := kept.life.validators i v found
    have exit := life.exitEpoch exited
    refine ⟨w, wFound, ?_, by rw [exit]; exact exited⟩
    rw [exit]
    omega
  set counted := pinInflowCounted call fin.state T with countedDef
  have notCounted : ¬ counted T := fun h => outside h.1
  -- The potential at `fin` is at most the share.
  have base : inflowPotentialAt counted fin ≤ pinInflowShare call fin.state T := by
    unfold inflowPotentialAt pinInflowShare inflowPotential
    simp only [electraF, ↓reduceDIte]
    have nodupF := (orderedF.1 electraF).1
    refine sum_map_le_of_nodup_subset _ ((List.Nodup.of_map _ nodupF).filter _) fun e member => ?_
    obtain ⟨inQueue, keep⟩ := List.mem_filter.mp member
    simp only [Bool.and_eq_true, decide_eq_true_eq] at keep
    obtain ⟨⟨chargedE, terminal⟩, -⟩ := keep
    have chargedE' := chargedE
    unfold pinInflowCharged at chargedE'
    obtain ⟨e', member', same⟩ := List.any_eq_true.mp chargedE'
    have inQueue' : e' ∈ (fin.state.pendingConsolidations electraF).data.toList := by
      unfold pinInflowQueue pinInflowEntries at member'
      simp only [electraF, ↓reduceDIte] at member'
      exact (List.mem_filter.mp member').1
    have sameSource : e'.sourceIndex = e.sourceIndex :=
      UInt64.toNat_inj.mp (by simpa using same)
    obtain rfl := List.inj_on_of_nodup_map nodupF inQueue' inQueue sameSource
    exact List.mem_filter.mpr ⟨member', by simpa using terminal⟩
  suffices key : ∀ {x : ForkedBeaconState preset} (pre : Run config checks fin x),
      (getCurrentEpoch x.state).toNat ≤ (getCurrentEpoch call).toNat →
      pre.pinInflow T + inflowPotentialAt counted x ≤ inflowPotentialAt counted fin by
    have := key run within
    omega
  intro x pre
  induction pre with
  | nil => intro _; simp [Run.pinInflow]
  | @snoc middle last pre step ih =>
    intro lastWithin
    have pqM : .pq ≤ middle.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have electraM : .pectra ≤ middle.fork := Nat.le_trans (by decide) pqM
    have epochFM : (getCurrentEpoch fin.state).toNat ≤ (getCurrentEpoch middle.state).toNat :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have epochML : (getCurrentEpoch middle.state).toNat ≤ (getCurrentEpoch last.state).toNat :=
      UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps (.single step.chainStep))
    have ih := ih (by omega)
    suffices one : step.pinInflow T + inflowPotentialAt counted last ≤
        inflowPotentialAt counted middle by
      simp only [Run.pinInflow]
      omega
    have histM := history.append pre
    have histL := histM.snoc step
    have orderedM := histM.pendingConsolidationsOrdered genesis delayPos (fun _ => delays.delay)
    have orderedL := histL.pendingConsolidationsOrdered genesis delayPos (fun _ => delays.delay)
    have invM := histM.invariant genesis.invariant
    have cappedM : ∀ v ∈ middle.state.validators.data,
        v.effectiveBalance ≤ withdrawalMaxEffectiveBalance preset middle.fork v :=
      fun v member => capBoundAt_eq (preset := preset) v ▸
        histM.effectiveBalance_le_capBoundAt genesis caps v member
    have wellFormedM : AttestingSetsWellFormed middle.state :=
      Run.attestingSetsWellFormed lookahead histM (.of_lt (by rw [genesis.phase0]; decide) _)
    have activeM : LookaheadActive middle.state := Run.lookaheadActive lookahead genesis histM
    have dueM := Run.consolidationsDue_subset_of_pq genesis history pre pq delay delays
      (getCurrentEpoch call).toNat (by omega)
    have keptM := Run.registryKept invF pre (.inr pq)
    have laterM := later pre
    have laterL := later (pre.snoc step)
    have inheritedL := Run.consolidationsInherited_of_pq (Run.nil.snoc step) pqM delay
    -- A counted source has exited before `fin`'s epoch, at `middle` and at `last`.
    have exitedM : ∀ i, counted i → ∃ w, middle.state.validators.data[i]? = some w ∧
        w.exitEpoch.toNat + 1 ≤ (getCurrentEpoch middle.state).toNat ∧
        w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      intro i counts
      obtain ⟨w, found, gap, assigned⟩ := laterM i counts.1
      exact ⟨w, found, by omega, assigned⟩
    have inactiveM : ∀ i, counted i → ∃ w, middle.state.validators.data[i]? = some w ∧
        w.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
        isActiveAt middle.state (getCurrentEpoch middle.state) i = false := by
      intro i counts
      obtain ⟨w, read, gap, assigned⟩ := exitedM i counts
      refine ⟨w, read, assigned, ?_⟩
      have notActive : ¬ getCurrentEpoch middle.state < w.exitEpoch := fun lt => by
        have := UInt64.lt_iff_toNat_lt.mp lt
        omega
      simp [isActiveAt, read, isActiveValidator, notActive]
    cases step with
    | slot ok =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨middle.fork, advanced⟩) pqM upgraded
      obtain ⟨sRun, rfl⟩ := advanceSlot_steps advancedOk
      obtain ⟨writes, cachedEq⟩ := processSlot_ok sRun.cachedOk
      have nextNat := sRun.next_toNat
      have nextEq : middle.state.slot + 1 = sRun.next := by
        apply UInt64.toNat_inj.mp
        have bound := sRun.next.toNat_lt
        rw [UInt64.toNat_add, UInt64.toNat_one]
        omega
      have samePotential : inflowPotentialAt counted
          (⟨middle.fork, { sRun.epoched with slot := sRun.next }⟩ : ForkedBeaconState preset) =
          inflowPotential counted sRun.epoched
            (sRun.epoched.pendingConsolidations electraM).data.toList := by
        simp only [inflowPotentialAt, electraM, ↓reduceDIte]
        rfl
      rcases epochIfLast_cases sRun.epochedOk with ⟨boundary, epochOk⟩ | ⟨inside, same⟩
      · rw [cachedEq] at epochOk
        -- The epoch ends no later than the call's epoch.
        have epochNext :
            (getCurrentEpoch middle.state).toNat + 1 ≤ (getCurrentEpoch call).toNat := by
          have step := nextSlot_epoch_of_boundary (preset := preset) nextNat boundary
          have lw : sRun.next.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
              (getCurrentEpoch call).toNat := by
            have := lastWithin
            rw [getCurrentEpoch_toNat] at this
            exact this
          have middleEpoch := getCurrentEpoch_toNat middle.state
          omega
        have nextEpochNat : (getCurrentEpoch middle.state + 1).toNat =
            (getCurrentEpoch middle.state).toNat + 1 := by
          have bound := (getCurrentEpoch call).toNat_lt
          rw [UInt64.toNat_add, UInt64.toNat_one]
          omega
        have closed : ∀ e ∈ (middle.state.pendingConsolidations electraM).data.toList,
            0 < consolidationGain middle.state (getCurrentEpoch middle.state + 1) e →
              (e.targetIndex.toNat = T ∨ counted e.targetIndex.toNat) →
                counted e.sourceIndex.toNat := by
          intro e member positive lands
          unfold consolidationGain at positive
          cases read : middle.state.validators.data[e.sourceIndex.toNat]? with
          | none => simp [read] at positive
          | some v =>
            simp only [read] at positive
            split at positive
            swap
            · exact absurd positive (Nat.lt_irrefl 0)
            rename_i payable
            obtain ⟨clear, payDue⟩ := payable
            have dueNat := UInt64.le_iff_toNat_le.mp payDue
            rw [nextEpochNat] at dueNat
            have inF := dueM e member v read (by omega)
            obtain ⟨vF, readF, -, -, exitedF⟩ := (orderedF.1 electraF).2 e inF
            obtain ⟨wF, wReadF, -⟩ := keptM.life.validators _ vF readF
            obtain rfl : wF = v := Option.some.inj (wReadF.symm.trans read)
            have earlier := (keptM.withdrawable _ vF wF readF read exitedF).1
            have clearF : vF.slashed = false := by
              cases flag : vF.slashed
              · rfl
              · obtain ⟨u, uRead, uFlag⟩ := keptM.slashed _ vF readF flag
                rw [read, Option.some.injEq] at uRead
                subst uRead
                rw [clear] at uFlag
                cases uFlag
            have memberQ : e ∈ pinInflowQueue call fin.state := by
              unfold pinInflowQueue pinInflowEntries
              simp only [electraF, ↓reduceDIte]
              refine List.mem_filter.mpr ⟨inF, ?_⟩
              unfold pinInflowDue pinInflowCutoff
              simp only [readF, Option.any_some, clearF, Bool.not_false, Bool.true_and,
                decide_eq_true_eq]
              have := UInt64.le_iff_toNat_le.mp earlier
              exact UInt64.le_iff_toNat_le.mpr (by omega)
            exact pinInflowCounted_of_entry call fin.state outside distinctF memberQ lands
        have pot := processEpoch_inflowPotential pqM epochOk invM.registryIndexable counted
          notCounted (orderedM.1 electraM).1
          (fun e member => by
            obtain ⟨v, read, -, -, assigned⟩ := (orderedM.1 electraM).2 e member
            exact ⟨v, read, assigned, cappedM v (Array.mem_of_getElem? read)⟩)
          ((orderedM.2 electraM).2.2).1 closed
          (fun e member counts v read clear => by
            refine ⟨?_, ((orderedM.2 electraM).2.1 e member v read).2.2⟩
            cases eligible : eligibleAtPosition middle.state v e.sourceIndex.toNat
            · exact eligible
            · exfalso
              rcases eligibleAtPosition_active_or_slashed wellFormedM.active read eligible with
                active | ⟨flag, -⟩
              · obtain ⟨w, wRead, gap, -⟩ := exitedM _ counts
                obtain rfl : w = v := Option.some.inj (wRead.symm.trans read)
                simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
                have below := UInt64.lt_iff_toNat_lt.mp active.2
                rw [getPreviousEpoch_toNat] at below
                omega
              · rw [clear] at flag
                cases flag)
        simp only [Step.pinInflow, pqM, ↓reduceDIte, nextEq, boundary, ↓reduceIte]
        rw [samePotential]
        simp only [inflowPotentialAt, electraM, ↓reduceDIte]
        exact pot
      · -- No epoch ends: the slot keeps the registry, the balances and the queue.
        simp only [Step.pinInflow, pqM, ↓reduceDIte, nextEq, inside, ↓reduceIte, Nat.zero_add]
        rw [samePotential, same, cachedEq]
        simp only [inflowPotentialAt, electraM, ↓reduceDIte]
        exact le_rfl
    | block engine signed due ok =>
      obtain ⟨bRun, rfl⟩ := applySignedBlock_steps ok
      simp only [Step.pinInflow, Nat.zero_add, inflowPotentialAt, electraM, ↓reduceDIte]
      refine processBlock_inflowPotential pqM apart wellFormedM invM.balancesMatch activeM
        bRun.processedOk counted (orderedL.1 electraM).1 (fun e member counts _ => ?_)
        (fun e member counts => ?_)
      · -- An entry queued in the block has a source that exits after the block's epoch.
        refine (inheritedL electraM e member).resolve_right ?_
        rintro ⟨w, read, after, -⟩
        obtain ⟨w', read', gap, -⟩ := laterL _ counts.1
        obtain rfl : w' = w := Option.some.inj (read'.symm.trans read)
        have := UInt64.lt_iff_toNat_lt.mp after
        omega
      · exact inactiveM _ counts

end EthLib.Consensus
