module

public import EthLib.Consensus.Proofs.HonestCoreQuorumBandSums
public import EthLib.Consensus.Proofs.PlausibleLivenessPq
public import EthLib.Consensus.Proofs.Transition.InactivityLeakCore
public import EthLib.Consensus.Proofs.Transition.IncludedJustification
import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.RootLinks
import EthLib.Consensus.Proofs.Transition.UpgradeActiveExit

/-!
# Proofs: from PQ, finality resumes after an inactivity leak

From PQ, justification weighs the core.

A long leak brings each absent member that is still in the core down to a threshold.

The honest members then hold two thirds of the next core's stake and a margin.

The margin covers what changes in the two epochs after the leak: balances and entrants.

It also covers the committees of an epoch's last slot, whose votes no block of the epoch holds.

So two epochs whose blocks hold the other honest members' votes finalize the first.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Models Models.Network DirectSafety

variable {preset : Preset} {config : Config}

/-- A run that crosses into Izar ends past epoch zero.

An upgrade is due only at the first slot of an epoch, and a slot step leaves slot zero. -/
private theorem Run.one_le_epoch_of_crossing (slots : 0 < preset.SLOTS_PER_EPOCH.toNat)
    {checks : SignatureChecks} {g y : ForkedBeaconState preset} (run : Run config checks g y)
    (early : g.fork < .izar) (late : .izar ≤ y.fork) : 1 ≤ (getCurrentEpoch y.state).toNat := by
  induction run with
  | nil => exact absurd late (Nat.not_le_of_lt early)
  | @snoc m y pre step ih =>
    by_cases h : .izar ≤ m.fork
    · exact (ih h).trans (UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le)
    · cases step with
      | block => exact absurd late h
      | slot ok =>
        obtain ⟨advanced, next, upgraded⟩ := bind_ok_iff.mp ok
        have slot := advanceSlot_slot next
        have due : advanced.slot % preset.SLOTS_PER_EPOCH = 0 := by
          obtain ⟨-, crossed⟩ := processUpgrades_induction_due (forked := ⟨m.fork, advanced⟩)
            (property := fun s => s.state.slot = advanced.slot ∧
              (s.fork < .izar ∨ advanced.slot % preset.SLOTS_PER_EPOCH = 0))
            (config := config) (checks := checks) (fun {pre post} due ⟨slot, _⟩ stepOk => by
              refine ⟨(upgradeFrame_upgradeNext stepOk).slot.trans slot, .inr ?_⟩
              simp only [upgradeDue, Bool.and_eq_true, beq_iff_eq] at due
              rw [← slot]; exact due.1)
            ⟨rfl, .inl (Nat.lt_of_not_le h)⟩ upgraded
          exact crossed.resolve_left fun below => absurd late (Nat.not_le_of_lt below)
        have due' := congrArg UInt64.toNat due
        rw [UInt64.toNat_mod] at due'
        rw [getCurrentEpoch_toNat, processUpgrades_slot upgraded]
        dsimp only
        have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero (due'.trans rfl))
        exact (Nat.one_le_div_iff slots).mpr this

/-- **From PQ, finality resumes after a leak**, from the credits of core members only.

This is `finalized_of_leakRun_included_pq` with `CoreCreditsWithin` in place of `CreditsWithin`.

`coreCreditsWithin_card` and `coreCreditsWithin_of_reserves` give it on a run from genesis.

The deposit churn does not limit deposits to a validator that can withdraw.

`CreditsWithin` must cover those deposits, and `CoreCreditsWithin` need not.

The other premises and the three outcomes are those of `finalized_of_leakRun_included_pq`. -/
theorem finalized_of_leakRun_included_pq_of_coreCredits
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The largest effective balance does not fall at Izar.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- Seeds are fixed one epoch ahead, and the ring of attesting sets holds three epochs.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- An exit takes effect after the seeds that are already fixed.
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The buffer of mixes leaves room for the seed lookahead.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The increment is positive and at most the upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The caps of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The score bias is positive.
    (biasPos : 0 < config.INACTIVITY_SCORE_BIAS.toNat)
    -- So is the penalty quotient.
    (quotientPos : 0 < (parameters preset .pq).INACTIVITY_PENALTY_QUOTIENT.toNat)
    {states slotted : Nat → BeaconState preset .pq} {epochs threshold start : Nat}
    {absents : List Nat} {keys : Nat → Cryptography.Bls.BLSPubkey}
    -- The run leaks long enough, and the absent validators miss the target while above threshold.
    (leakRun : AbsentCoreLeakRun config .bls (Nat.le_refl _) states slotted epochs threshold start
      absents keys)
    -- The run ends at `x`.
    {x : BeaconState preset .pq} (atEnd : states epochs = x)
    -- The state `g` is a genesis state built from deposits.
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    -- A run from it reaches the end of the leak run.
    (shared : Run config .bls g ⟨.pq, x⟩)
    {honest C H : Finset ValidatorIndex}
    -- `C` is the core of the next epoch, read on `x`.
    (coreEq : C = heldCore (Nat.le_refl _) x (getCurrentEpoch x + 1))
    -- `H` is its honest part.
    (honestEq : H = honest.filter (· ∈ C))
    {removed : Nat}
    -- The other members are absent, less some that hold at most `removed`.
    (others : stake (weightAt x) ((C \ H).filter (·.toNat ∉ absents)) ≤ removed)
    -- The registry has room for the deposits of the next two epochs.
    (room : AnchorRegistryRoom preset x (getCurrentEpoch x + 2))
    {Cred Pen Par : Nat}
    -- On every run over those epochs, two cores' size of validators gain at most `Cred`.
    --
    -- They exit in its last epoch or later, and it slashes no honest validator.
    (credits : CoreCreditsWithin config .bls x honest (2 * config.CORE_SIZE.toNat) Cred)
    -- Any unslashed set of a core's size loses at most `Pen` to penalties.
    (penalties : PenaltiesWithin config .bls x config.CORE_SIZE.toNat Pen)
    -- Any set of a core's size withdraws at most `Par` in part.
    (partials : PartialsWithin config .bls x config.CORE_SIZE.toNat Par)
    -- By the exits booked at `x`, the honest members of the core are active two epochs later.
    (active : ∀ v ∈ H, isActiveAt x (getCurrentEpoch x + 2) v.toNat = true)
    -- `N` is the most core members that the committees of one slot hold.
    {N : Nat} (slotCount : N = (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
      (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat)
    -- The honest members' stake covers twice the absent count times the threshold.
    (strong : 2 * absents.length * threshold +
        -- It covers twice `removed`, and twice what may enter the core.
        2 * removed +
        2 * ((x.coreEntryBalance (by decide)).toNat + coreEntryChurnCap config preset) +
        -- It covers three times the stake of the committees of one slot.
        3 * topStake (weightAt x) C N +
        -- It covers what balances may move by in those epochs, as in the honest core quorum.
        (StakeFall.windowTerm preset *
            (2 * ((C \ H).card + config.CORE_SIZE.toNat) + H.card + 3 * N) +
          3 * (Cred + openingSurplus (⟨.pq, x⟩ : ForkedBeaconState preset)) +
          (Pen + Par + positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset))) ≤
      stake (weightAt x) H)
    {first last nextFirst nextLast : BeaconState preset .pq} {after : ForkedBeaconState preset}
    -- A run leads from the end of the leak run to `first`.
    (lead : Run config .bls ⟨.pq, x⟩ ⟨.pq, first⟩)
    -- The run of the first epoch goes from `first` to `last`.
    (epochRun : Run config .bls ⟨.pq, first⟩ ⟨.pq, last⟩)
    -- It stays in one epoch.
    (sameEpoch : getCurrentEpoch first = getCurrentEpoch last)
    -- That is the epoch after the end of the leak run.
    (epochLast : (getCurrentEpoch last).toNat = (getCurrentEpoch x).toNat + 1)
    -- It ends at the last slot of that epoch.
    (lastSlot : (last.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- Its last state reads `root` as the block root of its epoch.
    {root : Root} (rootOk : getBlockRoot last (getCurrentEpoch last) = .ok root)
    {committees : List (Array ValidatorIndex)}
    -- These are the committees of its last slot.
    (committeesOk : (List.range (getCommitteeCountPerSlot last (getCurrentEpoch last)).toNat).mapM
      (fun position => getBeaconCommittee last last.slot position.toUInt64) = .ok committees)
    -- Its blocks hold a vote at `root` of each honest core member outside those committees.
    (included : ∀ v ∈ honest, v ∈ justificationVoters last (getCurrentEpoch last) →
      v ∉ committees.flatMap Array.toList →
      epochRun.IncludesTargetVote { epoch := getCurrentEpoch last, root } v)
    -- The slot step at its last slot starts the next epoch.
    (advanced : advanceSlotAcross config .bls ⟨.pq, last⟩ = .ok ⟨.pq, nextFirst⟩)
    -- The run of the next epoch goes from the state after that step to `nextLast`.
    (nextRun : Run config .bls ⟨.pq, nextFirst⟩ ⟨.pq, nextLast⟩)
    -- It stays in that next epoch.
    (nextSame : getCurrentEpoch nextFirst = getCurrentEpoch nextLast)
    -- It ends at the last slot of the next epoch.
    (nextLastSlot : (nextLast.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- Its last state reads `nextRoot` as the block root of its epoch.
    {nextRoot : Root} (nextRootOk : getBlockRoot nextLast (getCurrentEpoch nextLast) = .ok nextRoot)
    {nextCommittees : List (Array ValidatorIndex)}
    -- These are the committees of its last slot.
    (nextCommitteesOk : (List.range
        (getCommitteeCountPerSlot nextLast (getCurrentEpoch nextLast)).toNat).mapM
      (fun position => getBeaconCommittee nextLast nextLast.slot position.toUInt64) =
        .ok nextCommittees)
    -- Its blocks hold a vote at `nextRoot` of each honest core member outside them.
    (nextIncluded : ∀ v ∈ honest, v ∈ justificationVoters nextLast (getCurrentEpoch nextLast) →
      v ∉ nextCommittees.flatMap Array.toList →
      nextRun.IncludesTargetVote { epoch := getCurrentEpoch nextLast, root := nextRoot } v)
    -- No honest validator is slashed in its last state.
    (unslashed : HonestUnslashed honest nextLast)
    -- The slot step at its last slot ends the next epoch.
    (nextAdvanced : advanceSlotAcross config .bls ⟨.pq, nextLast⟩ = .ok after) :
    -- Then some state of the leak run does not leak, or the finalized epoch rises in it.
    (∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch) ∨
    -- Or at some transition no member of the next epoch's core is still active two epochs on.
    (∃ t < epochs, ∃ (w : Epoch) (previous : AttestingSet preset),
      w.toNat = (getCurrentEpoch (states t)).toNat + 2 ∧
      getAttestingSet (states t) (Nat.le_refl _) (w - 1) = .ok previous ∧
      ∀ index ∈ previous.core.data.toList, ∀ validator,
        (slotted t).validators.data[index.toNat]? = some validator →
          isActiveValidator validator w = false) ∨
    -- Or the first epoch at `root` is finalized after the slot step that ends the next epoch.
    after.state.finalizedCheckpoint = { epoch := getCurrentEpoch last, root } := by
  classical
  refine (core_effectiveBalance_le_of_leakRun (Nat.le_refl _) lookahead three apart bands biasPos
    quotientPos caps.compounding aligned leakRun).imp_right (Or.imp_right fun low => ?_)
  rw [atEnd] at low
  have within : x.RegistryWithinLimit := atEnd ▸ leakRun.within epochs (Nat.le_refl _)
  have part : H ⊆ C := by rw [honestEq]; exact fun _ h => (Finset.mem_filter.mp h).2
  -- The absent members of the core hold at most the threshold each.
  have absentStake : stake (weightAt x) ((C \ H).filter (·.toNat ∈ absents)) ≤
      absents.length * threshold := by
    refine (Finset.sum_le_card_nsmul _ (weightAt x) threshold fun v member => ?_).trans ?_
    · obtain ⟨outside, absent⟩ := Finset.mem_filter.mp member
      have inCore := (Finset.mem_sdiff.mp outside).1
      rw [coreEq] at inCore
      unfold weightAt balanceAt
      cases found : x.validators.data[v.toNat]? with
      | none => simp
      | some validator =>
        obtain ⟨inside, rfl⟩ := Array.getElem?_eq_some_iff.mp found
        unfold heldCore at inCore
        split at inCore
        · rename_i held heldOk
          exact low v.toNat absent (.inr rfl) heldOk
            (by simpa using inCore) inside
        · simp at inCore
    · refine Nat.mul_le_mul_right _ (le_trans ?_ (List.toFinset_card_le absents))
      exact Finset.card_le_card_of_injOn (·.toNat)
        (fun v member => List.mem_toFinset.mpr (Finset.mem_filter.mp member).2)
        fun _ _ _ _ same => UInt64.toNat_inj.mp same
  -- So the core's stake is at most that of `H`, the absent members and the removed ones.
  have split := Finset.sum_filter_add_sum_filter_not (C \ H) (·.toNat ∈ absents) (weightAt x)
  have whole := Finset.sum_sdiff part (f := weightAt x)
  -- The honest core quorum then holds in both epochs.
  have quorum := quorum_of_genesis_band_sums_of_coreCredits caps raised lookahead three
    seedLookahead bands twoSlots genesis shared honest room credits penalties partials
    (by rw [← coreEq, ← honestEq]; exact active) (by
      rw [← coreEq, ← honestEq, ← slotCount]
      rw [Nat.mul_assoc] at strong
      -- The quorum charges the surplus below the maximum only, which is at most the whole.
      have surplus := belowCapSurplus_le_openingSurplus (x := ⟨.pq, x⟩)
        (show Fork.izar ≤ .pq by decide)
      unfold stake at strong absentStake others ⊢
      omega)
  have altair : Fork.altair ≤ .pq := by decide
  -- The run from genesis crosses into Izar, so the epoch is past the first two.
  have late : GENESIS_EPOCH + 1 < getCurrentEpoch last := by
    have := shared.one_le_epoch_of_crossing (by omega) (by rw [genesis.phase0]; decide)
      (show Fork.izar ≤ .pq by decide)
    refine UInt64.lt_iff_toNat_lt.mpr ?_
    simp only [GENESIS_EPOCH] at this ⊢
    exact Nat.lt_of_lt_of_le (by decide : _ < 2) (by omega)
  have nextEpoch : (getCurrentEpoch nextLast).toNat = (getCurrentEpoch x).toNat + 2 := by
    rw [← nextSame]
    exact (advanceSlotAcross_epoch_of_lastSlot advanced lastSlot).trans (by dsimp only; omega)
  have toLast := lead.append epochRun
  have toNextLast := toLast.append ((Run.nil.snoc (Step.slot advanced)).append nextRun)
  -- One epoch's voters, from its last state.
  have voters : ∀ {t : BeaconState preset .pq} {next : ForkedBeaconState preset}
      {committees : List (Array ValidatorIndex)} (_ : Run config .bls ⟨.pq, x⟩ ⟨.pq, t⟩)
      (_ : Run config .bls ⟨.pq, t⟩ ⟨.pq, nextLast⟩),
      advanceSlotAcross config .bls ⟨.pq, t⟩ = .ok next →
      (t.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
      GENESIS_EPOCH + 1 < getCurrentEpoch t →
      (getCurrentEpoch x).toNat < (getCurrentEpoch t).toNat →
      (getCurrentEpoch t).toNat ≤ (getCurrentEpoch x).toNat + 2 →
      (List.range (getCommitteeCountPerSlot t (getCurrentEpoch t)).toNat).mapM
        (fun position => getBeaconCommittee t t.slot position.toUInt64) = .ok committees →
      ∃ voters : Finset ValidatorIndex,
        (∀ v ∈ voters, v ∈ honest ∧ v ∈ justificationVoters t (getCurrentEpoch t) ∧
          v ∉ committees.flatMap Array.toList ∧
          (t.validators.data[v.toNat]?).map (·.slashed) = some false) ∧
        2 * stake (fun index => balanceAt t index.toNat)
            (justificationVoters t (getCurrentEpoch t)).toFinset ≤
          3 * stake (fun index => balanceAt t index.toNat) voters := by
    intro t next committees run rest ok lastSlot late after within committeesOk
    -- A slashed flag persists, so the honest validators are not slashed here either.
    have clean : HonestUnslashed honest t := unslashed.of_run rest
    -- The slot step reads the core of the epoch.
    obtain ⟨indices, read⟩ :=
      justificationTargetIndices_ok_of_advance (z := ⟨.pq, t⟩) altair ok lastSlot late
    cases setOk : getAttestingSet t (by decide) (getCurrentEpoch t) with
    | error e =>
      simp only [justificationTargetIndices, show Fork.pq ≤ .pq from Nat.le_refl _, ↓reduceDIte,
        setOk, bind_ok_iff, liftAccessor_ok] at read
      obtain ⟨_, -, _, read, -⟩ := read
      cases read
    | ok attestingSet =>
      have voting : justificationVoters t (getCurrentEpoch t) = attestingSet.core.data.toList := by
        simp [justificationVoters, setOk]
      rw [voting]
      refine ⟨_, fun v member => ?_, quorum t run after within clean attestingSet setOk committees
        committeesOk⟩
      obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp member
      obtain ⟨isHonest, inCore⟩ := Finset.mem_filter.mp inside
      -- A member of the core is in the registry.
      have sets : AttestingSetsWellFormed t := (shared.append run).attestingSetsWellFormed
        (lookahead_order lookahead seedLookahead) (.of_lt (by rw [genesis.phase0]; decide) _)
      have inRegistry : v.toNat < t.validators.data.size := Nat.lt_of_lt_of_le
        (run.core_lt_size seedLookahead sets within setOk inCore)
        (registryGrows_of_chainSteps run.chainSteps)
      refine ⟨isHonest, by simpa using inCore, by simpa using outside, ?_⟩
      rw [Array.getElem?_eq_getElem inRegistry, Option.map_some,
        clean v isHonest _ (Array.getElem?_eq_getElem inRegistry)]
  have nextLate : GENESIS_EPOCH + 1 < getCurrentEpoch nextLast :=
    UInt64.lt_iff_toNat_lt.mpr (Nat.lt_trans (UInt64.lt_iff_toNat_lt.mp late) (by omega))
  obtain ⟨counted, facts, two⟩ :=
    voters toLast ((Run.nil.snoc (Step.slot advanced)).append nextRun) advanced lastSlot late
      (by omega) (by omega) committeesOk
  obtain ⟨nextVoters, nextFacts, nextTwo⟩ :=
    voters toNextLast .nil nextAdvanced nextLastSlot nextLate (by omega) (by omega) nextCommitteesOk
  exact epochRun.finalized_of_included apart altair sameEpoch lastSlot late rootOk
    (fun v member => included v (facts v member).1 (facts v member).2.1 (facts v member).2.2.1)
    (fun v member => (facts v member).2.2.2) (fun _ v member => (facts v member).2.1) two advanced
    nextRun nextSame nextLastSlot nextRootOk
    (fun v member =>
      nextIncluded v (nextFacts v member).1 (nextFacts v member).2.1 (nextFacts v member).2.2.1)
    (fun v member => (nextFacts v member).2.2.2) (fun _ v member => (nextFacts v member).2.1)
    nextTwo nextAdvanced

/-- **From PQ, finality resumes after a leak**, in the two epochs that follow it.

This is the PQ form of `finalized_of_leakRun_included`.

`x` is the last state of the leak run, and `C` is the core that it holds for the next epoch.

`H` is the honest part of `C`, and the rest of `C` is absent but for a stake of `removed`.

The blocks of each epoch hold a vote of each honest core member outside its last slot.

The bounds on balances hold on every run from `x` over those two epochs.

The bound on credits leaves out the runs that slash an honest validator. -/
theorem finalized_of_leakRun_included_pq
    -- The caps of the preset are in order.
    (caps : CapOrder preset)
    -- The largest effective balance does not fall at Izar.
    (raised : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- Seeds are fixed one epoch ahead, and the ring of attesting sets holds three epochs.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1) (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- An exit takes effect after the seeds that are already fixed.
    (seedLookahead : 2 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    -- The buffer of mixes leaves room for the seed lookahead.
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The increment is positive and at most the upward band.
    (bands : preset.IncrementWithinUpwardBand)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The caps of the preset are whole numbers of increments.
    (aligned : MaxEffectiveBalancesAligned preset)
    -- The score bias is positive.
    (biasPos : 0 < config.INACTIVITY_SCORE_BIAS.toNat)
    -- So is the penalty quotient.
    (quotientPos : 0 < (parameters preset .pq).INACTIVITY_PENALTY_QUOTIENT.toNat)
    {states slotted : Nat → BeaconState preset .pq} {epochs threshold start : Nat}
    {absents : List Nat} {keys : Nat → Cryptography.Bls.BLSPubkey}
    -- The run leaks long enough, and the absent validators miss the target while above threshold.
    (leakRun : AbsentCoreLeakRun config .bls (Nat.le_refl _) states slotted epochs threshold start
      absents keys)
    -- The run ends at `x`.
    {x : BeaconState preset .pq} (atEnd : states epochs = x)
    -- The state `g` is a genesis state built from deposits.
    {g : ForkedBeaconState preset} (genesis : Genesis config .bls g)
    -- A run from it reaches the end of the leak run.
    (shared : Run config .bls g ⟨.pq, x⟩)
    {honest C H : Finset ValidatorIndex}
    -- `C` is the core of the next epoch, read on `x`.
    (coreEq : C = heldCore (Nat.le_refl _) x (getCurrentEpoch x + 1))
    -- `H` is its honest part.
    (honestEq : H = honest.filter (· ∈ C))
    {removed : Nat}
    -- The other members are absent, less some that hold at most `removed`.
    (others : stake (weightAt x) ((C \ H).filter (·.toNat ∉ absents)) ≤ removed)
    -- The registry has room for the deposits of the next two epochs.
    (room : AnchorRegistryRoom preset x (getCurrentEpoch x + 2))
    {Cred Pen Par : Nat}
    -- On every run over those epochs, any set of two cores' size gains at most `Cred`.
    --
    -- That leaves out the runs that slash an honest validator.
    (credits : CreditsWithin config .bls x honest (2 * config.CORE_SIZE.toNat) Cred)
    -- Any unslashed set of a core's size loses at most `Pen` to penalties.
    (penalties : PenaltiesWithin config .bls x config.CORE_SIZE.toNat Pen)
    -- Any set of a core's size withdraws at most `Par` in part.
    (partials : PartialsWithin config .bls x config.CORE_SIZE.toNat Par)
    -- By the exits booked at `x`, the honest members of the core are active two epochs later.
    (active : ∀ v ∈ H, isActiveAt x (getCurrentEpoch x + 2) v.toNat = true)
    -- `N` is the most core members that the committees of one slot hold.
    {N : Nat} (slotCount : N = (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
      (preset.SLOTS_PER_EPOCH.toNat - 1)) / preset.SLOTS_PER_EPOCH.toNat)
    -- The honest members' stake covers twice the absent count times the threshold.
    (strong : 2 * absents.length * threshold +
        -- It covers twice `removed`, and twice what may enter the core.
        2 * removed +
        2 * ((x.coreEntryBalance (by decide)).toNat + coreEntryChurnCap config preset) +
        -- It covers three times the stake of the committees of one slot.
        3 * topStake (weightAt x) C N +
        -- It covers what balances may move by in those epochs, as in the honest core quorum.
        (StakeFall.windowTerm preset *
            (2 * ((C \ H).card + config.CORE_SIZE.toNat) + H.card + 3 * N) +
          3 * (Cred + openingSurplus (⟨.pq, x⟩ : ForkedBeaconState preset)) +
          (Pen + Par + positionsDeficit (⟨.pq, x⟩ : ForkedBeaconState preset))) ≤
      stake (weightAt x) H)
    {first last nextFirst nextLast : BeaconState preset .pq} {after : ForkedBeaconState preset}
    -- A run leads from the end of the leak run to `first`.
    (lead : Run config .bls ⟨.pq, x⟩ ⟨.pq, first⟩)
    -- The run of the first epoch goes from `first` to `last`.
    (epochRun : Run config .bls ⟨.pq, first⟩ ⟨.pq, last⟩)
    -- It stays in one epoch.
    (sameEpoch : getCurrentEpoch first = getCurrentEpoch last)
    -- That is the epoch after the end of the leak run.
    (epochLast : (getCurrentEpoch last).toNat = (getCurrentEpoch x).toNat + 1)
    -- It ends at the last slot of that epoch.
    (lastSlot : (last.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- Its last state reads `root` as the block root of its epoch.
    {root : Root} (rootOk : getBlockRoot last (getCurrentEpoch last) = .ok root)
    {committees : List (Array ValidatorIndex)}
    -- These are the committees of its last slot.
    (committeesOk : (List.range (getCommitteeCountPerSlot last (getCurrentEpoch last)).toNat).mapM
      (fun position => getBeaconCommittee last last.slot position.toUInt64) = .ok committees)
    -- Its blocks hold a vote at `root` of each honest core member outside those committees.
    (included : ∀ v ∈ honest, v ∈ justificationVoters last (getCurrentEpoch last) →
      v ∉ committees.flatMap Array.toList →
      epochRun.IncludesTargetVote { epoch := getCurrentEpoch last, root } v)
    -- The slot step at its last slot starts the next epoch.
    (advanced : advanceSlotAcross config .bls ⟨.pq, last⟩ = .ok ⟨.pq, nextFirst⟩)
    -- The run of the next epoch goes from the state after that step to `nextLast`.
    (nextRun : Run config .bls ⟨.pq, nextFirst⟩ ⟨.pq, nextLast⟩)
    -- It stays in that next epoch.
    (nextSame : getCurrentEpoch nextFirst = getCurrentEpoch nextLast)
    -- It ends at the last slot of the next epoch.
    (nextLastSlot : (nextLast.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0)
    -- Its last state reads `nextRoot` as the block root of its epoch.
    {nextRoot : Root} (nextRootOk : getBlockRoot nextLast (getCurrentEpoch nextLast) = .ok nextRoot)
    {nextCommittees : List (Array ValidatorIndex)}
    -- These are the committees of its last slot.
    (nextCommitteesOk : (List.range
        (getCommitteeCountPerSlot nextLast (getCurrentEpoch nextLast)).toNat).mapM
      (fun position => getBeaconCommittee nextLast nextLast.slot position.toUInt64) =
        .ok nextCommittees)
    -- Its blocks hold a vote at `nextRoot` of each honest core member outside them.
    (nextIncluded : ∀ v ∈ honest, v ∈ justificationVoters nextLast (getCurrentEpoch nextLast) →
      v ∉ nextCommittees.flatMap Array.toList →
      nextRun.IncludesTargetVote { epoch := getCurrentEpoch nextLast, root := nextRoot } v)
    -- No honest validator is slashed in its last state.
    (unslashed : HonestUnslashed honest nextLast)
    -- The slot step at its last slot ends the next epoch.
    (nextAdvanced : advanceSlotAcross config .bls ⟨.pq, nextLast⟩ = .ok after) :
    -- Then some state of the leak run does not leak, or the finalized epoch rises in it.
    (∃ t < epochs, isInInactivityLeak (states t) ≠ .ok true ∨
      (states t).finalizedCheckpoint.epoch < (slotted t).finalizedCheckpoint.epoch) ∨
    -- Or at some transition no member of the next epoch's core is still active two epochs on.
    (∃ t < epochs, ∃ (w : Epoch) (previous : AttestingSet preset),
      w.toNat = (getCurrentEpoch (states t)).toNat + 2 ∧
      getAttestingSet (states t) (Nat.le_refl _) (w - 1) = .ok previous ∧
      ∀ index ∈ previous.core.data.toList, ∀ validator,
        (slotted t).validators.data[index.toNat]? = some validator →
          isActiveValidator validator w = false) ∨
    -- Or the first epoch at `root` is finalized after the slot step that ends the next epoch.
    after.state.finalizedCheckpoint = { epoch := getCurrentEpoch last, root } :=
  finalized_of_leakRun_included_pq_of_coreCredits caps raised lookahead three seedLookahead apart
    bands twoSlots aligned biasPos quotientPos leakRun atEnd genesis shared coreEq honestEq others
    room credits.core penalties partials active slotCount strong lead epochRun sameEpoch epochLast
    lastSlot rootOk committeesOk included advanced nextRun nextSame nextLastSlot nextRootOk
    nextCommitteesOk nextIncluded unslashed nextAdvanced

end EthLib.Consensus
