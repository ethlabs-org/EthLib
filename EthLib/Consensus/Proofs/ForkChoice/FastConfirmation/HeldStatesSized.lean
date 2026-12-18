module

public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun

/-!
# Proofs: the states that a held honest state reaches are sized

`ChainHolds.sized` proves `SszType.Sized` for a PQ state of a chain, from its run bounds.

`ChainHolds.statesSized` gives `StatesSized` along a run of slots, which `advance` reads.

`Run.blockCount_le_headerSlot` bounds the blocks of a run by the rise of the header slot.
-/

-- From Gloas, EIP-7688 makes twelve lists of the state progressive, with no limit in their type.
--
-- A root mixes in the count of each one as a 256-bit word, so `Sized` asks each below `2^256`.

@[expose] public section

namespace EthLib.Consensus

open Base Serialization.Ssz

variable {preset : Preset} {fork : Fork} {config : Config}

/-- A progressive list of elements with bounded counts is sized when its count fits the word. -/
theorem commitmentSized_progressiveList {element : Desc} {limit : Option Nat}
    {values : List Value} (fitted : Fits (.progressiveList element limit) (.seq values))
    (count : values.length < 2 ^ 256) (bounded : element.countsBounded = true) :
    CommitmentSized (.progressiveList element limit) (.seq values) := by
  cases fitted with
  | progressiveList _ each =>
    exact .progressiveList count fun value member =>
      commitmentSized_of_countsBounded bounded (each value member)

/-- **From PQ, a state whose twelve progressive lists count below `2^256` is sized.**

Its other fields have types that bound their counts. -/
theorem BeaconState.sized_of_counts [LawfulSszProjection (BeaconState preset fork)]
    {state : BeaconState preset fork} (pq : .pq ≤ fork)
    (counts : state.validators.data.size < 2 ^ 256 ∧ state.balances.data.size < 2 ^ 256 ∧
      (state.previousEpochParticipation (Nat.le_trans (by decide) pq)).data.size < 2 ^ 256 ∧
      (state.currentEpochParticipation (Nat.le_trans (by decide) pq)).data.size < 2 ^ 256 ∧
      (state.inactivityScores (Nat.le_trans (by decide) pq)).data.size < 2 ^ 256 ∧
      (state.pendingDeposits (Nat.le_trans (by decide) pq)).data.size < 2 ^ 256 ∧
      (state.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.size < 2 ^ 256 ∧
      (state.pendingConsolidations (Nat.le_trans (by decide) pq)).data.size < 2 ^ 256 ∧
      (state.builders (Nat.le_trans (by decide) pq)).data.size < 2 ^ 256 ∧
      (state.builderPendingWithdrawals (Nat.le_trans (by decide) pq)).data.size < 2 ^ 256 ∧
      (state.validatorPreregistrations (Nat.le_trans (by decide) pq)).data.size < 2 ^ 256 ∧
      (state.builderPreregistrations (Nat.le_trans (by decide) pq)).data.size < 2 ^ 256) :
    SszType.Sized state := by
  have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have heze : Fork.hegota ≤ fork := Nat.le_trans (by decide) pq
  have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) pq
  have bellatrix : Fork.bellatrix ≤ fork := Nat.le_trans (by decide) pq
  have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) pq
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  have fulu : Fork.fusaka ≤ fork := Nat.le_trans (by decide) pq
  have n1 : ¬fork < Fork.altair := Nat.not_lt_of_le altair
  have n6 : ¬fork < Fork.glamsterdam := Nat.not_lt_of_le gloas
  have n7 : ¬fork < Fork.hegota := Nat.not_lt_of_le heze
  have n8 : ¬fork < Fork.pq := Nat.not_lt_of_le pq
  have izar : Fork.izar ≤ fork := Nat.le_trans (by decide) pq
  have n9 : ¬fork < Fork.izar := Nat.not_lt_of_le izar
  have bound : ∀ x : UInt64, x.toNat <
      115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
    fun x => Nat.lt_of_lt_of_le (UInt64.toNat_lt x) (by decide)
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := counts
  -- The state is a progressive container: each field is sized, by its type or by its count.
  have fit := LawfulSszProjection.fits state
  unfold SszType.Sized SszType.desc SszType.toValue BeaconState.instSszType
    SszType.forkContainer at fit ⊢
  simp only [gloas, ↓reduceIte, SszType.progressiveContainer] at fit ⊢
  cases fit with
  | progressiveContainer _ each =>
    refine .progressiveContainer fun pair member => ?_
    by_cases bounded : pair.1.countsBounded = true
    · exact commitmentSized_of_countsBounded bounded (each pair member)
    · have fitted := each pair member
      simp only [SszFields.descs, SszFields.toValues, gloas, heze, pq, altair, bellatrix, capella,
        electra, fulu, izar, n1, n6, n7, n8, n9, and_false, ↓reduceIte, ↓reduceDIte,
        List.zip_cons_cons, List.mem_cons] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | member
      -- A field whose type bounds its counts contradicts `bounded`; the rest are the twelve lists.
      all_goals first
        | (exfalso; apply bounded; dsimp only
           first
           | decide
           | (simp [SszType.desc, Desc.countsBounded, Desc.allCountsBounded, SszFields.descs,
              Desc.uint64, bound, gloas]; done))
        | (dsimp only at fitted ⊢
           simp only [SszType.desc, SszType.toValue, gloas, ↓reduceIte] at fitted ⊢
           refine commitmentSized_progressiveList fitted ?_ ?_
           · simpa using ‹_ < 2 ^ 256›
           · first
             | decide
             | (rw [Validator.sszAt, ite_eq_left pq]; decide)
             | (rw [Validator.sszAt, ite_eq_left izar]; decide)
             | (rw [Builder.sszAt, ite_eq_left pq]; decide)
             | (rw [Builder.sszAt, ite_eq_left izar]; decide))

/-- **From PQ, a state of a chain is sized.**

Each of its twelve progressive lists has a count below `2^256`.

Its other fields have types that bound their counts. -/
theorem ChainHolds.sized [LawfulSszProjection (BeaconState preset fork)] {start : RunStart}
    {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    {state : BeaconState preset fork}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (holds : ChainHolds config start step budget startEpoch blocks state)
    (counted : (getCurrentEpoch state).toNat ≤ startEpoch + epochs) (pq : .pq ≤ fork) :
    SszType.Sized state := by
  have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have heze : Fork.hegota ≤ fork := Nat.le_trans (by decide) pq
  have altair : Fork.altair ≤ fork := Nat.le_trans (by decide) pq
  have bellatrix : Fork.bellatrix ≤ fork := Nat.le_trans (by decide) pq
  have capella : Fork.shapella ≤ fork := Nat.le_trans (by decide) pq
  have electra : Fork.pectra ≤ fork := Nat.le_trans (by decide) pq
  have fulu : Fork.fusaka ≤ fork := Nat.le_trans (by decide) pq
  have n1 : ¬fork < Fork.altair := Nat.not_lt_of_le altair
  have n6 : ¬fork < Fork.glamsterdam := Nat.not_lt_of_le gloas
  have n7 : ¬fork < Fork.hegota := Nat.not_lt_of_le heze
  have n8 : ¬fork < Fork.pq := Nat.not_lt_of_le pq
  have izar : Fork.izar ≤ fork := Nat.le_trans (by decide) pq
  have n9 : ¬fork < Fork.izar := Nat.not_lt_of_le izar
  have bound : ∀ x : UInt64, x.toNat <
      115792089237316195423570985008687907853269984665640564039457584007913129639936 :=
    fun x => Nat.lt_of_lt_of_le (UInt64.toNat_lt x) (by decide)
  -- The counts of the twelve progressive lists.
  --
  -- The registry has at most `2^64` validators.
  --
  -- The balances, the flags and the scores have one entry for each validator.
  --
  -- The pending deposits are within the registry load, at most `2^40` on the chain.
  --
  -- The pending partial withdrawals and consolidations are within their `UInt64` limits.
  --
  -- The builders, their pending withdrawals and the preregistrations are within their run bounds.
  --
  -- Those bounds are sums and products of `UInt64` values and the load.
  have wide : (2 : Nat) ^ 64 < 2 ^ 256 := by decide
  have run := holds.bounded
  have load := (holds.run conditions counted).load.2.2
  have registry : state.validators.data.size ≤ 2 ^ 64 := holds.invariant.registryIndexable
  have balances := holds.invariant.balancesMatch
  have participation := holds.shaped.participationMatches altair
  have scores := holds.shaped.inactivityScoresMatch altair
  have deposits : (state.pendingDeposits electra).data.size ≤ 2 ^ 40 := by
    have weighted := run.load
    have := one_le_registryLoadFactor fork
    have := Nat.le_mul_of_pos_left (registryLoad state) (show 0 < registryLoadFactor fork by omega)
    unfold registryLoad at *
    simp only [electra, ↓reduceDIte] at *
    omega
  have partials := run.partialWithdrawals electra
  have consolidations := run.consolidationQueue electra
  have epoch := UInt64.toNat_lt (getCurrentEpoch state)
  have slotLt := UInt64.toNat_lt state.latestBlockHeader.slot
  have spe := UInt64.toNat_lt preset.SLOTS_PER_EPOCH
  have builders := run.builders gloas
  have withdrawals := run.builderWithdrawals gloas
  have validatorPreregistrations := run.validatorPreregistrations (Nat.le_trans (by decide) pq)
  have builderPreregistrations := run.builderPreregistrations (Nat.le_trans (by decide) pq)
  have elapsed : (getCurrentEpoch state).toNat - startEpoch < 2 ^ 64 := by omega
  have released := Nat.mul_lt_mul_of_lt_of_lt elapsed spe
  have requested := Nat.mul_le_mul (Nat.le_of_lt (UInt64.toNat_lt
    preset.MAX_BUILDER_DEPOSIT_REQUESTS_PER_PAYLOAD)) (show state.latestBlockHeader.slot.toNat + 1 ≤
      2 ^ 64 by omega)
  have startWithdrawals := UInt64.toNat_lt (start.afterChain step blocks
    ((getCurrentEpoch state).toNat - startEpoch)).builderWithdrawals
  have startBuilders := UInt64.toNat_lt (start.afterChain step blocks
    ((getCurrentEpoch state).toNat - startEpoch)).builders
  have startValidatorPreregistrations := UInt64.toNat_lt (start.afterChain step blocks
    ((getCurrentEpoch state).toNat - startEpoch)).validatorPreregistrations
  have startBuilderPreregistrations := UInt64.toNat_lt (start.afterChain step blocks
    ((getCurrentEpoch state).toNat - startEpoch)).builderPreregistrations
  have preregistrationLimit := UInt64.toNat_lt preset.PREREGISTRATIONS_LIMIT
  simp only [show Fork.izar ≤ fork from Nat.le_trans (by decide) pq, ↓reduceIte] at withdrawals
  have := Nat.max_lt.mpr ⟨startValidatorPreregistrations, preregistrationLimit⟩
  have := Nat.max_lt.mpr ⟨startBuilderPreregistrations, preregistrationLimit⟩
  have counts : state.validators.data.size < 2 ^ 256 ∧ state.balances.data.size < 2 ^ 256 ∧
      (state.previousEpochParticipation altair).data.size < 2 ^ 256 ∧
      (state.currentEpochParticipation altair).data.size < 2 ^ 256 ∧
      (state.inactivityScores altair).data.size < 2 ^ 256 ∧
      (state.pendingDeposits electra).data.size < 2 ^ 256 ∧
      (state.pendingPartialWithdrawals electra).data.size < 2 ^ 256 ∧
      (state.pendingConsolidations electra).data.size < 2 ^ 256 ∧
      (state.builders gloas).data.size < 2 ^ 256 ∧
      (state.builderPendingWithdrawals gloas).data.size < 2 ^ 256 ∧
      (state.validatorPreregistrations (Nat.le_trans (by decide) pq)).data.size < 2 ^ 256 ∧
      (state.builderPreregistrations (Nat.le_trans (by decide) pq)).data.size < 2 ^ 256 := by
    have := UInt64.toNat_lt preset.PENDING_PARTIAL_WITHDRAWALS_LIMIT
    have := UInt64.toNat_lt preset.PENDING_CONSOLIDATIONS_LIMIT
    unfold BeaconState.RegistryIndexable BalancesMatch at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  exact BeaconState.sized_of_counts pq counts

/-- From PQ, the slot advances of a state of a chain keep the facts of the chain.

The advances stay within the chain's epochs, and each epoch end meets the open supply input. -/
theorem ChainHolds.of_advanceSlotsAcross_pq {checks : SignatureChecks} {start : RunStart}
    {step : BlockStep} {budget epochs lastEpoch startEpoch blocks : Nat}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (delays : config.UpgradeDelayFits) :
    ∀ (count : Nat) {forked : ForkedBeaconState preset}, .pq ≤ forked.fork →
      ChainHolds config start step budget startEpoch blocks forked.state →
      (forked.state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs →
      PqEpochSupplyOpen config checks budget step.epochOrbit forked count →
      ∀ reached, advanceSlotsAcross config checks count forked = .ok reached →
        .pq ≤ reached.fork ∧ ChainHolds config start step budget startEpoch blocks reached.state
  | 0, _, pq, holds, _, _, _, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨pq, holds⟩
  | count + 1, forked, pq, holds, within, supply, reached, computed => by
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp computed
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp nextOk
    have nextSlot : next.state.slot.toNat = forked.state.slot.toNat + 1 := by
      rw [processUpgrades_slot upgraded]
      exact advanceSlot_slot advancedOk
    have nextPq : .pq ≤ next.fork :=
      Nat.le_trans pq (processUpgrades_fork_le (forked := ⟨forked.fork, advanced⟩) upgraded)
    -- From PQ the signers say nothing, and the epoch end reads the open supply input.
    have nextHolds := ChainHolds.of_advanceSlotAcross conditions fits holds
      ((Nat.div_le_div_right (by omega)).trans within)
      (fun _ _ _ early => absurd pq (Nat.not_le_of_lt early))
      (fun boundary cached cachedOk pq' =>
        supply 0 (Nat.succ_pos _) forked rfl boundary cached cachedOk pq')
      (fun _ => delays) nextOk
    refine ChainHolds.of_advanceSlotsAcross_pq conditions fits delays count nextPq nextHolds
      (by rw [nextSlot, Nat.add_assoc, Nat.add_comm 1 count]; exact within) ?_ reached rest
    intro steps below later laterOk
    refine supply (steps + 1) (by omega) later ?_
    simp only [advanceSlotsAcross, nextOk, bind, Except.bind]
    exact laterOk

/-- **From PQ, the states that a run of slots from a state of a chain reaches are sized.**

The run stays within the chain's epochs, and each epoch end meets the open supply input. -/
theorem ChainHolds.statesSized [∀ fork, LawfulSszProjection (BeaconState preset fork)]
    {checks : SignatureChecks} {start : RunStart} {step : BlockStep}
    {budget epochs lastEpoch startEpoch blocks count : Nat} {state : BeaconState preset fork}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch) (delays : config.UpgradeDelayFits)
    (holds : ChainHolds config start step budget startEpoch blocks state) (pq : .pq ≤ fork)
    (within : (state.slot.toNat + count) / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    (supply : PqEpochSupplyOpen config checks budget step.epochOrbit ⟨fork, state⟩ count) :
    StatesSized config checks ⟨fork, state⟩ count := by
  intro steps below reached reachedOk _
  have reachedSlot := advanceSlotsAcross_slot steps reachedOk
  simp only at reachedSlot
  obtain ⟨reachedPq, reachedHolds⟩ := ChainHolds.of_advanceSlotsAcross_pq conditions fits delays
    steps pq holds ((Nat.div_le_div_right
      (show state.slot.toNat + steps ≤ state.slot.toNat + count by omega)).trans within)
    (fun later lower => supply later (by omega)) reached reachedOk
  refine reachedHolds.sized conditions ?_ reachedPq
  rw [getCurrentEpoch_toNat, reachedSlot]
  exact (Nat.div_le_div_right (by omega)).trans within

/-- From Gloas, a slot keeps the slot of the latest block header and stays from Gloas. -/
theorem advanceSlotAcross_headerSlot {checks : SignatureChecks}
    {forked next : ForkedBeaconState preset} (gloas : .glamsterdam ≤ forked.fork)
    (computed : advanceSlotAcross config checks forked = .ok next) :
    .glamsterdam ≤ next.fork ∧
      next.state.latestBlockHeader.slot = forked.state.latestBlockHeader.slot := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  -- The slot writes only the state root of the header, and the epoch keeps the header.
  have advancedSlot : advanced.latestBlockHeader.slot = forked.state.latestBlockHeader.slot := by
    simp only [advanceSlot, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at advancedOk
    obtain ⟨_, -, cached, cachedOk, ended, endedOk, rfl⟩ := advancedOk
    have cachedSlot : cached.latestBlockHeader.slot = forked.state.latestBlockHeader.slot := by
      obtain ⟨_, _, written⟩ := processSlot_latestBlockHeader cachedOk
      rw [written]
      split <;> rfl
    unfold epochIfLast at endedOk
    split at endedOk
    · rw [(processEpoch_lists endedOk).2.2.2 (Nat.le_trans (by decide) gloas), cachedSlot]
    · simp only [pure, Except.pure, Except.ok.injEq] at endedOk
      rw [← endedOk, cachedSlot]
  -- From Gloas the upgrades are to Heze, which carries the header, and to PQ.
  refine processUpgrades_induction (property := fun upgrading =>
      .glamsterdam ≤ upgrading.fork ∧
        upgrading.state.latestBlockHeader.slot = forked.state.latestBlockHeader.slot)
    (forked := ⟨forked.fork, advanced⟩) (fun {pre post} holds stepOk => ?_)
    ⟨gloas, advancedSlot⟩ upgraded
  obtain ⟨preGloas, preSlot⟩ := holds
  refine ⟨Nat.le_trans preGloas (Nat.le_of_lt post.property), ?_⟩
  obtain ⟨fork, state⟩ := pre
  cases fork
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at stepOk
    obtain ⟨_, upgradedOk, rfl⟩ := stepOk
    obtain rfl := upgradeToHeze_ok_iff.mp upgradedOk
    exact preSlot
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at stepOk
    obtain ⟨_, upgradedOk, rfl⟩ := stepOk
    exact (upgradeToIzar_lists upgradedOk).1.trans preSlot
  case izar =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at stepOk
    obtain ⟨_, upgradedOk, rfl⟩ := stepOk
    have carry := upgradeToPq_carry upgradedOk
    simp only [carry]
    exact preSlot
  all_goals first
    | (exfalso; revert preGloas; dsimp only; decide)
    | (simp only [upgradeNext] at stepOk; cases stepOk)

/-- **From Gloas, the blocks of a run are at most the rise of the slot of the latest header.**

Each block raises that slot by at least one, and each slot keeps it.

So the header slot at the start plus the blocks is at most the header slot at the end. -/
theorem Run.blockCount_le_headerSlot {checks : SignatureChecks}
    {first last : ForkedBeaconState preset} (gloas : .glamsterdam ≤ first.fork)
    (run : Run config checks first last) :
    first.state.latestBlockHeader.slot.toNat + run.blockCount ≤
      last.state.latestBlockHeader.slot.toNat := by
  suffices both : .glamsterdam ≤ last.fork ∧
      first.state.latestBlockHeader.slot.toNat + run.blockCount ≤
        last.state.latestBlockHeader.slot.toNat from both.2
  induction run with
  | nil => exact ⟨gloas, by simp [Run.blockCount]⟩
  | snoc pre step held =>
    obtain ⟨middleGloas, counted⟩ := held
    cases step with
    | slot ok =>
      obtain ⟨nextGloas, same⟩ := advanceSlotAcross_headerSlot middleGloas ok
      refine ⟨nextGloas, ?_⟩
      simp only [Run.blockCount, same]
      exact counted
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have rise := (processBlock_lists middleGloas blockRun.processedOk).2
      refine ⟨middleGloas, ?_⟩
      simp only [Run.blockCount, ApplySignedBlockRun.result] at counted ⊢
      omega

end EthLib.Consensus
