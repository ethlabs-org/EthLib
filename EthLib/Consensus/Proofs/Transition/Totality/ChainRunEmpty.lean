module

public import EthLib.Consensus.Proofs.Transition.Totality.BuilderRegistrations
public import EthLib.Consensus.Proofs.Transition.Totality.CandidateDraws
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRunWide
public import EthLib.Consensus.Proofs.Transition.Totality.StatesSized
-- The proofs use the private epoch lemmas and the private numbers of a scenario.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRun
-- The proofs use the private square roots and rewards of the wide chain.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRunWide
-- The proofs use the private balance of a flag that no validator holds.
import all EthLib.Consensus.Proofs.Transition.Totality.PqQuietRun
-- The proofs use the private reads of the attesting set of the epoch before the upgrade.
import all EthLib.Consensus.Proofs.Transition.FfgSlackActive

/-!
# Proofs: the empty slots after a chain need few conditions

After the last block of a chain no one signs, so few epoch ends read a signer.

The end of the last block's epoch reads the signers of the epoch before it.

The next end reads those of the last block's epoch, and no later end reads any.

The first epoch of Izar is special, since the upgrade empties the attesting set before it.

So a chain whose last block is before Izar needs no stake floor at Izar.

The mainnet forms cover 4441 epochs from 48 million ETH, as `ChainRunWide` does.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {config : Config} {checks : SignatureChecks}

/-! ## What the history of a chain keeps -/

section History

variable {preset : Preset} {limits : BlockLimits} {least count : Nat} {spent : ChainSpend}

/-- Before Izar, a chain keeps the indices of its state inside their registries. -/
theorem UpgradeIndicesInside.of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (held : first.fork < .izar → UpgradeIndicesInside first.state) :
    last.fork < .izar → UpgradeIndicesInside last.state := by
  induction steps with
  | refl => exact held
  | tail _ step ih =>
    cases step with
    | slot ok => exact UpgradeIndicesInside.advanceSlotAcross ih ok
    | block _ _ _ ok => exact fun early => (ih early).applySignedBlock early ok

/-- A chain keeps the bound on the builder registrations of Heze. -/
theorem builderRegistrationsBounded_of_chainSteps {bound : Nat}
    {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (held : BuilderRegistrationsBounded bound first) : BuilderRegistrationsBounded bound last := by
  induction steps with
  | refl => exact held
  | tail _ step ih => exact step.builderRegistrationsBounded ih

/-- A history of bounded blocks is a run of steps of a chain. -/
theorem ScenarioChainAboveFloor.chainSteps {forked reached : ForkedBeaconState Preset.mainnet}
    (chain : ScenarioChainAboveFloor config limits least checks forked count spent reached) :
    Relation.ReflTransGen (ChainStep config checks) forked reached := by
  induction chain with
  | start => exact .refl
  | block _ _ _ _ _ ok ih => exact ih.trans (stateTransitionAcross_chainSteps ok)

end History

/-! ## The epoch end of the upgrade's own epoch -/

section Previous

variable {preset : Preset} {fork : Fork}

/-- From PQ, each successful read of the previous epoch's attesting set gives the empty set. -/
private def PreviousSetEmpty (state : BeaconState preset fork) : Prop :=
  ∀ (pq : .pq ≤ fork) {set : AttestingSet preset},
    getAttestingSet state pq (getPreviousEpoch state) = .ok set →
      set = .empty (getPreviousEpoch state)

/-- From epoch 1 the previous epoch is the current one less one. -/
private theorem getPreviousEpoch_eq_sub {state : BeaconState preset fork}
    (positive : 0 < (getCurrentEpoch state).toNat) :
    getPreviousEpoch state = getCurrentEpoch state - 1 := by
  unfold getPreviousEpoch Uint64.saturatingSub
  split
  · rfl
  · rename_i low
    -- An epoch that is positive and at most 1 is 1.
    have one : getCurrentEpoch state = 1 := UInt64.toNat_inj.mp (by
      have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp low)
      simp only [UInt64.toNat_one] at this ⊢
      omega)
    rw [one]
    rfl

/-- A slot that crosses into PQ starts an epoch, and leaves the set of the epoch before empty. -/
private theorem PreviousSetEmpty.of_crossing {forked next : ForkedBeaconState preset}
    (slots : 0 < preset.SLOTS_PER_EPOCH.toNat)
    (computed : advanceSlotAcross config checks forked = .ok next)
    (early : forked.fork < .pq) (pq : .pq ≤ next.fork) :
    (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 ∧
      PreviousSetEmpty next.state := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  have slotEq := advanceSlot_slot advancedOk
  have due : upgradeDue config (⟨forked.fork, advanced⟩ : ForkedBeaconState preset) = true := by
    by_contra not
    rw [processUpgrades_of_not_due (Bool.eq_false_iff.mpr not), Except.ok.injEq] at upgraded
    subst upgraded
    exact absurd pq (Nat.not_le_of_lt early)
  have boundary : (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 := by
    simp only [upgradeDue, Bool.and_eq_true, beq_iff_eq] at due
    have := congrArg UInt64.toNat due.1
    rwa [UInt64.toNat_mod, slotEq] at this
  refine ⟨boundary, fun pq' set read => ?_⟩
  have positive : 0 < (getCurrentEpoch next.state).toNat := by
    rw [getCurrentEpoch_toNat, processUpgrades_slot upgraded]
    change 0 < advanced.slot.toNat / _
    rw [slotEq]
    exact Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero boundary)) slots
  rw [getPreviousEpoch_eq_sub positive] at read ⊢
  exact processUpgrades_previousSet upgraded early pq' read

/-- From PQ, a slot inside an epoch leaves the set of the previous epoch empty. -/
private theorem PreviousSetEmpty.of_advanceSlotAcross {forked next : ForkedBeaconState preset}
    (empty : PreviousSetEmpty forked.state) (pq : .pq ≤ forked.fork)
    (computed : advanceSlotAcross config checks forked = .ok next)
    (same : (getCurrentEpoch next.state).toNat = (getCurrentEpoch forked.state).toNat) :
    PreviousSetEmpty next.state := by
  obtain ⟨fork, state⟩ := forked
  obtain rfl := fork_eq_pq pq
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  rw [processUpgrades_of_not_due (by simp [upgradeDue, Config.nextConsensusFork]), Except.ok.injEq]
    at upgraded
  subst upgraded
  have current : getCurrentEpoch advanced = getCurrentEpoch state := UInt64.toNat_inj.mp same
  have previous : getPreviousEpoch advanced = getPreviousEpoch state := by
    simp only [getPreviousEpoch, current]
  intro _ set read
  dsimp only at read ⊢
  rw [previous] at read ⊢
  exact empty (Nat.le_refl _) (read_before_slot advancedOk (getPreviousEpoch_le state) read)

/-- The caching of a slot leaves the set of the previous epoch empty. -/
private theorem PreviousSetEmpty.of_processSlot {state cached : BeaconState preset fork}
    (empty : PreviousSetEmpty state) (computed : processSlot state = .ok cached) :
    PreviousSetEmpty cached := by
  obtain ⟨_, rfl⟩ := processSlot_ok computed
  exact empty

/-- With an empty set for the previous epoch, no validator holds a flag of that epoch. -/
private theorem PreviousSetEmpty.participating {state : BeaconState preset fork}
    (empty : PreviousSetEmpty state) (pq : .pq ≤ fork) {altair : .altair ≤ fork} {flag : UInt64}
    {indices : List ValidatorIndex}
    (listed : getUnslashedParticipatingIndices state altair flag (getPreviousEpoch state) =
      .ok indices) : indices = [] := by
  obtain ⟨active, read⟩ : ∃ active,
      getActiveValidatorIndicesChecked state (getPreviousEpoch state) = .ok active := by
    unfold getUnslashedParticipatingIndices at listed
    dsimp only at listed
    split at listed
    · obtain ⟨active, read, -⟩ := bind_ok_iff.mp listed
      exact ⟨active, read⟩
    · cases listed
  have eq := getActiveValidatorIndicesChecked_ok read
  simp only [getActiveValidatorIndicesChecked, pq, ↓reduceDIte, bind_ok_iff, pure, Except.pure,
    Except.ok.injEq] at read
  obtain ⟨set, setOk, rfl⟩ := read
  obtain rfl := empty pq setOk
  have none : (AttestingSet.empty (preset := preset) (getPreviousEpoch state)).members = [] := by
    simp [AttestingSet.members, AttestingSet.empty]
  refine List.eq_nil_iff_forall_not_mem.mpr fun index member => ?_
  have := (mem_getUnslashedParticipatingIndices listed index member).1
  rw [← eq, none] at this
  exact absurd this (List.not_mem_nil)

end Previous

section Numbers

variable {start : RunStart} {step : BlockStep} {limits : BlockLimits}
  {budget epochs startEpoch least scale blocks : Nat} {last fork : Fork} {spent : ChainSpend}

/-- The end of the upgrade's own epoch meets its open inputs without any floor.

The set of the previous epoch is empty, so no signer counts and the orbit has no candidate. -/
private theorem ScenarioNumbers.epochOpen_of_previousSetEmpty (member : MainnetMember config)
    -- The numbers of the scenario.
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last)
    -- A state, and a chain that spent no more than its allowance.
    {state : BeaconState Preset.mainnet fork} (spentLe : spent ≤ step.allowance)
    -- The state keeps the facts of the chain with what it spent, after `blocks` blocks.
    (holds : ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
      blocks state)
    -- The current epoch is within the epochs of the chain.
    (within : (getCurrentEpoch state).toNat ≤ startEpoch + epochs)
    -- The state is at PQ or later.
    (pq : .pq ≤ fork)
    -- Each read of the attesting set of the previous epoch gives the empty set.
    (empty : PreviousSetEmpty state) :
    -- Then the state meets the open inputs of its epoch.
    PqEpochOpenAt config checks (start.spend spent) (step.spend spent) budget epochs state pq := by
  have cond := numbers.conditionsAt member |>.spend spentLe
  have run := holds.run cond within
  have summed := holds.bounded.effective_le run (by omega)
  have room := numbers.room
  obtain ⟨prev, total, per, prevOk, totalOk, perOk, head⟩ :=
    numbers.scoredHead (checks := checks) member spentLe holds within pq
  obtain rfl := empty pq prevOk
  -- The base reward total is at least one increment and within the budget.
  have budgeted := (getBaseRewardTotal_le_budget (holds.bounded.size_le.trans run.load.1)
    summed (by omega) totalOk).trans
      (max_le ((Nat.le_max_left _ _).trans run.effectiveStart) (Nat.le_refl _))
  have low : Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT ≤ total := by
    obtain ⟨other, otherOk, le, -⟩ := getTotalActiveStake_exists_ok
      (holds.bounded.size_le.trans run.load.1) (by omega : effectiveBalanceSum state < 2 ^ 64)
    have : getBaseRewardTotal config state = .ok other := by
      simpa only [getBaseRewardTotal, pq, ↓reduceIte] using otherOk
    exact Except.ok.inj (totalOk.symm.trans this) ▸ le
  have lowNat := UInt64.le_iff_toNat_le.mp low
  obtain ⟨per', perOk', perLe⟩ := getBaseRewardPerIncrement_le (preset := Preset.mainnet)
    (by decide) (by decide) low
  obtain rfl := Except.ok.inj (perOk.symm.trans perOk')
  have inputs : PqEpochSupplyInputs config checks budget step.epochOrbit state pq scale
      (AttestingSet.empty (preset := Preset.mainnet)
        (getPreviousEpoch state)).orbitCandidateCount.toNat
      (8192 * per.toNat) := by
    refine ⟨fun scored trace => ⟨(head scored trace).1,
      fun set read => ((head scored trace).2.1 set read).2.2⟩, 0, ?_, fun curve read => ?_⟩
    · intro flag indices weight base listed weighed based
      obtain rfl := empty.participating pq listed
      obtain rfl := Except.ok.inj (totalOk.symm.trans based)
      have one := getTotalBalance_nil weighed
      omega
    · obtain rfl := Except.ok.inj (read.symm.trans totalOk)
      -- The orbit has no candidate, and the slack is zero.
      have none : orbitIssuance (AttestingSet.empty (preset := Preset.mainnet)
          (getPreviousEpoch state)).orbitCandidateCount.toNat (8192 * per.toNat) = 0 := by
        simp [orbitIssuance, AttestingSet.empty]
      have issued : Preset.mainnet.pqSlackIssuance curve.toNat 0 ≤
          Preset.mainnet.epochIssuanceBeforeAltair budget := by
        have root := Nat.sqrt_le_sqrt budgeted
        change (64 * (curve.toNat.sqrt + 2) + 0 * _) * 56 / 64 ≤ 64 * (budget.sqrt + 2)
        omega
      rw [none, Nat.zero_min]
      omega
  have fit := numbers.fitAt member
  have horizon := numbers.horizonAt member
  have half := numbers.half
  have scaled : Preset.mainnet.baseRewardCeiling
        Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat * 26 < 2 ^ 38 * 64 ∧
      Preset.mainnet.rewardsCeilingPq budget scale
        Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat < 2 ^ 64 :=
    ⟨orbitDeltaFit_mainnet, numbers.scaled⟩
  rw [← capMaxAt_of_pq pq] at fit horizon half scaled
  refine ⟨_, _, _, ⟨fit, horizon, half, ?_, head, inputs.fits, ?_, scaled,
    fun _ => numbers.movedRoom member spentLe holds within pq inputs⟩⟩
  · -- The supply at the top of the chain is within the budget.
    rw [RunStart.chainTop_spend _ _ _ _ spentLe]
    have funded := numbers.conditions.run.supply_le_budget
    change _ + _ + _ + step.epochOrbit < _
    omega
  · -- With no signer each flag weighs one increment.
    intro total' per' based rated altair flag indices weight listed weighed
    obtain rfl := Except.ok.inj (totalOk.symm.trans based)
    obtain rfl := Except.ok.inj (perOk.symm.trans rated)
    obtain rfl := empty.participating pq listed
    have one := getTotalBalance_nil weighed
    have increments : (weight / Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT).toNat = 1 := by
      rw [UInt64.toNat_div, one]
      decide
    have weights : ∀ i, (participationFlagWeight fork i).toNat ≤ 26 := by
      cases fork <;> decide
    have ceiling := orbitDeltaFit_mainnet
    unfold Preset.baseRewardCeiling at ceiling
    rw [increments, Nat.mul_one, capMaxAt_of_pq pq]
    have product := Nat.mul_le_mul (Nat.mul_le_mul_left
      (Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
        Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat) perLe) (weights flag)
    exact Nat.lt_of_le_of_lt product (Nat.lt_trans ceiling (by decide))

/-! ## The empty slots -/

/-- Any mainnet schedule meets the three bounds of the upgrade, which read no fork epoch. -/
private theorem MainnetMember.izarBounds (member : MainnetMember config) :
    IzarUpgradeBounds Preset.mainnet config :=
  ⟨by decide, by decide, member.orbitSize ▸ by decide⟩

/-- On mainnet, enough active validators and searches that end give every draw. -/
private theorem MainnetMember.drawsEnd (member : MainnetMember config)
    {forked : ForkedBeaconState Preset.mainnet} {count : Nat}
    (enough : EnoughActiveAtEnds config checks forked count)
    (draws : DrawsEndOfCandidates config checks forked count) :
    DrawsEnd config checks forked count :=
  .of_candidates seedLookaheadLonger_mainnet (by decide) (member.orbitSize ▸ by decide)
    enough.fill draws

/-- What a state keeps along the empty slots that follow the last block, at the state `origin`.

No one signs after the last block, so the records of signers empty in two epochs. -/
private structure EmptyRun (config : Config) (start : RunStart) (step : BlockStep)
    (budget startEpoch blocks first : Nat) (origin reached : ForkedBeaconState Preset.mainnet) :
    Prop where
  holds : ChainHolds config start step budget startEpoch blocks reached.state
  later : (getCurrentEpoch origin.state).toNat ≤ (getCurrentEpoch reached.state).toNat
  quietCurrent : (getCurrentEpoch origin.state).toNat < (getCurrentEpoch reached.state).toNat →
    QuietCurrent reached.state
  quiet : (getCurrentEpoch origin.state).toNat + 2 ≤ (getCurrentEpoch reached.state).toNat →
    Quiet reached.state
  -- The upgrade to Izar falls after the epoch of `origin`, when `origin` is before Izar.
  crossed : origin.fork < .pq → .pq ≤ reached.fork →
    (getCurrentEpoch origin.state).toNat < (getCurrentEpoch reached.state).toNat
  -- Until the next epoch ends, only the upgrade's own epoch can be from Izar.
  previous : origin.fork < .pq → .pq ≤ reached.fork →
    (getCurrentEpoch reached.state).toNat < (getCurrentEpoch origin.state).toNat + 2 →
      PreviousSetEmpty reached.state
  registered : BuilderRegistrationsBounded first reached

/-- A slot stays in its epoch or starts the next one. -/
private theorem advanceSlotAcross_epoch_cases {preset : Preset}
    {forked next : ForkedBeaconState preset}
    (computed : advanceSlotAcross config checks forked = .ok next) :
    (getCurrentEpoch next.state).toNat = (getCurrentEpoch forked.state).toNat +
      if (forked.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 then 1 else 0 := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, processUpgrades_slot upgraded]
  change advanced.slot.toNat / _ = _
  rw [advanceSlot_slot advancedOk, Nat.succ_div]
  simp only [Nat.dvd_iff_mod_eq_zero]

/-- One empty slot keeps what a state keeps along the empty slots. -/
private theorem EmptyRun.next {first : Nat} {origin forked next : ForkedBeaconState Preset.mainnet}
    (run : EmptyRun config start step budget startEpoch blocks first origin forked)
    (computed : advanceSlotAcross config checks forked = .ok next)
    (holds : ChainHolds config start step budget startEpoch blocks next.state) :
    EmptyRun config start step budget startEpoch blocks first origin next := by
  have moves := advanceSlotAcross_epoch_cases computed
  have later := run.later
  have forkLe : forked.fork ≤ next.fork := (ChainStep.slot computed).fork_le
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  have epochEq : getCurrentEpoch next.state = getCurrentEpoch advanced := by
    unfold getCurrentEpoch
    rw [processUpgrades_slot upgraded]
  have crossing : forked.fork < .pq → .pq ≤ next.fork →
      (forked.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0 ∧
        PreviousSetEmpty next.state :=
    fun early pq => PreviousSetEmpty.of_crossing (by decide) computed early pq
  refine ⟨holds, by omega, fun late => ?_, fun late => ?_, fun early pq => ?_,
    fun early pq soon => ?_, (ChainStep.slot computed).builderRegistrationsBounded run.registered⟩
  · refine QuietCurrent.of_processUpgrades (forked := ⟨forked.fork, advanced⟩) ?_ upgraded
    change QuietCurrent advanced
    by_cases same : (getCurrentEpoch next.state).toNat = (getCurrentEpoch forked.state).toNat
    · exact (run.quietCurrent (by omega)).of_advanceSlot advancedOk
    · exact advanceSlot_quietCurrent_of_lt advancedOk (by rw [← epochEq]; omega)
  · refine Quiet.of_processUpgrades (forked := ⟨forked.fork, advanced⟩) ?_ upgraded
    change Quiet advanced
    by_cases same : (getCurrentEpoch next.state).toNat = (getCurrentEpoch forked.state).toNat
    · exact (run.quiet (by omega)).of_advanceSlot advancedOk
    · split at moves
      · exact (run.quietCurrent (by omega)).quiet_of_advanceSlot_of_lt advancedOk
          (by rw [← epochEq]; omega)
      · omega
  · by_cases before : forked.fork < .pq
    · rw [ite_eq_left (crossing before pq).1] at moves
      omega
    · have := run.crossed early (Nat.le_of_not_lt before)
      omega
  · by_cases before : forked.fork < .pq
    · exact (crossing before pq).2
    · have late := Nat.le_of_not_lt before
      have := run.crossed early late
      exact (run.previous early late (by omega)).of_advanceSlotAcross late computed (by
        split at moves <;> omega)

/-- In the first two epochs of an advance, the epoch ends before PQ meet the condition on signers.

From Altair it says something only with less than 3 million ETH active (`signerStakeFloor`). -/
def SignersEarlyBelowFloor (config : Config) (checks : SignatureChecks)
    {preset : Preset} (forked : ForkedBeaconState preset) (count : Nat) : Prop :=
  ∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
    (getCurrentEpoch reached.state).toNat < (getCurrentEpoch forked.state).toNat + 2 →
    (reached.state.slot.toNat + 1) % preset.SLOTS_PER_EPOCH.toNat = 0 →
    ∀ cached, processSlot reached.state = .ok cached → reached.fork < .pq →
      SignersWithinActiveBelowFloor cached

/-- `SignersEarlyBeforePq` asks for the signers at any active stake, so it gives this condition. -/
theorem SignersEarlyBeforePq.belowFloor {preset : Preset} {forked : ForkedBeaconState preset}
    {count : Nat} (signers : SignersEarlyBeforePq config checks forked count) :
    SignersEarlyBelowFloor config checks forked count :=
  fun steps below reached reachedOk first boundary cached cachedOk early _ =>
    signers steps below reached reachedOk first boundary cached cachedOk early

/-- **After a chain of bounded blocks, the empty slots that follow need few conditions.**

They need the signers and the floors only in the epoch of the last block and the next one.

If the last block is before Izar they need no floor.

The sizes of the states, the epoch limit and the indices follow from the chain and its start.

`quietRun` is arithmetic at the top of the chain, for the epoch ends that read no signer. -/
private theorem processSlotsAcross_exists_ok_of_scenarioEmpty {count first : Nat}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    (member : MainnetMember config)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale reached.fork)
    (quietRun : PqRunConditions Preset.mainnet config
      (start.chainTop Preset.mainnet step epochs) budget epochs)
    (holds : ChainHolds config start step budget startEpoch blocks forked.state)
    (chain : ScenarioChainAboveFloor config limits least checks forked count spent reached)
    -- The chain spent no more than its allowance.
    (spentLe : spent ≤ step.allowance)
    -- The slot is after the slot of the state reached.
    (later : reached.state.slot < slot)
    -- The advance ends within the epochs of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs)
    -- A chain still before Altair must end within the epoch limit.
    (soon : reached.fork < .altair →
      startEpoch + epochs ≤ Preset.mainnet.epochLimitBeforeAltair)
    -- At a due upgrade from Heze, each stored index names an entry.
    (indices : IzarUpgradeIndices config checks reached (slot.toNat - reached.state.slot.toNat))
    -- At Heze the start has at most `2^64` builder registrations, beyond those of its past blocks.
    (registered : BuilderRegistrationsBounded first forked) (few : first ≤ 2 ^ 64)
    -- Before Izar, at the end of the epoch of the last block and of the next one.
    (signers : SignersEarlyBelowFloor config checks reached (slot.toNat - reached.state.slot.toNat))
    -- The same two epoch ends, if the last block is already at Izar.
    (floors : .pq ≤ reached.fork → ScenarioEndsFromAt config least checks reached
      (min (slot.toNat - reached.state.slot.toNat) (64 - reached.state.slot.toNat % 32)))
    (draws : DrawsEnd config checks reached (slot.toNat - reached.state.slot.toNat))
    (izarInputs : IzarUpgradeInputs config checks reached (slot.toNat - reached.state.slot.toNat)) :
    -- The slots up to `slot` succeed from the state reached.
    ∃ after, processSlotsAcross config checks reached slot = .ok after ∧
      -- The state after keeps the facts of the chain with what it spent, after all its blocks.
      ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch
        (blocks + count) after.state := by
  have lt := UInt64.lt_iff_toNat_lt.mp later
  have slots : Preset.mainnet.SLOTS_PER_EPOCH.toNat = 32 := by decide
  have cond := numbers.conditionsAt member |>.spend spentLe
  have reachedHolds := chain.holds member numbers (Nat.le_refl _) holds spentLe
    ((Nat.div_le_div_right lt.le).trans within)
  have startRun : EmptyRun config (start.spend spent) (step.spend spent) budget startEpoch
      (blocks + count) first reached reached :=
    ⟨reachedHolds, Nat.le_refl _, fun late => absurd late (Nat.lt_irrefl _), fun late => by omega,
      fun early pq => absurd pq (Nat.not_le_of_lt early),
      fun early pq => absurd pq (Nat.not_le_of_lt early),
      builderRegistrationsBounded_of_chainSteps chain.chainSteps registered⟩
  have ahead : reached.state.slot.toNat + (slot.toNat - reached.state.slot.toNat) = slot.toNat :=
    Nat.add_sub_cancel' lt.le
  obtain ⟨after, afterOk, afterRun⟩ := advanceSlotsAcross_of_step
    (config := config) (checks := checks)
    (Holds := EmptyRun config (start.spend spent) (step.spend spent) budget startEpoch
      (blocks + count) first reached)
    (Ahead := fun f =>
      ((getCurrentEpoch f.state).toNat < (getCurrentEpoch reached.state).toNat + 2 →
        (f.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → f.fork < .pq →
          SignersWithinActiveBelowFloor cached) ∧
      (.pq ≤ reached.fork →
        (getCurrentEpoch f.state).toNat < (getCurrentEpoch reached.state).toNat + 2 →
        ScenarioEndsFromAt config least checks f 1) ∧
      ((f.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0 →
        ∀ cached, processSlot f.state = .ok cached → EpochDrawsEnd config checks cached) ∧
      (∀ advanced, advanceSlot config checks f.state = .ok advanced →
        ∀ upgrading, UpgradesPass config checks ⟨f.fork, advanced⟩ upgrading →
          upgradeDue config upgrading = true → upgrading.fork ≠ .hegota →
            upgrading.fork ≠ .izar → UpgradeDrawsEnd upgrading) ∧
      IzarUpgradeIndicesAt config checks f ∧ IzarUpgradeInputsAt config checks f)
    (lastEpoch := startEpoch + epochs)
    (fun {f} run stepWithin ahead limit => by
      obtain ⟨stepSigners, stepFloors, stepDraws, stepUpgrades, stepIndices, stepInputs⟩ := ahead
      have here : (getCurrentEpoch f.state).toNat ≤ startEpoch + epochs := by
        rw [getCurrentEpoch_toNat]
        exact (Nat.div_le_div_right (Nat.le_succ _)).trans stepWithin
      have sized : .glamsterdam ≤ f.fork → Serialization.Ssz.SszType.Sized f.state := fun gloas =>
        run.holds.sized_of_gloas cond here gloas (run.registered.lt few)
      have signed : (f.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0 →
          ∀ cached, processSlot f.state = .ok cached → f.fork < .pq →
            SignersWithinActive cached ∨ StakeCovers budget
              (Preset.mainnet.epochIssuanceBeforeAltair budget + (step.spend spent).epochOrbit)
              cached := fun boundary cached cachedOk early => by
        by_cases first : (getCurrentEpoch f.state).toNat <
            (getCurrentEpoch reached.state).toNat + 2
        · exact numbers.signersOrStake (stepSigners first boundary cached cachedOk early)
        · obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
          exact .inl (run.quiet (by omega)).signers
      have aligned : IzarAlignment Preset.mainnet f.fork := by intro _; decide
      -- An epoch end from Izar meets its open inputs, or reads no signer.
      have pqEpoch : (f.state.slot.toNat + 1) % Preset.mainnet.SLOTS_PER_EPOCH.toNat = 0 →
          ∀ cached, processSlot f.state = .ok cached → ∀ pq : .pq ≤ f.fork,
            PqEpochOpenAt config checks (start.spend spent) (step.spend spent) budget epochs
                cached pq ∨
              (Quiet cached ∧ PqRunConditions Preset.mainnet config
                ((start.spend spent).chainTop Preset.mainnet (step.spend spent) epochs) budget
                epochs) := fun boundary cached cachedOk pq => by
        by_cases first : (getCurrentEpoch f.state).toNat <
            (getCurrentEpoch reached.state).toNat + 2
        · refine .inl ?_
          by_cases early : reached.fork < .pq
          · have cachedEpoch : (getCurrentEpoch cached).toNat =
                (getCurrentEpoch f.state).toNat := by
              rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, processSlot_slot cachedOk]
            exact numbers.epochOpen_of_previousSetEmpty member spentLe
              (run.holds.of_processSlot (by decide) cachedOk) (by omega) pq
              ((run.previous early pq first).of_processSlot cachedOk)
          · exact (stepFloors (Nat.le_of_not_lt early) first).aboveFloor.epochsOpen member
              numbers spentLe run.holds stepWithin 0 Nat.one_pos f rfl boundary cached cachedOk pq
        · refine .inr ⟨?_, by rwa [RunStart.chainTop_spend _ _ _ _ spentLe]⟩
          obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
          exact run.quiet (by omega)
      obtain ⟨next, nextOk⟩ := ChainHolds.advanceSlotAcross_exists_ok_quiet cond (Nat.le_refl _)
        run.holds sized stepWithin signed pqEpoch (fun _ => aligned) stepDraws stepUpgrades
        stepIndices stepInputs limit
      exact ⟨next, nextOk, run.next nextOk (ChainHolds.of_advanceSlotAcross_quiet cond
        (Nat.le_refl _) run.holds stepWithin signed
        (fun boundary cached cachedOk pq => (pqEpoch boundary cached cachedOk pq).elim
          (fun opened => .inr opened.supplyOpen) (fun quiet => .inl quiet.1))
        (fun _ => aligned) (fun _ => member.delays) (stepIndices.order nextOk) nextOk)⟩)
    (slot.toNat - reached.state.slot.toNat) startRun (by rwa [ahead])
    (fun k below f fOk => by
      have fSlot := advanceSlotsAcross_slot k fOk
      refine ⟨fun first boundary => signers k below f fOk first boundary,
        fun pq first => ?_, (draws k below f fOk).1, (draws k below f fOk).2,
        indices k below f fOk, izarInputs k below f fOk⟩
      -- The slots of those two epochs are the first `64 - s % 32`, from the slot `s`.
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, fSlot, slots] at first
      intro i one r rOk
      obtain rfl : i = 0 := by omega
      obtain rfl := Except.ok.inj (show Except.ok f = .ok r from rOk)
      exact floors pq k (by omega) f fOk)
    (fun early => by rw [ahead]; exact within.trans (soon early))
  refine ⟨after, ?_, afterRun.holds⟩
  have ensured : ensure (reached.state.slot < slot)
      (TransitionError.slotNotAfter slot reached.state.slot) = .ok () := ensure_ok_iff.mpr later
  simp only [processSlotsAcross, ensured, bind, Except.bind]
  exact afterOk

end Numbers

/-! ## Mainnet, from 48 million ETH -/

/-- At the top of the wide chain, the arithmetic of an epoch end that reads no signer holds.

The registry load there is 3,432,768, so an orbit seat has at most 3,353 candidates. -/
private theorem pqRunConditions_wide (startEpoch : Nat) :
    PqRunConditions Preset.mainnet Config.mainnet
      ((RunStart.mainnetWide startEpoch).chainTop Preset.mainnet BlockStep.pqMainnetWide 4441)
      (171 * 10 ^ 15) 4441 := by
  have numbers := scenarioNumbers_pqMainnetWide (startEpoch := 0) (by decide) .pq
  have load : ((RunStart.mainnetWide startEpoch).chainTop Preset.mainnet BlockStep.pqMainnetWide
      4441).load = 3432768 := by
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      RunStart.mainnetWide, BlockStep.pqMainnetWide, ChainSpend.add_load]
    decide
  have scale : ((RunStart.mainnetWide startEpoch).chainTop Preset.mainnet BlockStep.pqMainnetWide
      4441).orbitScale Config.mainnet = 3353 := by
    rw [RunStart.orbitScale, load]
    decide
  refine ⟨numbers.fit, numbers.horizon, numbers.half, ⟨orbitDeltaFit_mainnet, ?_⟩, ?_, by decide,
    ⟨by decide, by rw [load]; decide⟩, fun _ => ⟨by decide, by decide⟩⟩
  · rw [scale]
    simp only [Preset.rewardsCeilingPq, Preset.baseRewardCeiling, root_increment]
    decide
  · rw [load]
    simp only [RunStart.chainTop, RunStart.spend, RunStart.afterChain, RunStart.afterBlocks,
      RunStart.mainnetWide, BlockStep.pqMainnetWide, ChainSpend.add_deposits, chainBlocks_wide,
      issuance_wide, orbitIssuance, Preset.baseRewardCeiling, root_increment]
    decide

/-- The same arithmetic holds under any mainnet schedule, since it reads no fork epoch. -/
private theorem MainnetMember.quietRun (member : MainnetMember config) (startEpoch : Nat) :
    PqRunConditions Preset.mainnet config
      ((RunStart.mainnetWide startEpoch).chainTop Preset.mainnet BlockStep.pqMainnetWide 4441)
      (171 * 10 ^ 15) 4441 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := member
  have base := pqRunConditions_wide startEpoch
  exact { base with fit := { base.fit with } }

/-- Four facts of a start state before Izar that the upgrade and the size of the state read.

A reader can check each one on the state. -/
structure IzarUpgradeStart {preset : Preset} {fork : Fork} (state : BeaconState preset fork) :
    Prop where
  /-- From Gloas, each pending payment of a nonzero amount names a builder of the registry. -/
  payments : ∀ gloas : .glamsterdam ≤ fork,
    ∀ payment ∈ (state.builderPendingPayments gloas).elements.toArray,
      payment.withdrawal.amount ≠ 0 →
        payment.withdrawal.builderIndex.toNat < (state.builders gloas).data.size
  /-- At Heze, the target of each validator registration is in the registry. -/
  targets : ∀ heze : .hegota ≤ fork ∧ fork < .izar,
    ∀ registration ∈ (state.validatorPqRegistrations heze).data,
      registration.targetIndex.toNat < state.validators.data.size
  /-- From Electra, no validator has `2^64` Gwei or more queued in partial withdrawals. -/
  queued : ∀ (electra : .pectra ≤ fork) (index : ValidatorIndex),
    queuedPartialSum state electra index < 2 ^ 64
  /-- At Heze, there are at most `2^64` builder registrations. -/
  registrations : ∀ heze : .hegota ≤ fork ∧ fork < .izar,
    (state.builderPqRegistrations heze).data.size ≤ 2 ^ 64

/-- The facts of a chain and `IzarUpgradeStart` give every index that the upgrade reads. -/
theorem IzarUpgradeStart.inside {preset : Preset} {fork : Fork} {state : BeaconState preset fork}
    {start : RunStart} {step : BlockStep} {budget startEpoch blocks : Nat}
    (facts : IzarUpgradeStart state)
    (holds : ChainHolds config start step budget startEpoch blocks state) :
    UpgradeIndicesInside state where
  partials := holds.invariant.partialWithdrawalsInside
  payments := facts.payments
  registrations heze registration member := by
    -- The owner of a registration holds execution credentials, so it is in the registry.
    obtain ⟨_, found, -⟩ := (holds.registrations heze.1 heze.2).credentialed registration member
    exact ⟨(Array.getElem?_eq_some_iff.mp found).1, facts.targets heze registration member⟩
  consolidations := holds.shaped.inside
  locked := facts.queued

/-- **After a chain from any bounded start, the empty slots through the Izar upgrade succeed.**

It concludes what `processSlotsAcross_exists_ok_of_chain_pqMainnetWideScheduled` does.

That theorem's docstring gives the limits of the window and the epochs of the crossing.

This form takes less about the empty slots that follow the last block:

- The sizes of the states and the indices of the upgrade follow from the start state.
  Before Izar the start meets `IzarUpgradeStart`, four facts that a reader can check on it.
- The epoch limit asks something only of a chain whose last block is before Altair.
- The signers and the floors count only in the epoch of the last block and in the next one.
  No one signs in an empty slot, so later epoch ends read no signer.
- From Altair until Izar, the signers count only with less than 3 million ETH active.
  Above that floor the budget covers the rewards of any signers (`signerStakeFloor`).
- A last block before Izar needs no floor.
  Only the epoch of the upgrade can then end at Izar with a flag still set.
  The upgrade empties the attesting set of the epoch before it, so that end reads no signer either.

`enough` stays: from Izar, 32 unslashed validators must be active two epochs after each epoch end.

No rule keeps them, and exits booked before the upgrade can take effect at its third epoch.

`draws` stays: whether a weighted search ends depends on hashes.

Before Izar it also holds the need for active validators.

A proposer or sync committee draw needs one.

From Gloas each slot's payload committee needs a member, so an epoch needs `SLOTS_PER_EPOCH`.

`chain` takes the blocks up to the last one as accepted.

The theorem covers the crossing into Izar only when no block follows it.

`izarInputs` stays: registration is voluntary, and the draws of the upgrade depend on hashes.

`holds` bounds the start state, and `chain` keeps its conditions on the epochs between blocks.

There too it asks for the signers only below that floor. -/
theorem processSlotsAcross_exists_ok_of_chain_pqMainnetWideScheduled_of_start
    {startEpoch blocks count : Nat} {spent : ChainSpend}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    (scheduled : config.RescheduledFrom Config.mainnet)
    -- The chain starts at an epoch of at most 2^40.
    (early : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds config (RunStart.mainnetWide startEpoch)
      BlockStep.pqMainnetWide (171 * 10 ^ 15) startEpoch blocks forked.state)
    -- Before Izar, four facts of the start state, each of which a reader can check.
    (facts : forked.fork < .izar → IzarUpgradeStart forked.state)
    (chain : ScenarioChainAboveFloor config BlockLimits.mainnetWide (16 * 10 ^ 9) checks forked
      count spent reached)
    -- The chain spent no more than its allowance.
    (spentLe : spent ≤ BlockStep.pqMainnetWide.allowance)
    -- The slot is after the slot of the state reached.
    (later : reached.state.slot < slot)
    -- The advance ends at most 4441 epochs past the first epoch of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 4441)
    -- A chain whose last block is before Altair must start early, for the penalties to fit.
    (soon : reached.fork < .altair → startEpoch ≤ 1995559)
    -- Before Izar, at the end of the epoch of the last block and of the next one.
    (signers : SignersEarlyBelowFloor config checks reached (slot.toNat - reached.state.slot.toNat))
    -- The same two epoch ends, only if the last block is already at Izar.
    (floors : .pq ≤ reached.fork → ScenarioEndsFromAt config (16 * 10 ^ 9) checks reached
      (min (slot.toNat - reached.state.slot.toNat) (64 - reached.state.slot.toNat % 32)))
    -- From Izar, 32 unslashed validators are active two epochs after each epoch end.
    (enough : EnoughActiveAtEnds config checks reached (slot.toNat - reached.state.slot.toNat))
    -- Each search that has a validator to pick ends, which depends on hashes.
    (draws : DrawsEndOfCandidates config checks reached (slot.toNat - reached.state.slot.toNat))
    (izarInputs : IzarUpgradeInputs config checks reached (slot.toNat - reached.state.slot.toNat)) :
    -- The slots up to `slot` succeed from the state reached.
    ∃ after, processSlotsAcross config checks reached slot = .ok after ∧
      -- The state after keeps the facts of the chain with what it spent, after all its blocks.
      ChainHolds config ((RunStart.mainnetWide startEpoch).spend spent)
        (BlockStep.pqMainnetWide.spend spent) (171 * 10 ^ 15) startEpoch (blocks + count)
        after.state := by
  have member : MainnetMember config := scheduled
  exact processSlotsAcross_exists_ok_of_scenarioEmpty member
    (scenarioNumbers_pqMainnetWide early reached.fork) (member.quietRun startEpoch) holds chain
    spentLe later within
    (fun before => (Nat.add_le_add_right (soon before) 4441).trans
      Preset.epochLimitBeforeAltair_mainnet)
    (.of_start (UpgradeIndicesInside.of_chainSteps chain.chainSteps
      fun before => (facts before).inside holds) member.izarBounds)
    (fun heze => ((facts heze.2).registrations heze).trans (Nat.le_add_right _ _))
    (Nat.le_refl _) signers floors (member.drawsEnd enough draws) izarInputs

/-- **After a mainnet chain, the empty slots of the wide window succeed under fewer conditions.**

It concludes what `processSlotsAcross_exists_ok_of_chain_pqMainnetWide` does.

`Config.mainnet` has no Izar date, so no upgrade to Izar is due and a chain at Izar starts there.

For a chain at Izar, `registrations`, `soon` and `signers` say nothing.

What stays then is `enough`, `draws` and the floors at the first two epoch ends. -/
theorem processSlotsAcross_exists_ok_of_chain_pqMainnetWide_of_start
    {startEpoch blocks count : Nat} {spent : ChainSpend}
    {forked reached : ForkedBeaconState Preset.mainnet} {slot : Slot}
    -- The chain starts at an epoch of at most 2^40.
    (early : startEpoch ≤ 2 ^ 40)
    (holds : ChainHolds Config.mainnet (RunStart.mainnetWide startEpoch)
      BlockStep.pqMainnetWide (171 * 10 ^ 15) startEpoch blocks forked.state)
    -- At Heze, the start state has at most `2^64` builder registrations.
    (registrations : ∀ heze : .hegota ≤ forked.fork ∧ forked.fork < .izar,
      (forked.state.builderPqRegistrations heze).data.size ≤ 2 ^ 64)
    (chain : ScenarioChainAboveFloor Config.mainnet BlockLimits.mainnetWide (16 * 10 ^ 9) checks
      forked count spent reached)
    -- The chain spent no more than its allowance.
    (spentLe : spent ≤ BlockStep.pqMainnetWide.allowance)
    -- The slot is after the slot of the state reached.
    (later : reached.state.slot < slot)
    -- The advance ends at most 4441 epochs past the first epoch of the chain.
    (within : slot.toNat / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + 4441)
    -- A chain whose last block is before Altair must start early, for the penalties to fit.
    (soon : reached.fork < .altair → startEpoch ≤ 1995559)
    -- Before Izar, at the end of the epoch of the last block and of the next one.
    (signers : SignersEarlyBelowFloor Config.mainnet checks reached
      (slot.toNat - reached.state.slot.toNat))
    -- The same two epoch ends, for a chain at Izar.
    (floors : .pq ≤ reached.fork → ScenarioEndsFrom (16 * 10 ^ 9) checks reached
      (min (slot.toNat - reached.state.slot.toNat) (64 - reached.state.slot.toNat % 32)))
    -- From Izar, 32 unslashed validators are active two epochs after each epoch end.
    (enough : EnoughActiveAtEnds Config.mainnet checks reached
      (slot.toNat - reached.state.slot.toNat))
    -- Each search that has a validator to pick ends, which depends on hashes.
    (draws : DrawsEndOfCandidates Config.mainnet checks reached
      (slot.toNat - reached.state.slot.toNat)) :
    -- The slots up to `slot` succeed from the state reached.
    ∃ after, processSlotsAcross Config.mainnet checks reached slot = .ok after ∧
      -- The state after keeps the facts of the chain with what it spent, after all its blocks.
      ChainHolds Config.mainnet ((RunStart.mainnetWide startEpoch).spend spent)
        (BlockStep.pqMainnetWide.spend spent) (171 * 10 ^ 15) startEpoch (blocks + count)
        after.state :=
  processSlotsAcross_exists_ok_of_scenarioEmpty .mainnet
    (scenarioNumbers_pqMainnetWide early reached.fork) (MainnetMember.mainnet.quietRun startEpoch)
    holds chain spentLe later within
    (fun before => (Nat.add_le_add_right (soon before) 4441).trans
      Preset.epochLimitBeforeAltair_mainnet)
    (IzarUpgradeIndices.mainnet checks reached _)
    (fun heze => (registrations heze).trans (Nat.le_add_right _ _)) (Nat.le_refl _) signers floors
    (MainnetMember.mainnet.drawsEnd enough draws) (IzarUpgradeInputs.mainnet checks reached _)

end EthLib.Consensus
