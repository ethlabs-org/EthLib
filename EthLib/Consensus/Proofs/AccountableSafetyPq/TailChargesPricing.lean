module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalancePricing
public import EthLib.Consensus.Proofs.AccountableSafetyPq.OrbitBalanceScenario
public import EthLib.Consensus.Proofs.Transition.SlashedExit
public import EthLib.Consensus.Proofs.Transition.EffectiveRiseCredits
import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowExits

/-!
# Proofs: the remaining tail balance charges from PQ, priced a priori

The tail pricing prices the parts of the tail balance charges that the penalty bound left open.

A reference key slashed in the tail pays its flag and inactivity debits and its slashing falls.

The penalty bound prices the debits.

A slashing operation lowers a key it newly slashes by its effective balance over the quotient.

It does so once per key.

The proportional penalty falls half a slashings vector after the slashing, outside a short tail.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Internal

variable {preset : Preset} {config : Config}

/-- Whether an event newly slashes position `j`: unslashed before it and slashed after it. -/
def newlySlashedBy (j : Nat) (e : DirectSafety.BalanceEvent preset) : Bool :=
  !(e.before.state.validators.data[j]?.map (·.slashed)).getD true &&
    (e.after.state.validators.data[j]?.map (·.slashed)).getD false

/-- The slashing falls at `j` of some events: what their slashing events take from `j`. -/
def slashingFalls (j : Nat) (events : List (DirectSafety.BalanceEvent preset)) : Nat :=
  ((events.filter fun e => e.source = .slashings).map (StakeFall.penaltyFall j)).sum

theorem slashingFalls_append (j : Nat) (one two : List (DirectSafety.BalanceEvent preset)) :
    slashingFalls j (one ++ two) = slashingFalls j one + slashingFalls j two := by
  simp [slashingFalls, List.filter_append, List.map_append, List.sum_append]

open DirectSafety in
/-- From PQ, a slot records nothing, or the epoch replay of its cached state, across an epoch.

The replay is the one of the stages before the payments. -/
theorem slot_events_pq_before {checks : SignatureChecks} {z y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok y) (pq : .pq ≤ z.fork)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events) :
    events = [] ∨ ∃ (cached middle : BeaconState preset z.fork),
      processSlot z.state = .ok cached ∧
      epochBalanceReplay (config := config) (checks := checks) cached = .ok (middle, events) ∧
      epochBeforePayments config checks cached = .ok middle := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  have yEq : y = ⟨z.fork, advanced⟩ := processUpgrades_eq_of_pq pq upgraded
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps advancedOk
  have crossed := StakeFall.upgradeBalanceReplay_of_pq (config := config) (checks := checks)
    (s := ⟨z.fork, advanced⟩) pq
  subst yEq
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨last, epochOk⟩ | ⟨inside, _⟩
  · obtain ⟨middle, -, recorded, replayOk, -, -, -, beforeOk⟩ :=
      epochBalanceReplay_result_before run.cached run.epoched epochOk
    have stepEvents := Step.balanceEvents_epoch_slot ok run.cachedOk run.liftedNextOk last replayOk
      advancedOk crossed
    have eventsEq := Except.ok.inj (replayed.symm.trans stepEvents)
    subst eventsEq
    exact .inr ⟨run.cached, middle, run.cachedOk, by rw [List.append_nil]; exact replayOk,
      beforeOk⟩
  · left
    have stepEvents : (Step.slot ok).balanceEvents = .ok [] := by
      simp [Step.balanceEvents, run.cachedOk, run.liftedNextOk, inside, advancedOk, crossed,
        pure, Except.pure, bind, Except.bind]
    exact Except.ok.inj (replayed.symm.trans stepEvents)

/-- A withdrawable epoch half a slashings vector past the current epoch's bound is not yet due. -/
theorem not_due_of_withdrawable {epoch start : Epoch} {w : Validator}
    (lower : start.toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat ≤ w.withdrawableEpoch.toNat)
    (short : epoch.toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      start.toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat) :
    ¬ SlashingPenaltyDue preset epoch w := by
  intro due
  have equal := congrArg UInt64.toNat due.2
  rw [UInt64.toNat_add] at equal
  have bounded := Nat.mod_le (epoch.toNat +
    (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat) (2 ^ 64)
  omega

open DirectSafety in
/-- **From PQ, a slot's slashing events take nothing from a position unslashed at `x`.**

The slot follows a run from `x`, and its epoch is short of `x`'s by half a slashings vector.

A position unslashed at `x` and slashed later is withdrawable a slashings vector after `x`.

So its delayed penalty is not yet due. -/
theorem slot_slashingFalls_zero {checks : SignatureChecks} {x m n : ForkedBeaconState preset}
    (pre : Run config checks x m) (ok : advanceSlotAcross config checks m = .ok n)
    (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events)
    {j : Nat} {v : Validator} (atX : x.state.validators.data[j]? = some v)
    (unslashed : v.slashed = false)
    (short : (getCurrentEpoch m.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat) :
    slashingFalls j events = 0 := by
  have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  have electra : .pectra ≤ m.fork := Nat.le_trans (by decide) pqM
  rcases slot_events_pq_before ok pqM replayed with rfl | ⟨cached, middle, cachedOk, replayOk,
    beforeOk⟩
  · rfl
  obtain ⟨reset, deposited, epoch, -, -, split⟩ := funding_epoch_site beforeOk replayOk
  have recordedSources := replayRewards_sources (by simp) epoch.replay
  -- The epoch's stages before the slashings keep the slot.
  have fixed : EpochTrace (EpochStage.action config checks)
      [.justification, .inactivity, .rewards, .registry] cached epoch.registered :=
    .cons (EpochStage.action_cases.mpr epoch.justifiedOk) <|
      .cons (EpochStage.action_cases.mpr epoch.scoredOk) <|
      .cons (EpochStage.action_cases.mpr epoch.rewardedOk) <|
      .cons (EpochStage.action_cases.mpr epoch.registeredOk) .nil
  have slot : epoch.registered.slot = cached.slot := by
    refine fixed.transport (fun a b => b.slot = a.slot) (fun _ => rfl)
      (fun {a b c} (one : b.slot = a.slot) (two : c.slot = b.slot) => two.trans one) ?_
    intro k member a b computed
    have edge := EpochStage.action_cases.mp computed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).2.2.2.2
    · exact (edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).2.2.2.2
    · exact (frame_processRewardsAndPenalties edge).slot
    · exact (frame_processRegistryUpdates edge).slot
  have cachedSlot : cached.slot = m.state.slot := (frame_processSlot cachedOk).slot
  have cacheStep : CapStep config m.state cached := by
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact CapStep.data
  -- The run starts at PQ, so it does not cross into Izar.
  have uncrossed := CapStep.run pre caps fun early _ =>
    absurd (Nat.le_trans (by decide) pq) (Nat.not_le_of_lt early)
  have span := (uncrossed.1.trans cacheStep).trans (CapStep.epochTrace fixed)
  have notDue : ∀ w, epoch.registered.validators.data[j]? = some w →
      ¬ SlashingPenaltyDue preset (getCurrentEpoch epoch.registered) w := by
    intro w found
    cases flag : w.slashed
    · exact fun due => by simp [SlashingPenaltyDue, flag] at due
    · have lower := ((span.withdrawal j v w atX found).2 delay unslashed flag).2
      have epochEq : getCurrentEpoch epoch.registered = getCurrentEpoch m.state := by
        simp only [getCurrentEpoch, slot, cachedSlot]
      rw [epochEq]
      exact not_due_of_withdrawable lower short
  have kept := processSlashings_keeps_of_not_due electra epoch.slashedOk j notDue
  rw [split]
  simp only [slashingFalls, List.filter_append, List.map_append, List.sum_append]
  have recordedZero : ((epoch.recorded.filter fun e => e.source = .slashings).map
      (StakeFall.penaltyFall j)).sum = 0 := by
    rw [List.filter_eq_nil_iff.mpr fun e member same => by
      rcases recordedSources e member with s | s | s <;> simp_all]
    rfl
  rw [recordedZero]
  split <;> simp [StakeFall.penaltyFall, kept]

/-- Events that pass a filter, each charged only when it marks, cost at most a charge a mark. -/
theorem sum_filter_le_countP {α : Type} (l : List α) (p : α → Bool) (f : α → Nat)
    (marks : α → Bool) (c : Nat) (each : ∀ e ∈ l, p e = true → f e ≤ cond (marks e) c 0) :
    ((l.filter p).map f).sum ≤ l.countP marks * c := by
  induction l with
  | nil => simp
  | cons e rest ih =>
    have restLe := ih fun e' member => each e' (List.mem_cons_of_mem e member)
    simp only [List.filter_cons, List.countP_cons]
    by_cases kept : p e = true
    · have one := each e List.mem_cons_self kept
      simp only [kept, ↓reduceIte, List.map_cons, List.sum_cons]
      cases hm : marks e
      · simp only [hm, Bool.cond_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at one ⊢
        omega
      · simp only [hm, Bool.cond_true, ↓reduceIte, Nat.add_mul, Nat.one_mul] at one ⊢
        omega
    · simp only [kept, Bool.false_eq_true, ↓reduceIte]
      exact restLe.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

open DirectSafety in
/-- **From Gloas, a block's slashing events take from `j` at most one charge, if they slash it.**

The charge `c` bounds `j`'s effective balance at the block's start over the slashing quotient. -/
theorem block_slashingFalls_le {checks : SignatureChecks} {fork : Fork}
    {s t : BeaconState preset fork} {engine : ExecutionEngine preset fork}
    {signed : SignedBeaconBlock preset fork} {due : upgradeDue config ⟨fork, s⟩ = false}
    {ok : applySignedBlock config checks engine s signed true = .ok t}
    (pq : .pq ≤ fork) (holds : Invariant s)
    {events : List (BalanceEvent preset)}
    (replayed : (Step.block engine signed due ok).balanceEvents = .ok events)
    {j : Nat} (fits : j < 2 ^ 64) {c : Nat}
    (charge : effectiveAt ⟨fork, s⟩ j /
      (EthLib.Consensus.parameters preset fork).MIN_SLASHING_PENALTY_QUOTIENT.toNat ≤ c) :
    slashingFalls j events ≤ events.countP (newlySlashedBy j) * c := by
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  have sites := (Step.block engine signed due ok).balanceEvents_slashings_any_fork holds replayed
  have falls := Step.block_balanceEvents_slashingFall_gloas gloas replayed
  apply sum_filter_le_countP
  intro e member source
  have source' : e.source = .slashings := by simpa using source
  obtain ⟨⟨fork', a, b, later, before, after, operation⟩, -⟩ := sites e member source'
  have electra' : .pectra ≤ fork' := Nat.le_trans electra later
  -- Each operation keeps `j` unless it slashes it, and keeps the registry's size.
  have kept : KeptUnlessSlashed j a b ∧ b.validators.data.size = a.validators.data.size := by
    rcases operation with done | ⟨_, done⟩ | ⟨_, done⟩
    · refine ⟨.of_processSlashings electra' done j, ?_⟩
      simp only [processSlashings, electra', ↓reduceIte, bind_ok_iff] at done
      obtain ⟨_, _, _, _, _, _, _, _, fold⟩ := done
      rw [(foldlM_applySlashingPenaltyElectra_keeps fold).1]
    · exact ⟨.of_processProposerSlashing done j, (sameSizes_processProposerSlashing done).1⟩
    · exact ⟨.of_processAttesterSlashing done j, (sameSizes_processAttesterSlashing done).1⟩
  have index : (UInt64.ofNat j).toNat = j := UInt64.toNat_ofNat_of_lt' fits
  have bound := falls e member source'
  rcases e with ⟨tag, start, finish, credit, debit⟩
  dsimp only at before after source' bound ⊢
  subst before
  subst after
  simp only [StakeFall.penaltyFall, source', or_true, ↓reduceIte, newlySlashedBy]
  by_cases flagged : (b.validators.data[j]?.map (·.slashed)).getD false = true
  · cases found : a.validators.data[j]? with
    | none =>
      -- The event keeps the registry's size, so `j` is in it before the event too.
      exfalso
      cases located : b.validators.data[j]? with
      | none => simp [located] at flagged
      | some w =>
        have inside := (Array.getElem?_eq_some_iff.mp located).1
        rw [kept.2] at inside
        rw [Array.getElem?_eq_none_iff] at found
        omega
    | some v =>
      have bound := bound (UInt64.ofNat j) v (by rw [index]; exact found)
      rw [index] at bound
      simp only [flagged, Option.map_some, Option.getD_some, Bool.and_true]
      cases slashedV : v.slashed
      · simp only [slashedV, true_and, Bool.not_false, Bool.cond_true] at bound ⊢
        split at bound <;> omega
      · simp only [slashedV, Bool.true_eq_false, false_and, ↓reduceIte, Nat.add_zero,
          Bool.not_true, Bool.cond_false] at bound ⊢
        omega
  · -- Unslashed after the event, `j` keeps its balance.
    have open' : slashedFlagAt b j ≠ some true := by
      intro marked
      simp only [slashedFlagAt] at marked
      simp [marked] at flagged
    have le := kept.1.1 open'
    simp only [Bool.not_eq_true] at flagged
    simp only [flagged, Bool.and_false, Bool.cond_false]
    omega

open DirectSafety in
/-- **From PQ, a tail's slashing events take from `j` at most one charge, if the tail slashes it.**

The tail runs from `x`, on a run from genesis, and ends short of half a slashings vector.

Position `j` is unslashed at `x`.

The charge is `MAX_EFFECTIVE_BALANCE_IZAR / MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA`.

The count is that of `j`'s new slashings over the replay. -/
theorem Run.slashingFalls_le_countP {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (short : (getCurrentEpoch y.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    {j : Nat} {v : Validator} (atX : x.state.validators.data[j]? = some v)
    (unslashed : v.slashed = false) (fits : j < 2 ^ 64) :
    slashingFalls j events ≤ events.countP (newlySlashedBy j) *
      (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
        preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) := by
  induction tail generalizing events with
  | nil =>
    cases replayed
    simp [slashingFalls]
  | @snoc m n pre step ih =>
    have mn := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, rest⟩ := replayed
    have previous := ih (by omega) priorOk
    split at rest
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rest
      obtain ⟨added, addedOk, rfl⟩ := rest
      rw [slashingFalls_append, List.countP_append, Nat.add_mul]
      refine Nat.add_le_add previous ?_
      have reach := history.append pre
      have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
      cases step with
      | @block f s t engine signed due ok =>
        have electra : Fork.pectra ≤ f := Nat.le_trans (by decide) pqM
        apply block_slashingFalls_le pqM (reach.invariant genesis.invariant) addedOk fits
        -- Each effective balance on the run is at most the cap, at the quotient of PQ.
        have quotient : (EthLib.Consensus.parameters preset f).MIN_SLASHING_PENALTY_QUOTIENT =
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA := by
          simp [EthLib.Consensus.parameters, electra]
        rw [quotient]
        apply Nat.div_le_div_right
        unfold effectiveAt
        cases found : s.validators.data[j]? with
        | none => simp
        | some w =>
          have le := reach.effectiveBalance_capped genesis caps
            (fun _ => raised (Nat.le_trans (by decide) pq)) w (Array.mem_of_getElem? found)
          rw [capMaxAt_of_pq pqM] at le
          simpa using UInt64.le_iff_toNat_le.mp le
      | slot ok =>
        have zero := slot_slashingFalls_zero pre ok pq caps delay addedOk atX unslashed (by omega)
        rw [zero]
        exact Nat.zero_le _
    · cases rest
      exact previous

open DirectSafety DirectSafety.Apriori.Internal in
/-- A position's penalties are its penalty and inactivity debits and its slashing falls. -/
theorem penalties_eq_debits_add_slashingFalls (j : Nat) (events : List (BalanceEvent preset)) :
    StakeFall.penalties j events = (events.map (penaltyDebit j)).sum + slashingFalls j events := by
  induction events with
  | nil => rfl
  | cons e rest ih =>
    simp only [StakeFall.penalties, slashingFalls, List.map_cons, List.sum_cons,
      List.filter_cons] at ih ⊢
    rw [ih]
    by_cases source : e.source = .slashings
    · simp [source, StakeFall.penaltyFall, penaltyDebit]
      omega
    · simp only [source, decide_false, Bool.false_eq_true, ↓reduceIte]
      simp only [StakeFall.penaltyFall, penaltyDebit, source, or_false]
      omega

open DirectSafety DirectSafety.Apriori.Internal in
/-- **(2), from PQ: the penalties of positions unslashed at `x`, slashed or not by the end.**

The premises are those of `Run.penalties_sum_le`, with the positions unslashed at `x`.

The registry is indexable at each state that splits the tail, read from the run from genesis.

The tail ends short of half a slashings vector after `x`.

The penalties are `n` epoch prices plus one slashing charge per position newly slashed.

The charge is `MAX_EFFECTIVE_BALANCE_IZAR / MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA`. -/
theorem Run.penalties_sum_le_slashed {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (short : (getCurrentEpoch y.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) (S : Finset ValidatorIndex)
    (inside : ∀ v ∈ S, v.toNat < x.state.validators.data.size)
    (unslashed : ∀ v ∈ S, slashedFlagAt x.state v.toNat ≠ some true)
    {bound : Nat} (scored : ScoresAtMost bound x)
    {E O T U : Nat} (positive : 0 < T)
    (weight : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∑ v ∈ S, eligibleWeight m.state v.toNat ≤ E)
    (orbitLe : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set (S.image UInt64.toNat) ≤ O)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ v ∈ S, StakeFall.penalties v.toNat events ≤
      (epochAt y - epochAt x) *
          epochPenaltyPrice preset config E O T U bound (epochAt y - epochAt x) +
        (S.image UInt64.toNat ∩ newlySlashed x y).card *
          (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) := by
  have indexable : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → m.state.RegistryIndexable :=
    fun pre _ _ => ((history.append pre).invariant genesis.invariant).registryIndexable
  set c := preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
    preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat
  have wellFormed : AttestingSetsWellFormed x.state :=
    history.attestingSetsWellFormed lookahead
      (.of_lt (by rw [genesis.phase0]; decide) _)
  simp only [penalties_eq_debits_add_slashingFalls, Finset.sum_add_distrib]
  apply Nat.add_le_add
  · rw [sum_toNat_image S (fun j => (events.map (penaltyDebit j)).sum)]
    refine tail.penaltyDebits_priced pq lookahead replayed (S.image UInt64.toNat) ?_ wellFormed
      scored positive indexable ?_ orbitLe floor uplift
    · intro j member
      obtain ⟨v, chosen, rfl⟩ := Finset.mem_image.mp member
      exact inside v chosen
    · intro m toM rest same
      rw [← sum_toNat_image S (eligibleWeight m.state)]
      exact weight toM rest same
  · rw [sum_toNat_image S (fun j => slashingFalls j events)]
    obtain ⟨-, once⟩ := history.whistleblower_sites genesis tail pq caps raised replayed
    -- Each position pays at most one charge, and only if the tail newly slashes it.
    have each : ∀ j ∈ S.image UInt64.toNat,
        slashingFalls j events ≤ if j ∈ newlySlashed x y then c else 0 := by
      intro j member
      obtain ⟨v, chosen, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨w, found⟩ : ∃ w, x.state.validators.data[v.toNat]? = some w :=
        ⟨_, Array.getElem?_eq_getElem (inside v chosen)⟩
      have open' : w.slashed = false := by
        have := unslashed v chosen
        simp only [slashedFlagAt, found, Option.map_some, ne_eq, Option.some.injEq] at this
        simpa using this
      have falls := Run.slashingFalls_le_countP genesis history tail pq caps raised delay short
        replayed
        found open' v.toNat_lt
      have counted : events.countP (newlySlashedBy v.toNat) ≤
          if v.toNat ∈ newlySlashed x y then 1 else 0 := by
        have one := once v.toNat
        split
        · rename_i fresh
          exact one.trans (by split <;> omega)
        · rename_i old
          have unmarked : (!(x.state.validators.data[v.toNat]?.map (·.slashed)).getD false &&
              (y.state.validators.data[v.toNat]?.map (·.slashed)).getD false) = false := by
            cases marked : (!(x.state.validators.data[v.toNat]?.map (·.slashed)).getD false &&
                (y.state.validators.data[v.toNat]?.map (·.slashed)).getD false)
            · rfl
            · exfalso
              apply old
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, marked⟩
              by_contra outside
              simp [Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at marked
          simp only [unmarked, Bool.false_eq_true, ↓reduceIte] at one
          exact one
      refine falls.trans ?_
      split
      · rename_i fresh
        simp only [fresh, ↓reduceIte] at counted
        simpa using Nat.mul_le_mul_right c counted
      · rename_i old
        simp only [old, ↓reduceIte, Nat.le_zero] at counted
        rw [counted, Nat.zero_mul]
    refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.filter_mem_eq_inter]

/-- The price of the flag rewards of eligible weight `E` at base-reward total `T`, unscaled. -/
def flagRewardPrice (preset : Preset) (E T : Nat) : Nat :=
  ((participationFlagWeight .pq ⟨0, by decide⟩).toNat +
      (participationFlagWeight .pq ⟨1, by decide⟩).toNat +
      (participationFlagWeight .pq ⟨2, by decide⟩).toNat) *
    preset.BASE_REWARD_FACTOR.toNat * E / (WEIGHT_DENOMINATOR.toNat * T.sqrt)

/-- One epoch's reward price: every member once, and a member of the orbit `U - 1` more times. -/
def epochRewardPrice (preset : Preset) (E O T U : Nat) : Nat :=
  flagRewardPrice preset E T + (U - 1) * flagRewardPrice preset O T

open DirectSafety DirectSafety.Apriori.Internal in
/-- From PQ, a rewards pass credits nothing, or it read the base-reward total and the previous set.
-/
theorem replayRewards_credit_cases {f : Fork} (pq : .pq ≤ f) {state : BeaconState preset f}
    {rewarded : BalanceReplay preset f}
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded) :
    (∀ j, (rewarded.2.map (rewardCredit j)).sum = 0) ∨
      ∃ total set, getBaseRewardTotal config state = .ok total ∧
        getAttestingSet state pq (getPreviousEpoch state) = .ok set := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · left
    simp only [replayRewards, genesis, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
      at replayed
    subst replayed
    intro j
    rfl
  right
  obtain ⟨_, _, _, _, _, _, _, _, _, _, sourceOk, _, _, sourceScaled, -⟩ :=
    replayRewards_passes_orbit (Nat.le_trans (by decide) pq) genesis replayed
  obtain ⟨total, totalOk⟩ : ∃ total, getBaseRewardTotal config state = .ok total := by
    have read := sourceOk
    simp only [getFlagIndexDeltas, bind_ok_iff] at read
    obtain ⟨_, _, _, _, total, totalOk, _⟩ := read
    exact ⟨total, liftAccessor_ok.mp totalOk⟩
  simp only [OrbitScaled, pq, ↓reduceDIte] at sourceScaled
  unfold scaleOrbitDeltas at sourceScaled
  obtain ⟨set, setOk, -⟩ := bind_ok_iff.mp sourceScaled
  exact ⟨total, set, totalOk, liftAccessor_ok.mp setOk⟩

open DirectSafety DirectSafety.Apriori.Internal in
/-- **From PQ, a rewards pass's credits over `S`, priced by `E`, `O`, `T` and `U`.**

Every member earns its flag rewards once, and an orbit member `U - 1` more times. -/
theorem passRewards_le_priced {f : Fork} (pq : .pq ≤ f) {state : BeaconState preset f}
    (indexable : state.RegistryIndexable) (wellFormed : AttestingSetsWellFormed state)
    {set : AttestingSet preset}
    (read : getAttestingSet state pq (getPreviousEpoch state) = .ok set)
    {rewarded : BalanceReplay preset f}
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded) {total : Gwei}
    (active : getBaseRewardTotal config state = .ok total) (S : Finset Nat)
    (inside : ∀ j ∈ S, j < state.validators.data.size)
    {E O T U : Nat} (weight : ∑ j ∈ S, eligibleWeight state j ≤ E)
    (orbitLe : orbitWeight state set S ≤ O) (floor : T ≤ total.toNat)
    (positive : 0 < T) (uplift : set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ j ∈ S, (rewarded.2.map (rewardCredit j)).sum ≤ epochRewardPrice preset E O T U := by
  have kernel := passRewards_le_pq pq indexable wellFormed read replayed active S inside
  have forkPq := fork_eq_pq_of_le pq
  subst forkPq
  have rootLe : T.sqrt ≤ total.toNat.sqrt := Nat.sqrt_le_sqrt floor
  have rootPos : 0 < T.sqrt := Nat.sqrt_pos.mpr positive
  have denomPos : 0 < WEIGHT_DENOMINATOR.toNat * T.sqrt :=
    Nat.mul_pos (by decide) rootPos
  have price : ∀ {w W : Nat}, w ≤ W → ∀ c : Nat,
      c * w / (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt) ≤
        c * W / (WEIGHT_DENOMINATOR.toNat * T.sqrt) := fun le c =>
    (Nat.div_le_div_right (Nat.mul_le_mul_left c le)).trans
      (Nat.div_le_div_left (Nat.mul_le_mul_left _ rootLe) denomPos)
  unfold epochRewardPrice flagRewardPrice
  set c := ((participationFlagWeight Fork.pq ⟨0, by decide⟩).toNat +
    (participationFlagWeight Fork.pq ⟨1, by decide⟩).toNat +
    (participationFlagWeight Fork.pq ⟨2, by decide⟩).toNat) * preset.BASE_REWARD_FACTOR.toNat
  have flag := price weight c
  have orbitFlag := price orbitLe c
  unfold orbitWeight at orbitFlag
  have scaled : (set.orbitCandidateCount.toNat - set.orbit.data.size) *
      (c * (∑ j ∈ S, if j ∈ set.orbit.data.toList.map (·.toNat) then
          eligibleWeight state j else 0) /
        (WEIGHT_DENOMINATOR.toNat * total.toNat.sqrt)) / set.orbit.data.size ≤
      (U - 1) * (c * O / (WEIGHT_DENOMINATOR.toNat * T.sqrt)) := by
    rcases Nat.eq_zero_or_pos set.orbit.data.size with empty | seats
    · rw [empty, Nat.div_zero]
      exact Nat.zero_le _
    · refine Nat.div_le_of_le_mul ?_
      calc (set.orbitCandidateCount.toNat - set.orbit.data.size) * _
          ≤ ((U - 1) * set.orbit.data.size) * (c * O / (WEIGHT_DENOMINATOR.toNat * T.sqrt)) := by
            refine Nat.mul_le_mul ?_ orbitFlag
            rw [Nat.sub_mul, Nat.one_mul]
            omega
        _ = set.orbit.data.size * ((U - 1) * (c * O / (WEIGHT_DENOMINATOR.toNat * T.sqrt))) := by
            ring
  omega

open DirectSafety DirectSafety.Apriori.Internal in
/-- **From PQ, one epoch replay's reward credits over `S`, priced at the slot's start `u`.**

`E`, `O`, `T` and `U` are read at `u`: the pass reads the same validators, slot and attesting sets.
-/
theorem epochReplay_rewardCredits_priced {f : Fork} {checks : SignatureChecks} (pq : .pq ≤ f)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {u cached : BeaconState preset f} {post : BalanceReplay preset f}
    (cachedOk : processSlot u = .ok cached)
    (replayOk : epochBalanceReplay (config := config) (checks := checks) cached = .ok post)
    (wellFormed : AttestingSetsWellFormed u) (indexable : u.RegistryIndexable)
    (S : Finset Nat) (inside : ∀ j ∈ S, j < u.validators.data.size)
    {E O T U : Nat} (weight : ∑ j ∈ S, eligibleWeight u j ≤ E)
    (orbitLe : ∀ set, getAttestingSet u pq (getPreviousEpoch u) = .ok set →
      orbitWeight u set S ≤ O)
    (floor : ∀ total, getBaseRewardTotal config u = .ok total → T ≤ total.toNat)
    (positive : 0 < T)
    (uplift : ∀ set, getAttestingSet u pq (getPreviousEpoch u) = .ok set →
      set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ j ∈ S, (post.2.map (rewardCredit j)).sum ≤ epochRewardPrice preset E O T U := by
  have altair : .altair ≤ f := Nat.le_trans (by decide) pq
  obtain ⟨just, pass, rewarded, later, justified, updated, rewardedOk, split, laterSources,
    -⟩ := epochReplay_events altair (epochBalanceReplay_trace replayOk)
  obtain ⟨validators, slot, sets, wellKept, indexKept⟩ :=
    epochPass_kept lookahead cachedOk justified updated
  -- The later events record no reward credit.
  have laterZero : ∀ j, (later.map (rewardCredit j)).sum = 0 := fun j =>
    List.sum_eq_zero fun _ member => by
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
      simp only [rewardCredit]
      rcases laterSources e inside with s | s | s | ⟨_, s⟩ <;> simp [s]
  have total : ∑ j ∈ S, (post.2.map (rewardCredit j)).sum =
      ∑ j ∈ S, (rewarded.2.map (rewardCredit j)).sum := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [split, List.map_append, List.sum_append, laterZero, Nat.add_zero]
  rw [total]
  have passInside : ∀ j ∈ S, j < pass.validators.data.size := fun j member => by
    rw [validators]
    exact inside j member
  rcases replayRewards_credit_cases pq rewardedOk with quiet | ⟨totalGwei, set, totalOk, read⟩
  · rw [Finset.sum_eq_zero fun j _ => quiet j]
    exact Nat.zero_le _
  have previous : getPreviousEpoch pass = getPreviousEpoch u := by
    simp only [getPreviousEpoch, getCurrentEpoch, slot]
  have totalAtU : getBaseRewardTotal config u = .ok totalGwei := by
    rw [← totalOk]
    unfold getBaseRewardTotal getTotalActiveStake getTotalBalance getCurrentEpoch
    simp only [pq, ↓reduceIte]
    rw [validators, slot]
  have readAtU : getAttestingSet u pq (getPreviousEpoch u) = .ok set := by
    rw [← previous, ← sets.getAttestingSet_eq pq]
    exact read
  have weightAtPass : ∑ j ∈ S, eligibleWeight pass j ≤ E := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) weight
    simp only [eligibleWeight, previous, validators]
  have orbitAtPass : orbitWeight pass set S ≤ O := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) (orbitLe set readAtU)
    simp only [eligibleWeight, previous, validators]
  exact passRewards_le_priced pq (indexKept indexable) (wellKept wellFormed) read rewardedOk
    totalOk S passInside weightAtPass orbitAtPass (floor totalGwei totalAtU) positive
    (uplift set readAtU)

open DirectSafety in
/-- A rewards replay credits nothing at a position beyond its state's balances. -/
theorem replayRewards_creditAt_beyond {f : Fork} {state : BeaconState preset f}
    {rewarded : BalanceReplay preset f}
    (replayed : replayRewards (config := config) (state, []) = .ok rewarded) {j : Nat}
    (beyond : state.balances.data.size ≤ j) : ∀ e ∈ rewarded.2, StakeFall.creditAt j e = 0 := by
  have none : ∀ {s : BeaconState preset f}, s.balances.data.size ≤ j →
      actualBalanceAt ⟨f, s⟩ j = 0 := fun le => by
    simp [actualBalanceAt, Array.getElem?_eq_none le]
  refine (replayRewards_induction (config := config)
    (fun pre => pre.1.balances.data.size ≤ j ∧ ∀ e ∈ pre.2, StakeFall.creditAt j e = 0)
    (fun held ok => ?_) (fun _ held ok => ?_) ⟨beyond, by simp⟩ replayed).2
  · simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, after, afterOk, rfl⟩ := ok
    have sizes := (sameSizes_increaseBalance (liftAccessor_ok.mp afterOk)).2
    refine ⟨by rw [sizes]; exact held.1, fun e member => ?_⟩
    rcases List.mem_append.mp member with old | new
    · exact held.2 e old
    · obtain rfl := List.mem_singleton.mp new
      simp only [StakeFall.creditAt]
      rw [none (by rw [sizes]; exact held.1)]
      exact Nat.zero_sub _
  · simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
    obtain ⟨_, _, after, afterOk, rfl⟩ := ok
    have sizes := (sameSizes_decreaseBalance (liftAccessor_ok.mp afterOk)).2
    refine ⟨by rw [sizes]; exact held.1, fun e member => ?_⟩
    rcases List.mem_append.mp member with old | new
    · exact held.2 e old
    · obtain rfl := List.mem_singleton.mp new
      simp only [StakeFall.creditAt]
      rw [none (by rw [sizes]; exact held.1)]
      exact Nat.zero_sub _

open DirectSafety DirectSafety.Apriori.Internal in
/-- **`epochReplay_rewardCredits_priced` for any positions, with one balance per validator at `u`.**

A position outside the registry at `u` earns nothing from the rewards pass. -/
theorem epochReplay_rewardCredits_priced_of_matched {f : Fork} {checks : SignatureChecks}
    (pq : .pq ≤ f)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {u cached : BeaconState preset f} {post : BalanceReplay preset f}
    (cachedOk : processSlot u = .ok cached)
    (replayOk : epochBalanceReplay (config := config) (checks := checks) cached = .ok post)
    (wellFormed : AttestingSetsWellFormed u) (indexable : u.RegistryIndexable)
    (matched : BalancesMatch u) (S : Finset Nat)
    {E O T U : Nat} (weight : ∑ j ∈ S, eligibleWeight u j ≤ E)
    (orbitLe : ∀ set, getAttestingSet u pq (getPreviousEpoch u) = .ok set →
      orbitWeight u set S ≤ O)
    (floor : ∀ total, getBaseRewardTotal config u = .ok total → T ≤ total.toNat)
    (positive : 0 < T)
    (uplift : ∀ set, getAttestingSet u pq (getPreviousEpoch u) = .ok set →
      set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ j ∈ S, (post.2.map (rewardCredit j)).sum ≤ epochRewardPrice preset E O T U := by
  have altair : .altair ≤ f := Nat.le_trans (by decide) pq
  set S' := S.filter (· < u.validators.data.size)
  -- A position outside the registry at `u` earns nothing.
  have outside : ∀ j ∈ S, ¬ j < u.validators.data.size →
      (post.2.map (rewardCredit j)).sum = 0 := by
    intro j _ beyond
    obtain ⟨just, pass, rewarded, later, justified, updated, rewardedOk, split, laterSources,
      -⟩ := epochReplay_events altair (epochBalanceReplay_trace replayOk)
    have passBalances : pass.balances = u.balances := by
      rw [updated.balances_eq (by decide), justified.balances_eq (by decide)]
      obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
      rfl
    have zero := replayRewards_creditAt_beyond rewardedOk (j := j) (by
      rw [passBalances, matched]
      omega)
    refine List.sum_eq_zero fun _ member => ?_
    obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
    rw [split] at inside
    simp only [rewardCredit]
    split
    · rcases List.mem_append.mp inside with early | late
      · exact zero e early
      · rcases laterSources e late with s | s | s | ⟨_, s⟩ <;> simp_all
    · rfl
  have restrict : ∑ j ∈ S, (post.2.map (rewardCredit j)).sum =
      ∑ j ∈ S', (post.2.map (rewardCredit j)).sum := by
    rw [Finset.sum_filter_of_ne fun j member positive => by
      by_contra beyond
      exact positive (outside j member beyond)]
  rw [restrict]
  refine epochReplay_rewardCredits_priced pq lookahead cachedOk replayOk wellFormed indexable S'
    (fun j member => (Finset.mem_filter.mp member).2)
    ((Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)).trans weight)
    (fun set read => ?_) floor positive uplift
  refine le_trans ?_ (orbitLe set read)
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)

open DirectSafety DirectSafety.Apriori.Internal in
/-- The reward credits of some events to `S` are the credits to `S` of their reward events. -/
theorem sum_rewardCredit_eq (S : Finset Nat) (events : List (BalanceEvent preset)) :
    ∑ j ∈ S, (events.map (rewardCredit j)).sum =
      ((events.filter fun e => decide (e.source = .rewards)).map
        fun e => ∑ i ∈ S, StakeFall.creditAt i e).sum := by
  induction events with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih, List.filter_cons]
    by_cases source : e.source = .rewards
    · simp [source, rewardCredit, StakeFall.creditAt]
    · simp [source, rewardCredit]

open DirectSafety DirectSafety.Apriori.Internal in
/-- **From PQ, a run's reward credits over `S`: its blocks' rewards and one price per epoch.**

The premises at each state that splits the run are those of the penalty bound's penalty debits. -/
theorem Run.rewardCredits_le {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : run.balanceEvents high = .ok events)
    (S : Finset Nat) (wellFormed : AttestingSetsWellFormed x.state)
    {E O T U : Nat} (positive : 0 < T)
    (indexable : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest →
      m.state.RegistryIndexable ∧ BalancesMatch m.state)
    (weight : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest →
      ∑ j ∈ S, eligibleWeight m.state j ≤ E)
    (orbitLe : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set S ≤ O)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ j ∈ S, (events.map (rewardCredit j)).sum ≤
      Run.blockRewardCredits S run + (epochAt y - epochAt x) * epochRewardPrice preset E O T U := by
  induction run generalizing events with
  | nil =>
    cases replayed
    simp
  | @snoc m z pre step ih =>
    have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨earlier, earlierOk, last⟩ := replayed
    have prior := ih earlierOk (fun pre' rest' same => indexable pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => weight pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => orbitLe pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => floor pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => uplift pre' (rest'.snoc step)
      (by rw [same]; rfl))
    have grow : (epochAt m - epochAt x) * epochRewardPrice preset E O T U ≤
        (epochAt z - epochAt x) * epochRewardPrice preset E O T U :=
      Nat.mul_le_mul_right _ (by simp only [epochAt]; omega)
    have blocks : Run.blockRewardCredits S (pre.snoc step) =
        Run.blockRewardCredits S pre + Step.blockRewardCredits S step := rfl
    rw [blocks]
    split at last
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
      obtain ⟨added, addedOk, rfl⟩ := last
      simp only [List.map_append, List.sum_append, Finset.sum_add_distrib]
      cases step with
      | block engine signed due ok =>
        have equal : ∑ j ∈ S, (added.map (rewardCredit j)).sum =
            Step.blockRewardCredits S (Step.block engine signed due ok) := by
          rw [sum_rewardCredit_eq]
          simp only [Step.blockRewardCredits, addedOk, Except.toOption, Option.getD_some]
        rw [equal]
        omega
      | slot ok =>
        have zero : Step.blockRewardCredits S (Step.slot ok) = 0 := rfl
        rw [zero, Nat.add_zero]
        rcases slot_events_pq ok forkM addedOk with
          rfl | ⟨cached, post, cachedOk, replayOk, rfl, next⟩
        · simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero, Nat.add_zero]
          omega
        · have split : pre.snoc (Step.slot ok) = pre.append (Run.nil.snoc (Step.slot ok)) := rfl
          have wellM := pre.attestingSetsWellFormed lookahead wellFormed
          have priced := epochReplay_rewardCredits_priced_of_matched (checks := checks) forkM
            lookahead cachedOk replayOk wellM (indexable pre _ split).1 (indexable pre _ split).2 S
            (weight pre _ split) (orbitLe pre _ split forkM) (floor pre _ split) positive
            (uplift pre _ split forkM)
          have more : (epochAt m - epochAt x) * epochRewardPrice preset E O T U +
              epochRewardPrice preset E O T U =
              (epochAt z - epochAt x) * epochRewardPrice preset E O T U := by
            rw [← Nat.succ_mul]
            congr 1
            rw [← next]
            simp only [epochAt] at xm ⊢
            omega
          omega
    · simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      omega

open DirectSafety in
/-- **From PQ, a slot's deposit event is its epoch's pending-deposits pass.**

It runs from `reset`, which carries the slot start's deposit churn, to `deposited`.

The slot's end keeps the carry of `deposited`.

A slot without an epoch records no deposit event. -/
theorem slot_deposits_pq {checks : SignatureChecks} {m n : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks m = .ok n) (pq : .pq ≤ m.fork)
    (holds : Invariant m.state)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events) :
    (∀ e ∈ events, e.source ≠ .deposits) ∧ (∃ final : BeaconState preset m.fork,
        n = ⟨m.fork, final⟩ ∧ ∀ electra : .pectra ≤ m.fork,
          final.depositBalanceToConsume electra = m.state.depositBalanceToConsume electra) ∨
      ∃ (electra : .pectra ≤ m.fork) (reset deposited final : BeaconState preset m.fork),
        processPendingDeposits config checks reset electra = .ok deposited ∧
        events.filter (fun e => e.source = .deposits) =
          [⟨.deposits, ⟨m.fork, reset⟩, ⟨m.fork, deposited⟩,
            consumedDeposits reset deposited electra, 0⟩] ∧
        m.state.validators.data.size ≤ reset.validators.data.size ∧
        reset.depositBalanceToConsume electra = m.state.depositBalanceToConsume electra ∧
        reset.slot = m.state.slot ∧ BalancesMatch reset ∧ ExitsOrdered reset ∧
        RegistryLifecycleTo config.IZAR_FORK_EPOCH reset n.state ∧
        n = ⟨m.fork, final⟩ ∧
        final.depositBalanceToConsume electra = deposited.depositBalanceToConsume electra ∧
        ∃ done : BeaconState preset m.fork, CapStep config reset done ∧
          done.validators = final.validators := by
  have electra : .pectra ≤ m.fork := Nat.le_trans (by decide) pq
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  have nEq : n = ⟨m.fork, advanced⟩ := processUpgrades_eq_of_pq pq upgraded
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps advancedOk
  have crossed := StakeFall.upgradeBalanceReplay_of_pq (config := config) (checks := checks)
    (s := ⟨m.fork, advanced⟩) pq
  subst nEq
  rcases processEpochIfLastSlot_cases run.epochedOk with ⟨last, epochOk⟩ | ⟨inside, same⟩
  · obtain ⟨middle, -, recorded, replayOk, -, -, -, beforeOk⟩ :=
      epochBalanceReplay_result_before run.cached run.epoched epochOk
    have stepEvents := Step.balanceEvents_epoch_slot ok run.cachedOk run.liftedNextOk last replayOk
      advancedOk crossed
    have eventsEq := Except.ok.inj (replayed.symm.trans stepEvents)
    rw [List.append_nil] at eventsEq
    subst eventsEq
    obtain ⟨reset, deposited, epoch, depositsEdge, -, split⟩ := funding_epoch_site beforeOk replayOk
    have recordedSources := replayRewards_sources (by simp) epoch.replay
    -- The epoch's own cut at the pending deposits runs through the same states.
    obtain ⟨before, next, head, depositsOk, tail⟩ := processEpoch_cut .pendingDeposits epochOk
    have stages : EpochStage.stagesBefore .pendingDeposits =
        [.justification, .inactivity, .rewards, .registry, .slashings, .eth1Reset] := by decide
    rw [stages] at head
    have sameStart : before = reset := by
      have one := EpochTrace.run_ok_iff.mpr head
      have two := EpochTrace.run_ok_iff.mpr epoch.toEpochPrefix.trace
      exact Except.ok.inj (one.symm.trans two)
    subst sameStart
    have sameNext : next = deposited := by
      have edge := EpochStage.action_cases.mpr depositsEdge
      exact Except.ok.inj (depositsOk.symm.trans edge)
    subst sameNext
    have edge := EpochStage.action_cases.mp depositsOk
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at edge
    have first := head.transport (fun (first second : BeaconState preset m.fork) =>
        second.depositBalanceToConsume = first.depositBalanceToConsume)
      (fun _ => rfl) (fun one two => Eq.trans two one) fun stage member _ _ done =>
      (EpochStage.action_cases.mp done).depositCarry (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at member
        rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
    have third := tail.transport (fun (first second : BeaconState preset m.fork) =>
        second.depositBalanceToConsume = first.depositBalanceToConsume)
      (fun _ => rfl) (fun one two => Eq.trans two one) fun stage member _ _ done =>
      (EpochStage.action_cases.mp done).depositCarry
        (ne_of_mem_of_not_mem member (by decide))
    have cachedCarry : run.cached.depositBalanceToConsume = m.state.depositBalanceToConsume := by
      obtain ⟨_, written⟩ := processSlot_ok run.cachedOk
      rw [written]
    have life := (Step.slot ok).balanceEvents_lifecycle_pq holds pq replayed
    have slot : before.slot = m.state.slot := by
      have one := head.transport (fun (first second : BeaconState preset m.fork) =>
          second.slot = first.slot) (fun _ => rfl) (fun one two => Eq.trans two one)
        fun _ _ _ _ done => (EpochStage.action_cases.mp done).slot_eq
      rw [one, (frame_processSlot run.cachedOk).slot]
    -- From Heze the eth1 reset keeps the state, so the pass starts where the slashings end.
    have resetEq : epoch.slashed = before := by
      have edge := epoch.resetOk
      simp only [EpochStage.Edge, show ¬ m.fork < .hegota from
        Nat.not_lt.mpr (Nat.le_trans (by decide) pq), ↓reduceDIte] at edge
      exact edge
    have slashMember : (⟨.slashings, ⟨m.fork, epoch.registered⟩, ⟨m.fork, epoch.slashed⟩, 0,
        epoch.limit⟩ : BalanceEvent preset) ∈ epoch.recorded ++
          [⟨.slashings, ⟨m.fork, epoch.registered⟩, ⟨m.fork, epoch.slashed⟩, 0, epoch.limit⟩] ++
          (if electra : .pectra ≤ m.fork then
            [⟨.deposits, ⟨m.fork, before⟩, ⟨m.fork, next⟩, consumedDeposits before next electra, 0⟩,
              ⟨.consolidations, ⟨m.fork, next⟩, ⟨m.fork, middle⟩,
                consumedConsolidations next middle electra,
                consumedConsolidations next middle electra⟩] else []) := by simp
    have depositMember : (⟨.deposits, ⟨m.fork, before⟩, ⟨m.fork, next⟩,
        consumedDeposits before next electra, 0⟩ : BalanceEvent preset) ∈ epoch.recorded ++
          [⟨.slashings, ⟨m.fork, epoch.registered⟩, ⟨m.fork, epoch.slashed⟩, 0, epoch.limit⟩] ++
          (if electra : .pectra ≤ m.fork then
            [⟨.deposits, ⟨m.fork, before⟩, ⟨m.fork, next⟩, consumedDeposits before next electra, 0⟩,
              ⟨.consolidations, ⟨m.fork, next⟩, ⟨m.fork, middle⟩,
                consumedConsolidations next middle electra,
                consumedConsolidations next middle electra⟩] else []) := by simp [electra]
    rw [← split] at slashMember depositMember
    have matched := (life _ slashMember).2.1
    rw [resetEq] at matched
    obtain ⟨ordered, -, grown, lifeTo⟩ := life _ depositMember
    refine .inr ⟨electra, before, next, _, edge, ?_, grown.size_le,
      by rw [first, cachedCarry], slot, matched, ordered, lifeTo, rfl, ?_,
      run.epoched, CapStep.epochTrace (.cons depositsOk tail), by rw [advancedEq]⟩
    · rw [split, List.filter_append, List.filter_append,
        List.filter_eq_nil_iff.mpr fun e member same => by
          rcases recordedSources e member with s | s | s <;> simp_all]
      simp [electra]
    · rw [advancedEq]
      show run.epoched.depositBalanceToConsume electra = _
      rw [third]
  · left
    have stepEvents : (Step.slot ok).balanceEvents = .ok [] := by
      simp [Step.balanceEvents, run.cachedOk, run.liftedNextOk, inside, advancedOk, crossed,
        pure, Except.pure, bind, Except.bind]
    rw [Except.ok.inj (replayed.symm.trans stepEvents)]
    refine ⟨fun e member => (by cases member), advanced, rfl, fun electra => ?_⟩
    obtain ⟨_, written⟩ := processSlot_ok run.cachedOk
    rw [advancedEq]
    show run.epoched.depositBalanceToConsume electra = _
    rw [same, written]

/-- What some events' deposit events credit position `j`. -/
def depositCredits (j : Nat) (events : List (DirectSafety.BalanceEvent preset)) : Nat :=
  ((events.filter fun e => e.source = .deposits).map (StakeFall.creditAt j)).sum

theorem depositCredits_append (j : Nat) (one two : List (DirectSafety.BalanceEvent preset)) :
    depositCredits j (one ++ two) = depositCredits j one + depositCredits j two := by
  simp [depositCredits, List.filter_append, List.map_append, List.sum_append]

/-- Entries of a list of numbers at distinct positions sum to at most the list's sum. -/
theorem sum_getD_le (l : List Nat) (T : Finset Nat) : ∑ i ∈ T, (l[i]?).getD 0 ≤ l.sum := by
  calc ∑ i ∈ T, (l[i]?).getD 0 = ∑ i ∈ T.filter (· < l.length), (l[i]?).getD 0 := by
        refine (Finset.sum_filter_of_ne fun i _ positive => ?_).symm
        refine Nat.lt_of_not_le fun beyond => positive ?_
        simp [List.getElem?_eq_none beyond]
    _ ≤ ∑ i ∈ Finset.range l.length, (l[i]?).getD 0 :=
        Finset.sum_le_sum_of_subset fun i member => by
          simpa using (Finset.mem_filter.mp member).2
    _ = l.sum := by
        rw [Finset.sum_range]
        simp only [Fin.is_lt, List.getElem?_eq_getElem, Option.getD_some]
        exact Fin.sum_univ_getElem l

open DirectSafety in
/-- **From PQ, a slot's deposit events credit some keys at most the churn the pass uses.**

Each key of `S` that is in the registry after the slot can withdraw only after the slot's epoch.

The keys of `S` that the pass adds are credited by deposits that take churn, given the delay.

Their credits and the end's carry are at most the start's carry and one churn per epoch crossed. -/
theorem slot_depositCredits_le_of_unwithdrawn {checks : SignatureChecks}
    {g m n : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g m)
    (ok : advanceSlotAcross config checks m = .ok n) (pq : .pq ≤ m.fork)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (S : Finset Nat)
    (held : ∀ j ∈ S, (getCurrentEpoch m.state).toNat < (getCurrentEpoch n.state).toNat →
      ∀ v, n.state.validators.data[j]? = some v →
        (getCurrentEpoch m.state).toNat < v.withdrawableEpoch.toNat)
    (electra : .pectra ≤ m.fork) :
    ∃ final : BeaconState preset m.fork, n = ⟨m.fork, final⟩ ∧
      ∑ j ∈ S, depositCredits j events + (final.depositBalanceToConsume electra).toNat ≤
        (m.state.depositBalanceToConsume electra).toNat +
          ((getCurrentEpoch n.state).toNat - (getCurrentEpoch m.state).toNat) *
            depositChurnCap config m.fork := by
  have holds := history.invariant genesis.invariant
  rcases slot_deposits_pq ok pq holds replayed with ⟨none, final, nEq, keep⟩ |
    ⟨electra', reset, deposited, final, passOk, filtered, grown, resetCarry, slot, matched,
      ordered, lifeTo, nEq, finalCarry, done, dates, doneEq⟩
  · refine ⟨final, nEq, ?_⟩
    have zero : ∀ j, depositCredits j events = 0 := fun j => by
      unfold depositCredits
      rw [List.filter_eq_nil_iff.mpr fun e member same => none e member (of_decide_eq_true same)]
      rfl
    simp only [zero, Finset.sum_const_zero, Nat.zero_add, keep electra]
    exact Nat.le_add_right _ _
  refine ⟨final, nEq, ?_⟩
  -- The slot crosses an epoch, so its end is one epoch after its start.
  have crossing : (getCurrentEpoch m.state).toNat + 1 ≤ (getCurrentEpoch n.state).toNat := by
    rcases slot_events_pq ok pq replayed with nil | ⟨_, _, _, _, _, next⟩
    · subst nil
      simp at filtered
    · simp only [epochAt] at next
      omega
  have resetEpoch : getCurrentEpoch reset = getCurrentEpoch m.state := by
    simp only [getCurrentEpoch, slot]
  -- Each key of `S` in the registry at the pass is not withdrawn there.
  let old := S.filter (· < reset.validators.data.size)
  have notWithdrawn : ∀ j ∈ old, ∃ w, reset.validators.data[j]? = some w ∧
      ¬ w.withdrawableEpoch < getCurrentEpoch reset + 1 := by
    intro j selected
    obtain ⟨member, inside⟩ := Finset.mem_filter.mp selected
    refine ⟨_, Array.getElem?_eq_getElem inside, fun withdrawn => ?_⟩
    set w := reset.validators.data[j]
    have early : w.withdrawableEpoch.toNat ≤ (getCurrentEpoch m.state).toNat := by
      rw [resetEpoch] at withdrawn
      have := UInt64.lt_iff_toNat_lt.mp withdrawn
      rw [Uint64.toNat_add_of_lt (by
        have := (getCurrentEpoch n.state).toNat_lt
        simp only [UInt64.toNat_one]
        omega)] at this
      simp only [UInt64.toNat_one] at this
      omega
    have exitLe := UInt64.le_iff_toNat_le.mp (ordered w (Array.getElem_mem inside))
    have small := (getCurrentEpoch n.state).toNat_lt
    have assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
      rw [far] at exitLe
      have : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      omega
    -- No later stage of the epoch moves the withdrawable epoch of such a key.
    obtain ⟨v, atDone, -⟩ := dates.monotone j w (Array.getElem?_eq_getElem inside)
    have same : v.withdrawableEpoch = w.withdrawableEpoch := by
      cases flag : w.slashed
      · exact (dates.retired ⟨fun _ => by omega,
          .of_izar_le (Nat.le_trans (by decide) pq)⟩ j w v
          (Array.getElem?_eq_getElem inside) atDone
          (UInt64.le_iff_toNat_le.mpr (by rw [resetEpoch]; omega)) flag
          (UInt64.le_iff_toNat_le.mpr (by rw [resetEpoch]; omega))).2.2
      · exact ((dates.withdrawal j w v (Array.getElem?_eq_getElem inside) atDone).1 flag
          assigned).2.2
    have later := held j member (by omega) v (by rw [nEq]; exact doneEq ▸ atDone)
    rw [same] at later
    omega
  -- The pass credits the keys of `S` at most the churn it processes.
  obtain ⟨credit, -, -, -, rises, processed, churnBound, -, sumBound⟩ :=
    rise_pendingDeposits_processed passOk matched
  obtain ⟨_, churn, _, _, _, _, churnOk, _⟩ := processPendingDeposits_pass passOk
  have capped := depositChurnLimitAtFork_le_cap churnOk
  have used := churnBound churn churnOk
  have credited : ∀ j, depositCredits j events =
      actualBalanceAt ⟨m.fork, deposited⟩ j - actualBalanceAt ⟨m.fork, reset⟩ j := by
    intro j
    simp only [depositCredits, filtered, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Nat.add_zero, StakeFall.creditAt]
  have each : ∀ j ∈ old, depositCredits j events ≤ credit j := by
    intro j selected
    have rise := rises j (Finset.mem_filter.mp selected).2
    rw [credited]
    omega
  -- The keys the pass adds hold at most the balances it adds.
  have added : ∑ j ∈ S.filter (¬ · < reset.validators.data.size), depositCredits j events ≤
      balancesFrom reset.validators.data.size deposited := by
    let n := reset.validators.data.size
    let l := (deposited.balances.data.toList.drop n).map (·.toNat)
    have each : ∀ j ∈ S.filter (¬ · < n), depositCredits j events ≤ (l[j - n]?).getD 0 := by
      intro j selected
      have later := Nat.le_of_not_lt (Finset.mem_filter.mp selected).2
      rw [credited]
      have value : actualBalanceAt ⟨m.fork, deposited⟩ j = (l[j - n]?).getD 0 := by
        simp only [actualBalanceAt, l, List.getElem?_map, List.getElem?_drop,
          Array.getElem?_toList, Nat.add_sub_cancel' later]
      omega
    refine (Finset.sum_le_sum each).trans ?_
    calc ∑ j ∈ S.filter (¬ · < n), (l[j - n]?).getD 0
        = ∑ i ∈ (S.filter (¬ · < n)).image (· - n), (l[i]?).getD 0 :=
          (Finset.sum_image (f := fun i => (l[i]?).getD 0) fun i one j two same => by
            have := Nat.le_of_not_lt (Finset.mem_filter.mp one).2
            have := Nat.le_of_not_lt (Finset.mem_filter.mp two).2
            omega).symm
      _ ≤ l.sum := sum_getD_le l _
  have oldSum := Finset.sum_le_sum each
  have bound := sumBound delay old notWithdrawn
  have split : ∑ j ∈ S, depositCredits j events = ∑ j ∈ old, depositCredits j events +
      ∑ j ∈ S.filter (¬ · < reset.validators.data.size), depositCredits j events :=
    (Finset.sum_filter_add_sum_filter_not S (· < reset.validators.data.size) _).symm
  have once : depositChurnCap config m.fork ≤
      ((getCurrentEpoch n.state).toNat - (getCurrentEpoch m.state).toNat) *
        depositChurnCap config m.fork :=
    Nat.le_mul_of_pos_left _ (by omega)
  rw [finalCarry, ← resetCarry]
  omega

open DirectSafety in
/-- **From PQ, a slot's deposit events credit some keys at most the churn the pass uses.**

The keys of `S` are, at a later state `u`, unexited or exiting from `u`'s epoch on.

Each that is in the registry at the pass's start is then not withdrawn at the pass.

A withdrawn key would have exited by the slot's epoch, and that exit stays or falls to the PQ fork.

So it would not be live at `u`.

The keys of `S` that the pass adds are credited by deposits that take churn, given the delay.

Their credits and the end's carry are at most the start's carry and one churn per epoch crossed. -/
theorem slot_depositCredits_le {checks : SignatureChecks} {g m n u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g m)
    (ok : advanceSlotAcross config checks m = .ok n) (rest : Run config checks n u)
    (pq : .pq ≤ m.fork) (caps : CapOrder preset)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (S : Finset Nat)
    (live : ∀ j ∈ S, ∃ v, u.state.validators.data[j]? = some v ∧
      (v.exitEpoch = FAR_FUTURE_EPOCH ∨ (getCurrentEpoch u.state).toNat ≤ v.exitEpoch.toNat))
    (electra : .pectra ≤ m.fork) :
    ∃ final : BeaconState preset m.fork, n = ⟨m.fork, final⟩ ∧
      ∑ j ∈ S, depositCredits j events + (final.depositBalanceToConsume electra).toNat ≤
        (m.state.depositBalanceToConsume electra).toNat +
          ((getCurrentEpoch n.state).toNat - (getCurrentEpoch m.state).toNat) *
            depositChurnCap config m.fork := by
  refine slot_depositCredits_le_of_unwithdrawn genesis history ok pq replayed delay S
    (fun j member crossed w atN => ?_) electra
  -- A key that could withdraw by the slot's epoch would have exited, so it is not live at `u`.
  by_contra withdrawn
  have nu := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps rest.chainSteps)
  have forkEpoch := UInt64.le_iff_toNat_le.mp
    (history.izarForkEpoch_le genesis (Nat.le_trans (by decide) pq))
  have top : (getCurrentEpoch u.state).toNat ≤ FAR_FUTURE_EPOCH.toNat :=
    Nat.le_of_lt_succ (getCurrentEpoch u.state).toNat_lt
  have exitLe := UInt64.le_iff_toNat_le.mp
    (((history.snoc (.slot ok)).invariant genesis.invariant).exitsOrdered w
      (Array.mem_of_getElem? atN))
  have assigned : w.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
    rw [far] at exitLe
    omega
  obtain ⟨v, atU, exitU⟩ := live j member
  -- The rest of the run starts at PQ, so it does not cross into Izar.
  have uncrossed := CapStep.run rest caps fun early _ =>
    absurd (Nat.le_trans (by decide) (Nat.le_trans pq (Step.slot ok).chainStep.fork_le))
      (Nat.not_le_of_lt early)
  rcases (uncrossed.1.frozen j w v atN atU assigned).1 with same | ⟨-, lowered⟩
  · rcases exitU with far | late
    · exact assigned (same ▸ far)
    · rw [same] at late
      omega
  · rcases exitU with far | late
    · rw [lowered] at far
      rw [far] at forkEpoch
      omega
    · rw [lowered] at late
      omega

open DirectSafety in
/-- **From PQ, a tail's deposit events credit live keys at most the deposit churn.**

The tail runs from `x`, on a run from genesis, to `y` within the horizon `high + 1`.

The keys of `S` are, at a later state `u`, unexited or exiting from `u`'s epoch on.

They may be in the registry at `x` or added by the tail's deposits; the latter needs the delay.

Their deposit credits and the carry at `y` are at most the carry at `x` and the cap per epoch. -/
theorem Run.depositCredits_le {checks : SignatureChecks} {g x y u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (rest : Run config checks y u) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) {high : Nat}
    (within : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events)
    (delay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) (S : Finset Nat)
    (live : ∀ j ∈ S, ∃ v, u.state.validators.data[j]? = some v ∧
      (v.exitEpoch = FAR_FUTURE_EPOCH ∨ (getCurrentEpoch u.state).toNat ≤ v.exitEpoch.toNat)) :
    ∑ j ∈ S, depositCredits j events +
        (y.state.depositBalanceToConsume (Nat.le_trans (by decide)
          (Nat.le_trans pq (fork_le_of_chainSteps tail.chainSteps)))).toNat ≤
      (x.state.depositBalanceToConsume (Nat.le_trans (by decide) pq)).toNat +
        (epochAt y - epochAt x) * depositChurnCap config .pq := by
  induction tail generalizing events with
  | nil =>
    cases replayed
    simp [depositCredits]
  | @snoc m z pre step ih =>
    have mz := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have forkM : m.fork = .pq := fork_eq_pq_of_le pqM
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, last⟩ := replayed
    have previous := ih ((Run.nil.snoc step).append rest) (by omega) priorOk
    have selected : (getCurrentEpoch m.state).toNat ≤ high + 1 := by omega
    simp only [selected, ↓reduceIte, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
    obtain ⟨added, addedOk, rfl⟩ := last
    simp only [depositCredits_append, Finset.sum_add_distrib]
    have reach := history.append pre
    cases step with
    | @block f s t engine signed due ok =>
      have gloas : Fork.glamsterdam ≤ f := Nat.le_trans (by decide) pqM
      have none := Step.block_balanceEvents_no_deposits_gloas gloas addedOk
      have zero : ∀ j, depositCredits j added = 0 := fun j => by
        unfold depositCredits
        rw [List.filter_eq_nil_iff.mpr fun e member same => none e member (of_decide_eq_true same)]
        rfl
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have carry : blockRun.result.depositBalanceToConsume = s.depositBalanceToConsume := by
        simpa [ApplySignedBlockRun.result] using depositCarry_processBlock blockRun.processedOk
      have sameEpoch : epochAt (⟨f, blockRun.result⟩ : ForkedBeaconState preset) =
          epochAt ⟨f, s⟩ := by
        simp only [epochAt, getCurrentEpoch, (frame_processBlock blockRun.processedOk).slot]
      simp only [zero, Finset.sum_const_zero, Nat.add_zero]
      rw [sameEpoch]
      simp only [carry]
      exact previous
    | slot ok =>
      obtain ⟨final, rfl, bound⟩ := slot_depositCredits_le genesis reach ok rest pqM caps addedOk
        delay S live (Nat.le_trans (by decide) pqM)
      have capEq : depositChurnCap config m.fork = depositChurnCap config .pq := by rw [forkM]
      rw [capEq] at bound
      simp only [epochAt] at previous ⊢
      dsimp only at bound mz ⊢
      have split : ((getCurrentEpoch final).toNat - (getCurrentEpoch x.state).toNat) *
            depositChurnCap config .pq =
          ((getCurrentEpoch m.state).toNat - (getCurrentEpoch x.state).toNat) *
              depositChurnCap config .pq +
            ((getCurrentEpoch final).toNat - (getCurrentEpoch m.state).toNat) *
              depositChurnCap config .pq := by
        rw [← Nat.add_mul]
        congr 1
        omega
      omega

/-! ## The credit sum by source -/

/-- What some events of one source credit, over all positions. -/
def sourceCredits (source : DirectSafety.BalanceSource)
    (events : List (DirectSafety.BalanceEvent preset)) : Nat :=
  (events.map fun e => if e.source = source then e.credits else 0).sum

open DirectSafety in
/-- An event credits any positions at most its credits. -/
theorem sum_creditAt_le_credits (P : Finset Nat) (e : BalanceEvent preset) :
    ∑ j ∈ P, StakeFall.creditAt j e ≤ e.credits := by
  calc ∑ j ∈ P, StakeFall.creditAt j e
      = ∑ j ∈ P.filter (· < e.after.state.balances.data.size), StakeFall.creditAt j e := by
        refine (Finset.sum_filter_of_ne fun j _ positive => ?_).symm
        refine Nat.lt_of_not_le fun beyond => positive ?_
        simp [StakeFall.creditAt, actualBalanceAt, Array.getElem?_eq_none beyond]
    _ ≤ ∑ j ∈ Finset.range e.after.state.balances.data.size, StakeFall.creditAt j e :=
        Finset.sum_le_sum_of_subset fun j member => by
          simpa using (Finset.mem_filter.mp member).2
    _ = e.credits := rfl

open DirectSafety DirectSafety.Apriori.Internal in
/-- **Events whose credit has four sources credit `P` their rewards, deposits and two pools.**

The pools are all the credits of the slashing and of the consolidation events. -/
theorem credits_sum_le_sources (P : Finset Nat) :
    ∀ (events : List (BalanceEvent preset)), (∀ e ∈ events, e.credits ≤ e.creditLimit) →
      (∀ e ∈ events, 0 < e.creditLimit → e.source = .rewards ∨ e.source = .slashings ∨
        e.source = .deposits ∨ e.source = .consolidations) →
      ∑ j ∈ P, StakeFall.credits j events ≤
        ∑ j ∈ P, (events.map (rewardCredit j)).sum + ∑ j ∈ P, depositCredits j events +
          sourceCredits .slashings events + sourceCredits .consolidations events
  | [], _, _ => by simp [StakeFall.credits]
  | e :: rest, bounded, sources => by
    have ih := credits_sum_le_sources P rest (fun e member => bounded e (.tail _ member))
      (fun e member => sources e (.tail _ member))
    have head := sum_creditAt_le_credits P e
    simp only [StakeFall.credits, depositCredits, sourceCredits, List.map_cons, List.sum_cons,
      List.filter_cons, Finset.sum_add_distrib] at ih ⊢
    have reward : ∀ j, rewardCredit j e =
        if e.source = .rewards then StakeFall.creditAt j e else 0 := fun j => rfl
    by_cases r : e.source = .rewards
    · simp only [reward, r, ↓reduceIte, show BalanceSource.rewards ≠ .deposits by
        decide, show BalanceSource.rewards ≠ .slashings by decide,
        show BalanceSource.rewards ≠ .consolidations by decide, decide_false] at ih ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at ih ⊢
      omega
    simp only [reward, r, ↓reduceIte, Finset.sum_const_zero, Nat.zero_add] at ih ⊢
    by_cases d : e.source = .deposits
    · simp only [d, decide_true, ↓reduceIte, List.map_cons, List.sum_cons, Finset.sum_add_distrib,
        show BalanceSource.deposits ≠ .slashings by decide,
        show BalanceSource.deposits ≠ .consolidations by decide] at ih ⊢
      omega
    simp only [d, decide_false, Bool.false_eq_true, ↓reduceIte] at ih ⊢
    by_cases s : e.source = .slashings
    · simp only [s, ↓reduceIte, show BalanceSource.slashings ≠ .consolidations by decide] at ih ⊢
      omega
    by_cases c : e.source = .consolidations
    · simp only [c, ↓reduceIte, show BalanceSource.consolidations ≠ .slashings by decide] at ih ⊢
      omega
    simp only [s, c, ↓reduceIte] at ih ⊢
    -- Any other event has no credit.
    have zero : e.creditLimit = 0 := Nat.eq_zero_of_not_pos fun positive => by
      rcases sources e (.head _) positive with h | h | h | h <;> contradiction
    have none := bounded e (.head _)
    omega

open DirectSafety DirectSafety.Apriori.Internal in
/-- **From PQ, a tail's events with credit are reward, slashing, deposit or consolidation events.**

Blocks record no sync or crossing event from PQ, and slots record only the epoch replay. -/
theorem Run.creditSources_pq {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) {high : Nat}
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    ∀ e ∈ events, 0 < e.creditLimit → e.source = .rewards ∨ e.source = .slashings ∨
      e.source = .deposits ∨ e.source = .consolidations := by
  induction tail generalizing events with
  | nil =>
    cases replayed
    simp
  | @snoc m z pre step ih =>
    have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨prior, priorOk, last⟩ := replayed
    split at last
    · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
      obtain ⟨added, addedOk, rfl⟩ := last
      intro e member positive
      rcases List.mem_append.mp member with old | new
      · exact ih priorOk e old positive
      have holds := (history.append pre).invariant genesis.invariant
      have sources := (step.balanceEvents_credit_sources_any_fork holds addedOk e new).2 positive
      have free : e.source ≠ .sync ∧ e.source ≠ .crossing := by
        cases step with
        | block engine signed due ok =>
          exact Step.block_balanceEvents_no_sync_pq pqM addedOk e new
        | slot ok =>
          rcases slot_events_pq ok pqM addedOk with rfl | ⟨cached, post, -, replayOk, rfl, -⟩
          · cases new
          obtain ⟨_, _, rewarded, later, -, -, -, split, laterSources, rewardSources⟩ :=
            epochReplay_events (Nat.le_trans (by decide) pqM) (epochBalanceReplay_trace replayOk)
          rw [split] at new
          rcases List.mem_append.mp new with early | late
          · rcases rewardSources e early with s | s | s <;> simp [s]
          · rcases laterSources e late with s | s | s | ⟨_, s⟩ <;> simp [s]
      rcases sources with s | s | s | s | s | ⟨_, s⟩
      · exact .inl s
      · exact absurd s free.1
      · exact .inr (.inl s)
      · exact .inr (.inr (.inl s))
      · exact .inr (.inr (.inr s))
      · exact absurd s free.2
    · simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      exact ih priorOk

/-! ## Keys at their first positions -/

open DirectSafety Cryptography.Bls in
/-- Keys of a registry sit at distinct first positions, so a sum over them is one over those. -/
theorem sum_keyPosition_eq {fork : Fork} {s : BeaconState preset fork} (K : Finset BLSPubkey)
    (present : ∀ k ∈ K, ∃ v ∈ s.validators.data.toList, v.pubkey = k) (f : Nat → Nat) :
    ∑ k ∈ K, f (keyPosition s k) = ∑ j ∈ K.image (keyPosition s), f j := by
  refine (Finset.sum_image fun a one b two same => ?_).symm
  obtain ⟨va, readA, keyA⟩ := keyPosition_spec (present a one)
  obtain ⟨vb, readB, keyB⟩ := keyPosition_spec (present b two)
  rw [same, readB, Option.some.injEq] at readA
  rw [← keyA, ← keyB, readA]

open DirectSafety Cryptography.Bls in
/-- A key of a registry sits at a position inside it. -/
theorem keyPosition_lt {fork : Fork} {s : BeaconState preset fork} {k : BLSPubkey}
    (present : ∃ v ∈ s.validators.data.toList, v.pubkey = k) :
    keyPosition s k < s.validators.data.size := by
  obtain ⟨v, read, -⟩ := keyPosition_spec present
  exact (Array.getElem?_eq_some_iff.mp read).1

open DirectSafety Cryptography.Bls in
/-- A recent FFG voter key is the key of a validator of the registry. -/
theorem present_of_recentRefKeys {fork : Fork} {s : BeaconState preset fork} {k : BLSPubkey}
    (member : k ∈ recentRefKeys s) : ∃ v ∈ s.validators.data.toList, v.pubkey = k := by
  obtain ⟨j, v, found, key⟩ := present_of_held (recentRefKeys_subset_heldRefKeys s member)
  exact ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? found), key⟩

open DirectSafety Cryptography.Bls Models.Network in
/-- **From PQ, a recent FFG voter is unexited at its state, or exits from its epoch on.**

It sits in the core of the current or the previous epoch, and those members are active there. -/
theorem live_of_recentRefKeys {checks : SignatureChecks} {g y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (run : Run config checks g y) (pq : .pq ≤ y.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (unique : PubkeysDistinct y.state) {k : BLSPubkey} (member : k ∈ recentRefKeys y.state) :
    ∃ v, y.state.validators.data[keyPosition y.state k]? = some v ∧
      (v.exitEpoch = FAR_FUTURE_EPOCH ∨
        (getCurrentEpoch y.state).toNat ≤ v.exitEpoch.toNat) := by
  classical
  have wellFormed : AttestingSetsWellFormed y.state :=
    run.attestingSetsWellFormed lookahead (.of_lt (by rw [genesis.phase0]; decide) _)
  -- The key is a member of the core of an epoch `e`, the current or the previous one.
  obtain ⟨e, near, voter⟩ : ∃ e, (e = getCurrentEpoch y.state ∨ e = getPreviousEpoch y.state) ∧
      k ∈ keysAt y.state (justificationVoters y.state e) := by
    simp only [recentRefKeys, justificationKeys, Finset.mem_filter, Finset.mem_union] at member
    rcases member.1 with current | previous
    · exact ⟨_, .inl rfl, current⟩
    · exact ⟨_, .inr rfl, previous⟩
  obtain ⟨index, held, w, read, key⟩ := mem_keysAt_justificationVoters pq voter
  have position : keyPosition y.state k = index.toNat := by
    rw [← key]
    exact keyPosition_eq unique read
  rw [position]
  refine ⟨w, read, .inr ?_⟩
  unfold heldCore at held
  split at held
  · rename_i set setOk
    have inMembers : index ∈ set.members :=
      Base.mem_mergeSort.mpr (List.mem_append_left _ (List.mem_toFinset.mp held))
    have active := wellFormed.active pq e set setOk index inMembers w read
    simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
    have exitAfter := UInt64.lt_iff_toNat_lt.mp active.2
    rcases near with rfl | rfl
    · omega
    · rw [getPreviousEpoch_toNat] at exitAfter
      omega
  · simp at held

/-! ## The rise charge by headroom

A key present at `x` rises from its least price by at most its headroom and its fall to that price.

Its headroom is its cap at the end less its effective balance at `x`.

A key absent at `x` rises by at most its effective balance at the end.

So a deposit raises a key by at most its own headroom, whatever the churn. -/

section RiseCap

open DirectSafety Cryptography.Bls

/-- The rise charge of position `i` by headroom, for a key held at `u`.

It is the smaller of the term of `riseChargesAt` and the headroom form.

The headroom form also pays the sweep excess at `x`.

From Izar an effective balance can lie above its cap.

So a fall can start there, and a position absent at `x` pays its effective balance at `u`. -/
noncomputable def riseCapAt (x u : ForkedBeaconState preset) (i : Nat)
    (events : List (BalanceEvent preset)) : Nat :=
  min (StakeFall.credits i events + StakeFall.windowTerm preset + openingSurplusAt x i +
      (if .pq ≤ x.fork then 0 else
        min (StakeFall.capAt u i - StakeFall.capAt x i) (effectiveAt u i)))
    (if i < x.state.validators.data.size then
      (StakeFall.capAt u i - effectiveAt x i) + StakeFall.penalties i events +
        StakeFall.partials i events + StakeFall.windowTerm preset + openingDeficitAt x i +
        StakeFall.openingSweepExcessAt x i
    else effectiveAt u i)

/-- The rise charges by headroom of the keys `S` held at `u`, each at its first position at `u`. -/
noncomputable def riseChargesCap (x u : ForkedBeaconState preset) (S : Finset BLSPubkey)
    (events : List (BalanceEvent preset)) : Nat :=
  ∑ k ∈ S, riseCapAt x u (keyPosition u.state k) events

/-- The rise charges by headroom are at most those of `riseChargesAt`. -/
theorem riseChargesCap_le (x u : ForkedBeaconState preset) (S : Finset BLSPubkey)
    (events : List (BalanceEvent preset)) :
    riseChargesCap x u S events ≤ riseChargesAt x u S events :=
  Finset.sum_le_sum fun _ _ => Nat.min_le_left _ _

/-- **From PQ, a key held at `u` rises from its least held price by at most its headroom charge.**

The credit form is `key_rise`.

From Izar the effective balance at `u` can lie above the cap at `u`.

The headroom form still covers a key present at `x`.

A request lowers a cap only to the balance or above it.

So the balance first dips below the effective balance, by at least as much as the cap ends below it.

A dip after `x` is a penalty, which includes slashings, or a queued partial withdrawal.

`penalties` and `partials` charge it, since `events` replays the whole tail from `x`.

An earlier dip shows at `x`, as the opening deficit or as the sweep excess.

No other debit lowers the smaller of the balance and the cap.

The sweep stops at the cap.

A full withdrawal or a consolidation out needs a validator that can withdraw.

A key held at `u` cannot (`unwithdrawn_of_held`).

Say a key has 32 ETH at `x` and 8,000 ETH later, and withdraws 7,900 ETH.

Its cap is lowered to 100 ETH, and a deposit refills its balance to 8,000 ETH.

It rose by 7,968 ETH: 68 ETH of headroom and 7,900 ETH of partials.

The proof splits the tail at the state `m` that holds the least price.

From `x` to `m` the key falls by at most its charges there (`key_fall_of_run`).

From `m` to `u` it rises to at most its cap at `u` and its charges after `m`.

So the penalties and partials of the tail count once. -/
theorem key_rise_cap {checks : SignatureChecks} {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (fits : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (unique : PubkeysDistinct x.state) {horizon : Epoch}
    (room : AnchorRegistryRoom preset x.state horizon)
    (inHorizon : getCurrentEpoch u.state ≤ horizon) {k : BLSPubkey} (held : k ∈ heldRefKeys u.state)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    effectiveWeight u.state k - (minWeight tail k).getD 0 ≤
      riseCapAt x u (keyPosition u.state k) events := by
  have wide := key_rise genesis history tail pq caps bands unique held cover replayed
  unfold riseCapAt
  refine le_min (by omega) ?_
  set j := keyPosition u.state k
  have izar : Fork.pq ≤ Fork.pq := by decide
  -- The key sits at its position at `u`.
  have uniqueU :=
    (validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps (.of_izar_le (Nat.le_trans
      izar pq))).2 unique
  obtain ⟨i', v', found', key'⟩ := present_of_held held
  obtain ⟨vk, readK, keyK⟩ := keyPosition_spec (s := u.state) (k := k)
    ⟨v', by simpa using Array.mem_of_getElem? found', key'⟩
  have pqU := Nat.le_trans pq (fork_le_of_chainSteps tail.chainSteps)
  have atU := effectiveWeight_eq_effectiveAt_of_run pqU (Run.nil : Run config checks u u)
    uniqueU readK
  rw [keyK] at atU
  have etaU : effectiveAt (⟨u.fork, u.state⟩ : ForkedBeaconState preset) j = effectiveAt u j := rfl
  rw [etaU] at atU
  split
  swap
  · rw [atU]
    omega
  rename_i inside
  obtain ⟨vx, foundX⟩ : ∃ vx, x.state.validators.data[j]? = some vx :=
    ⟨_, Array.getElem?_eq_getElem inside⟩
  obtain ⟨kept, -⟩ := validatorKeys_prefix_and_distinct_of_chainSteps tail.chainSteps (.of_izar_le
    (Nat.le_trans izar pq))
  obtain ⟨vu, foundU, sameKey⟩ := validators_getElem?_of_validatorKeys_prefix kept foundX
  have keyX : vx.pubkey = k := by
    rw [foundU, Option.some.injEq] at readK
    rw [← sameKey, readK, keyK]
  -- The least price is held at `m`, where the key has the same position.
  obtain ⟨w, least⟩ := minWeight_isSome_of_held_end tail held
  obtain ⟨m, pre, rest, split, heldM, price⟩ := minWeight_attained tail least
  have pqM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
  obtain ⟨keptM, distinctM⟩ := validatorKeys_prefix_and_distinct_of_chainSteps pre.chainSteps
    (.of_izar_le (Nat.le_trans izar pq))
  obtain ⟨vm, foundM, sameM⟩ := validators_getElem?_of_validatorKeys_prefix keptM foundX
  have atM := effectiveWeight_eq_effectiveAt_of_run pqM (Run.nil : Run config checks m m)
    (distinctM unique) foundM
  rw [sameM, keyX] at atM
  have etaM : effectiveAt (⟨m.fork, m.state⟩ : ForkedBeaconState preset) j = effectiveAt m j := rfl
  rw [etaM] at atM
  -- The events before `m` and after it.
  have mLe := currentEpoch_le_of_chainSteps rest.chainSteps
  have coverM : (getCurrentEpoch m.state).toNat ≤ high + 1 :=
    Nat.le_trans (UInt64.le_iff_toNat_le.mp mLe) cover
  obtain ⟨first, firstOk, -⟩ := history.balanceEvents_bounded pre genesis high
  obtain ⟨last, lastOk, -⟩ := (history.append pre).balanceEvents_bounded rest genesis high
  have joined := Apriori.Internal.balanceEvents_append pre rest high firstOk lastOk
  rw [split, replayed, Except.ok.injEq] at joined
  subst joined
  -- From `x` to `m`, the key falls by at most the charges before `m`.
  obtain ⟨least', leastM⟩ := minWeight_isSome_of_held_end pre heldM
  have below := minWeight_le_end pre heldM
  rw [leastM, Option.getD_some] at below
  have fall := key_fall_of_run genesis history pre pq caps bands fits withdrawDelay twoSlots
    lookahead unique room (UInt64.le_trans mLe inHorizon) foundX (keyX ▸ leastM) coverM firstOk
    (d := openingDeficitAt x j) (by unfold openingDeficitAt; omega)
  have atX := effectiveWeight_eq_effectiveAt_of_run pq (Run.nil : Run config checks x x) unique
    foundX
  rw [keyX] at fall atX
  rw [atX] at fall
  have eta : effectiveAt (⟨x.fork, x.state⟩ : ForkedBeaconState preset) j = effectiveAt x j := rfl
  rw [eta] at fall
  -- From PQ the fork stays, so the registry grows by at most the deposits of each epoch.
  have forkLe : u.fork ≤ x.fork := by
    have atEnd := pqU
    revert atEnd pq
    cases u.fork <;> cases x.fork <;> decide
  have size := (run_validators_size_le_of_gloas (Nat.le_trans (by decide) pq) tail forkLe).2
  have more : preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
      ((getCurrentEpoch u.state).toNat - (getCurrentEpoch x.state).toNat) ≤
      preset.MAX_PENDING_DEPOSITS_PER_EPOCH.toNat *
        (horizon.toNat - (getCurrentEpoch x.state).toNat) :=
    Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (UInt64.le_iff_toNat_le.mp inHorizon) _)
  have withinU : u.state.RegistryWithinLimit := by
    unfold AnchorRegistryRoom at room
    show u.state.validators.data.size ≤ preset.VALIDATOR_REGISTRY_LIMIT.toNat
    omega
  -- From `m` to `u`, the key keeps its effective balance or ends within its cap and the charges.
  have unwithdrawnU := unwithdrawn_of_held genesis (history.append tail) .nil pqU rfl fits
    withdrawDelay twoSlots lookahead uniqueU readK (keyK ▸ held)
  have level := StakeFall.run_effective_le_level_of_withdrawable genesis (history.append pre) rest
    .nil pqM caps withinU (Array.getElem?_eq_some_iff.mp foundM).1 unwithdrawnU cover lastOk
  -- The charges before `m` and after it are those of the whole tail.
  have whole := StakeFall.charged_eq j (first ++ last)
  have before := StakeFall.charged_eq j first
  have parts := StakeFall.charged_append j first last
  rw [least, Option.getD_some, atU, ← price, atM]
  rw [atM] at below
  omega

/-- **From PQ, keys held at `u` rise from their least held prices by their headroom charges.**
-/
theorem heldKeys_rise_le_cap {checks : SignatureChecks} {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (history : Run config checks g x) (tail : Run config checks x u) (pq : .pq ≤ x.fork)
    (caps : CapOrder preset) (bands : preset.IncrementWithinUpwardBand)
    (fits : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (unique : PubkeysDistinct x.state) {horizon : Epoch}
    (room : AnchorRegistryRoom preset x.state horizon)
    (inHorizon : getCurrentEpoch u.state ≤ horizon)
    (S : Finset BLSPubkey) (sub : S ⊆ heldRefKeys u.state)
    {high : Nat} (cover : (getCurrentEpoch u.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : tail.balanceEvents high = .ok events) :
    ∑ k ∈ S, (effectiveWeight u.state k - (minWeight tail k).getD 0) ≤
      riseChargesCap x u S events :=
  Finset.sum_le_sum fun _ member =>
    key_rise_cap genesis history tail pq caps bands fits withdrawDelay twoSlots lookahead unique
      room inHorizon (sub member) cover replayed

end RiseCap

/-! ## The balance charges by headroom, and their law -/

section ChargesCap

open DirectSafety Cryptography.Bls

/-- The balance charges a tail observes, at the weights of `coreBalanceDrift`, by headroom.

It is `balanceChargesAt` with `riseChargesCap` for the rises. -/
noncomputable def balanceChargesCap {checks : SignatureChecks} {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) : Nat :=
  2 * fallChargesAt x (tailEvents tail high) +
    riseChargesCap x u (recentRefKeys u.state) (tailEvents tail high) +
    2 * riseChargesCap x u (recentRefKeys u.state \ refKeys u.state) (tailEvents tail high)

/-- The balance charges by headroom are at most those of `balanceChargesAt`. -/
theorem balanceChargesCap_le {checks : SignatureChecks} {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) :
    balanceChargesCap tail high ≤ balanceChargesAt tail high := by
  unfold balanceChargesCap balanceChargesAt
  have one := riseChargesCap_le x u (recentRefKeys u.state) (tailEvents tail high)
  have two := riseChargesCap_le x u (recentRefKeys u.state \ refKeys u.state) (tailEvents tail high)
  omega

/-- The largest balance charges by headroom that a tail observes, up to epoch `high + 1`. -/
noncomputable def derivedBalanceChargesCap {checks : SignatureChecks} {x : ForkedBeaconState preset}
    (high : Nat) : {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => balanceChargesCap (Run.nil : Run config checks x x) high
  | y, .snoc pre step =>
    if (getCurrentEpoch y.state).toNat ≤ high + 1 then
      max (derivedBalanceChargesCap high pre) (balanceChargesCap (pre.snoc step) high)
    else derivedBalanceChargesCap high pre

/-- The observed charges by headroom are at most the observed charges of `riseChargesAt`. -/
theorem derivedBalanceChargesCap_le {checks : SignatureChecks} {x : ForkedBeaconState preset}
    (high : Nat) : ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y),
      derivedBalanceChargesCap high tail ≤ derivedBalanceCharges high tail
  | _, .nil => balanceChargesCap_le _ high
  | _, .snoc pre step => by
    have prior := derivedBalanceChargesCap_le high pre
    simp only [derivedBalanceChargesCap, derivedBalanceCharges]
    split
    · exact max_le_max prior (balanceChargesCap_le _ high)
    · exact prior

/-- The law of `CoreBalanceLaw`, with the balance charges by headroom. -/
def CoreBalanceLawCap (checks : SignatureChecks) (balance : ForkedBeaconState preset → Nat → Nat) :
    Prop :=
  ∀ {g x u : ForkedBeaconState preset}
  (shared : Run config checks g x) (tail : Run config checks x u) (high : Nat),
  Genesis (config := config) (checks := checks) g → CapOrder preset → RingWindow preset →
  preset.IncrementWithinUpwardBand → config.UpgradeDelayFits →
  1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  ∀ horizon : Epoch, AnchorRegistryRoom preset x.state horizon → high + 1 ≤ horizon.toNat →
  shared.RegistrationsPossessed → ¬ LegacyKeyCollision shared.legacyKeys →
  PqInSharedPrefix x → (getCurrentEpoch u.state).toNat ≤ high + 1 →
    coreBalanceDrift tail ≤ balance x high + balanceChargesCap tail high

/-- **The core balance law by headroom**.

It is `coreBalanceLaw` with each rise charged by `riseChargesCap`, through `heldKeys_rise_le_cap`.
-/
theorem coreBalanceLawCap {checks : SignatureChecks} :
    CoreBalanceLawCap (preset := preset) (config := config) checks coreBalanceBudget := by
  intro g x u shared tail high genesis caps ring bands delays withdrawDelay twoSlots horizon room
    inHorizon possessed keys upgraded within
  classical
  have pq : .pq ≤ x.fork := upgraded
  have unique := shared.pubkeysDistinct_of_keys genesis possessed keys
  obtain ⟨events, replayed, -⟩ := shared.balanceEvents_bounded tail genesis high
  have tailEv : tailEvents tail high = events := by
    simp [tailEvents, replayed, Except.toOption]
  have inH : getCurrentEpoch u.state ≤ horizon := UInt64.le_iff_toNat_le.mpr (by omega)
  have falls := refKeys_fall_le genesis shared tail pq caps bands delays withdrawDelay twoSlots
    ring.seedRoom unique room inH within replayed
  have recent := heldKeys_rise_le_cap genesis shared tail pq caps bands delays withdrawDelay
    twoSlots ring.seedRoom unique room inH (recentRefKeys u.state)
    (recentRefKeys_subset_heldRefKeys _) within replayed
  have boundary := heldKeys_rise_le_cap genesis shared tail pq caps bands delays withdrawDelay
    twoSlots ring.seedRoom unique room inH (recentRefKeys u.state \ refKeys u.state)
    (Finset.sdiff_subset.trans (recentRefKeys_subset_heldRefKeys _)) within replayed
  have filtered : ∑ k ∈ (refKeys x.state).filter (¬ SlashedAt u.state ·),
      (effectiveWeight x.state k - (minWeight tail k).getD 0) ≤
      ∑ k ∈ refKeys x.state, (effectiveWeight x.state k - (minWeight tail k).getD 0) :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have fallSplit : ∑ k ∈ refKeys x.state, (StakeFall.penalties (keyPosition x.state k) events +
        StakeFall.partials (keyPosition x.state k) events + StakeFall.windowTerm preset +
          openingDeficitAt x (keyPosition x.state k) +
          StakeFall.openingSweepExcessAt x (keyPosition x.state k)) =
      fallChargesAt x events + StakeFall.windowTerm preset * (refKeys x.state).card +
        openingDeficit x + openingSweepExcess x := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, fallChargesAt,
      openingDeficit, openingSweepExcess]
    ring
  unfold coreBalanceDrift coreBalanceBudget balanceChargesCap
  rw [tailEv]
  omega

end ChargesCap

section BoundaryCharges

open DirectSafety Cryptography.Bls

/-- Current reference keys pay once; only the boundary keys pay three times. -/
theorem balanceChargesCap_eq_boundary {checks : SignatureChecks}
    {x u : ForkedBeaconState preset} (tail : Run config checks x u) (high : Nat) :
    balanceChargesCap tail high =
      2 * fallChargesAt x (tailEvents tail high) +
        riseChargesCap x u (refKeys u.state) (tailEvents tail high) +
        3 * riseChargesCap x u (recentRefKeys u.state \ refKeys u.state)
          (tailEvents tail high) := by
  classical
  have split := Finset.sum_sdiff (f := fun k =>
    riseCapAt x u (keyPosition u.state k) (tailEvents tail high))
    (refKeys_subset_recentRefKeys u.state)
  unfold balanceChargesCap riseChargesCap
  omega

end BoundaryCharges

/-! ## Inactivity at the tail's leak epochs

A score rises by at most the bias in an epoch whose update reads a leak.

Outside a leak the recovery rate, at least the bias, takes at least as much off again.

So along a tail each score is at most its bound at `x` plus the bias per leak epoch. -/

section Leak

open DirectSafety DirectSafety.Apriori.Internal

/-- A slot step counts one leak epoch when it crosses into a new epoch whose update reads a leak.
-/
noncomputable def Step.leakEpoch {checks : SignatureChecks} {z y : ForkedBeaconState preset}
    (step : Step config checks z y) : Nat := by
  classical
  exact match step with
  | .block (fork := _fork) .. => 0
  | .slot _ => if ∃ (cached just : BeaconState preset z.fork), processSlot z.state = .ok cached ∧
      processJustificationAndFinalization cached = .ok just ∧
      isInInactivityLeak just = .ok true ∧ epochAt y = epochAt z + 1 then 1 else 0

/-- The leak epochs of a run: the epochs it crosses into whose update reads a leak. -/
noncomputable def Run.leakEpochs {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (run : Run config checks x y) : Nat :=
  Run.stepSum (fun _ _ step => Step.leakEpoch step) run

/-- A run has at most as many leak epochs as epochs it crosses. -/
theorem Run.leakEpochs_le {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (run : Run config checks x y) : run.leakEpochs ≤ epochAt y - epochAt x := by
  induction run with
  | nil => exact Nat.zero_le _
  | @snoc m z pre step ih =>
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    show pre.leakEpochs + Step.leakEpoch step ≤ _
    cases step with
    | block =>
      simp only [Step.leakEpoch, Nat.add_zero]
      simp only [epochAt] at ih ⊢
      dsimp only at ih mz xm ⊢
      omega
    | slot ok =>
      simp only [Step.leakEpoch]
      split
      · rename_i leaking
        obtain ⟨-, -, -, -, -, next⟩ := leaking
        simp only [epochAt] at ih next ⊢
        omega
      · simp only [epochAt] at ih ⊢
        omega

/-- **Outside a leak the inactivity update raises no score above a bound on the scores.**

A validator that hits the target loses a point, and one that misses gains the bias.

Outside a leak the score then loses the recovery rate, at least the bias. -/
theorem processInactivityUpdates_noLeak {f : Fork} {state after : BeaconState preset f}
    {altair : .altair ≤ f}
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (quiet : isInInactivityLeak state ≠ .ok true)
    (computed : processInactivityUpdates config state altair = .ok after) {bound : Nat}
    (scored : ∀ score ∈ (state.inactivityScores altair).data, score.toNat ≤ bound) :
    ∀ score ∈ (after.inactivityScores altair).data, score.toNat ≤ bound := by
  by_cases genesis : getCurrentEpoch state = GENESIS_EPOCH
  · rw [processInactivityUpdates_genesis altair genesis, Except.ok.injEq] at computed
    subst computed
    exact scored
  obtain ⟨eligible, -, others, each⟩ := processInactivityUpdates_scores genesis computed
  intro score member
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  by_cases named : ∃ index ∈ eligible, index.toNat = i
  · obtain ⟨index, listed, rfl⟩ := named
    obtain ⟨hitters, leak, old, new, -, leakOk, found, found', value⟩ := each index listed
    have notLeak : leak = false := by
      cases leak
      · rfl
      · exact absurd leakOk quiet
    subst notLeak
    rw [Array.getElem?_eq_getElem inside, Option.some.injEq] at found'
    subst found'
    have oldLe := scored old (Array.mem_of_getElem? found)
    simp only [Bool.false_eq_true, ↓reduceIte] at value
    split at value <;> omega
  · have kept := others i fun index listed same => named ⟨index, listed, same⟩
    rw [Array.getElem?_eq_getElem inside] at kept
    exact scored _ (Array.mem_of_getElem? kept.symm)

/-- **From PQ each inactivity score is at most its start's bound plus the bias per leak epoch.**

The recovery rate is at least the bias, as on mainnet (16 against 4). -/
theorem Run.scoresAtMost_leak {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (pq : .pq ≤ x.fork)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (run : Run config checks x y) {bound : Nat} (scored : ScoresAtMost bound x) :
    ScoresAtMost (bound + config.INACTIVITY_SCORE_BIAS.toNat * run.leakEpochs) y := by
  induction run with
  | nil => simpa [Run.leakEpochs, Run.stepSum] using scored
  | @snoc middle last pre step ih =>
    have pqM : .pq ≤ middle.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have sum : (pre.snoc step).leakEpochs = pre.leakEpochs + Step.leakEpoch step := rfl
    rw [sum]
    have grow : ∀ c, ScoresAtMost (bound + config.INACTIVITY_SCORE_BIAS.toNat * pre.leakEpochs)
        ⟨last.fork, last.state⟩ → ScoresAtMost (bound + config.INACTIVITY_SCORE_BIAS.toNat *
          (pre.leakEpochs + c)) last := fun c held altair score member => by
      have := held altair score member
      have : config.INACTIVITY_SCORE_BIAS.toNat * pre.leakEpochs ≤
          config.INACTIVITY_SCORE_BIAS.toNat * (pre.leakEpochs + c) :=
        Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      omega
    cases step with
    | @block f s t engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact grow _ (ScoresAtMost.of_blockKept (processBlock_blockKept blockRun.processedOk) ih)
    | slot ok =>
      obtain ⟨after, afterOk, rfl⟩ := advanceSlotAcross_of_pq pqM ok
      have most := (Step.slot ok).chainStep.epoch_le_succ
      obtain ⟨run, rfl⟩ := advanceSlot_steps afterOk
      obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
      have cached : ScoresAtMost (bound + config.INACTIVITY_SCORE_BIAS.toNat * pre.leakEpochs)
          ⟨middle.fork, run.cached⟩ := by
        intro altair
        rw [cachedEq]
        exact ih altair
      obtain ⟨first, epochedOk⟩ | ⟨_, same⟩ := processEpochIfLastSlot_cases run.epochedOk
      swap
      · refine grow _ fun altair score member => cached altair score ?_
        simpa [AdvanceSlotRun.result, same] using member
      -- The epoch boundary moves the slot into the next epoch.
      have succ : epochAt ⟨middle.fork, run.result⟩ = epochAt middle + 1 := by
        have up : epochAt middle ≤ epochAt ⟨middle.fork, run.result⟩ := by
          simp only [epochAt, getCurrentEpoch_toNat, advanceSlot_slot afterOk]
          exact Nat.div_le_div_right (Nat.le_succ _)
        rcases Nat.lt_or_ge (epochAt middle) (epochAt ⟨middle.fork, run.result⟩) with lt | ge
        · simp only [epochAt] at lt ⊢
          dsimp only at most lt ⊢
          omega
        exfalso
        have equal : epochAt ⟨middle.fork, run.result⟩ = epochAt middle := by omega
        have sum := run.next_toNat
        have zero : run.next.toNat % preset.SLOTS_PER_EPOCH.toNat = 0 := by
          simpa only [UInt64.toNat_mod, UInt64.toNat_zero] using congrArg UInt64.toNat first
        have eq : run.next.toNat / preset.SLOTS_PER_EPOCH.toNat =
            middle.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat := by
          simpa only [epochAt, getCurrentEpoch_toNat] using equal
        have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
          rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with z | p
          · rw [z, Nat.mod_zero] at zero
            omega
          · exact p
        have := Nat.mod_add_div run.next.toNat preset.SLOTS_PER_EPOCH.toNat
        have := Nat.mod_add_div middle.state.slot.toNat preset.SLOTS_PER_EPOCH.toNat
        have := Nat.mod_lt middle.state.slot.toNat positive
        rw [eq, zero] at *
        omega
      by_cases leaking : ∃ (cached just : BeaconState preset middle.fork),
          processSlot middle.state = .ok cached ∧
          processJustificationAndFinalization cached = .ok just ∧
          isInInactivityLeak just = .ok true ∧
          epochAt (⟨middle.fork, run.result⟩ : ForkedBeaconState preset) = epochAt middle + 1
      · have one : Step.leakEpoch (Step.slot ok) = 1 := by
          simp only [Step.leakEpoch]
          split
          · rfl
          · contradiction
        rw [one]
        intro altair score member
        have raised := processEpoch_scoreBound altair (cached altair) epochedOk score member
        rw [Nat.mul_add, Nat.mul_one]
        omega
      · refine grow _ fun altair score member => ?_
        refine processEpoch_scoreBound_of_update altair epochedOk
          (fun just mid justOk updateOk => ?_) score member
        refine processInactivityUpdates_noLeak recovers (fun leak => leaking
          ⟨run.cached, just, run.cachedOk, justOk, leak, succ⟩) updateOk fun s inside => ?_
        rw [processJustificationAndFinalization_inactivityScores justOk] at inside
        exact cached altair s inside

open DirectSafety DirectSafety.Apriori.Internal in
/-- **`epochReplay_penaltyDebits_priced` at any cap `c` on the scores at the rewards pass.** -/
theorem epochReplay_penaltyDebits_priced_cap {f : Fork} {checks : SignatureChecks} (pq : .pq ≤ f)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {u cached : BeaconState preset f} {post : BalanceReplay preset f}
    (cachedOk : processSlot u = .ok cached)
    (replayOk : epochBalanceReplay (config := config) (checks := checks) cached = .ok post)
    (wellFormed : AttestingSetsWellFormed u) (indexable : u.RegistryIndexable)
    {c : Nat} (passCap : ∀ just pass, EpochStage.Edge config checks .justification cached just →
      EpochStage.Edge config checks .inactivity just pass → ∀ (j : Nat) (score : UInt64),
        (pass.inactivityScores (Nat.le_trans (by decide) pq)).data[j]? = some score →
          score.toNat ≤ c)
    (S : Finset Nat) (inside : ∀ j ∈ S, j < u.validators.data.size)
    {E O T U : Nat} (weight : ∑ j ∈ S, eligibleWeight u j ≤ E)
    (orbitLe : ∀ set, getAttestingSet u pq (getPreviousEpoch u) = .ok set →
      orbitWeight u set S ≤ O)
    (floor : ∀ total, getBaseRewardTotal config u = .ok total → T ≤ total.toNat)
    (positive : 0 < T)
    (uplift : ∀ set, getAttestingSet u pq (getPreviousEpoch u) = .ok set →
      set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ j ∈ S, (post.2.map (penaltyDebit j)).sum ≤
      ((participationFlagWeight f ⟨0, by decide⟩).toNat +
          (participationFlagWeight f ⟨1, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat * E / (WEIGHT_DENOMINATOR.toNat * T.sqrt) +
        (U - 1) * (((participationFlagWeight f ⟨0, by decide⟩).toNat +
          (participationFlagWeight f ⟨1, by decide⟩).toNat) *
          preset.BASE_REWARD_FACTOR.toNat * O / (WEIGHT_DENOMINATOR.toNat * T.sqrt)) +
        E * c /
          (config.INACTIVITY_SCORE_BIAS.toNat *
            (parameters preset f).INACTIVITY_PENALTY_QUOTIENT.toNat) := by
  have altair : .altair ≤ f := Nat.le_trans (by decide) pq
  obtain ⟨just, pass, rewarded, later, justified, updated, rewardedOk, split, laterSources,
    -⟩ := epochReplay_events altair (epochBalanceReplay_trace replayOk)
  obtain ⟨validators, slot, sets, wellKept, indexKept⟩ :=
    epochPass_kept lookahead cachedOk justified updated
  -- The later events record no penalty debit.
  have laterZero : ∀ j, (later.map (penaltyDebit j)).sum = 0 := fun j =>
    List.sum_eq_zero fun _ member => by
      obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
      simp only [penaltyDebit]
      rcases laterSources e inside with s | s | s | ⟨_, s⟩ <;> simp [s]
  have total : ∑ j ∈ S, (post.2.map (penaltyDebit j)).sum =
      ∑ j ∈ S, (rewarded.2.map (penaltyDebit j)).sum := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [split, List.map_append, List.sum_append, laterZero, Nat.add_zero]
  rw [total]
  -- The pass reads the previous epoch's set, or records no debit.
  have passInside : ∀ j ∈ S, j < pass.validators.data.size := fun j member => by
    rw [validators]
    exact inside j member
  rcases replayRewards_read_pq pq rewardedOk with quiet | ⟨set, read⟩
  · rw [Finset.sum_eq_zero fun j _ => quiet j]
    exact Nat.zero_le _
  rcases replayRewards_penalty_scalar_cases altair (indexKept indexable) rewardedOk S passInside
    with ⟨totalGwei, -, totalOk, -⟩ | quiet
  swap
  · rw [quiet]
    exact Nat.zero_le _
  -- The pass reads the validators and the slot of `u`, so its reads are those at `u`.
  have previous : getPreviousEpoch pass = getPreviousEpoch u := by
    simp only [getPreviousEpoch, getCurrentEpoch, slot]
  have totalAtU : getBaseRewardTotal config u = .ok totalGwei := by
    rw [← totalOk]
    unfold getBaseRewardTotal getTotalActiveStake getTotalBalance getCurrentEpoch
    simp only [pq, ↓reduceIte]
    rw [validators, slot]
  have readAtU : getAttestingSet u pq (getPreviousEpoch u) = .ok set := by
    rw [← previous, ← sets.getAttestingSet_eq pq]
    exact read
  have weightAtPass : ∑ j ∈ S, eligibleWeight pass j ≤ E := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) weight
    simp only [eligibleWeight, previous, validators]
  have orbitAtPass : orbitWeight pass set S ≤ O := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) (orbitLe set readAtU)
    simp only [eligibleWeight, previous, validators]
  exact passPenalties_le_priced pq (indexKept indexable) (wellKept wellFormed) read rewardedOk
    totalOk S passInside
    (fun j _ score found => passCap just pass justified updated j score found)
    weightAtPass orbitAtPass (floor totalGwei totalAtU) positive (uplift set readAtU)

/-- The inactivity quotient from PQ: the score bias times the inactivity penalty quotient. -/
def inactivityQuotient (preset : Preset) (config : Config) : Nat :=
  config.INACTIVITY_SCORE_BIAS.toNat * (parameters preset .pq).INACTIVITY_PENALTY_QUOTIENT.toNat

/-- A slot step counts one when it crosses into a new epoch. -/
def Step.epochCross {checks : SignatureChecks} {z y : ForkedBeaconState preset}
    (step : Step config checks z y) : Nat :=
  match step with
  | .block (fork := _fork) .. => 0
  | .slot _ => if epochAt y = epochAt z + 1 then 1 else 0

/-- **The penalty price of a run at its leak epochs.**

Each epoch it crosses is charged the flag price `F`, and the inactivity of weight `E`.

The inactivity reads the score bound through that epoch: `bound` plus the bias per leak epoch. -/
noncomputable def Run.leakPenaltyPrice {checks : SignatureChecks} {x : ForkedBeaconState preset}
    (F E bound : Nat) : {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | _, .snoc pre step => Run.leakPenaltyPrice F E bound pre + Step.epochCross step *
      (F + E * (bound + config.INACTIVITY_SCORE_BIAS.toNat * (pre.snoc step).leakEpochs) /
        inactivityQuotient preset config)

/-- From PQ, the weights of the flag penalties and the inactivity quotient are those of PQ. -/
theorem pq_penalty_constants {f : Fork} (pq : .pq ≤ f) :
    (∀ flag, participationFlagWeight f flag = participationFlagWeight .pq flag) ∧
      config.INACTIVITY_SCORE_BIAS.toNat * (parameters preset f).INACTIVITY_PENALTY_QUOTIENT.toNat =
        inactivityQuotient preset config := by
  obtain rfl := fork_eq_pq_of_le pq
  exact ⟨fun _ => rfl, rfl⟩

open DirectSafety DirectSafety.Apriori.Internal in
/-- **From PQ, a run's penalty and inactivity debits over `S`, at its leak epochs.**

The premises are those of `Run.penaltyDebits_priced`, with a recovery rate of at least the bias.

Each epoch is priced at the score bound through it (`Run.scoresAtMost_leak`), not at the run's end.
-/
theorem Run.penaltyDebits_leak {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : run.balanceEvents high = .ok events)
    (S : Finset Nat) (inside : ∀ j ∈ S, j < x.state.validators.data.size)
    (wellFormed : AttestingSetsWellFormed x.state) {bound : Nat} (scored : ScoresAtMost bound x)
    {E O T U : Nat} (positive : 0 < T)
    (indexable : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → m.state.RegistryIndexable)
    (weight : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest →
      ∑ j ∈ S, eligibleWeight m.state j ≤ E)
    (orbitLe : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set S ≤ O)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), run = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ j ∈ S, (events.map (penaltyDebit j)).sum ≤
      run.leakPenaltyPrice (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T)
        E bound := by
  induction run generalizing events with
  | nil =>
    cases replayed
    simp
  | @snoc m z pre step ih =>
    have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨earlier, earlierOk, last⟩ := replayed
    have prior := ih earlierOk (fun pre' rest' same => indexable pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => weight pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => orbitLe pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => floor pre' (rest'.snoc step)
      (by rw [same]; rfl)) (fun pre' rest' same => uplift pre' (rest'.snoc step)
      (by rw [same]; rfl))
    simp only [Run.leakPenaltyPrice]
    split at last
    swap
    · simp only [pure, Except.pure, Except.ok.injEq] at last
      subst last
      omega
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
    obtain ⟨added, addedOk, rfl⟩ := last
    simp only [List.map_append, List.sum_append, Finset.sum_add_distrib]
    cases step with
    | block engine signed due ok =>
      have free := Step.block_balanceEvents_no_penalties addedOk
      have zero : ∀ j, (added.map (penaltyDebit j)).sum = 0 := fun j =>
        List.sum_eq_zero fun _ member => by
          obtain ⟨e, inside, rfl⟩ := List.mem_map.mp member
          simp [penaltyDebit, (free e inside).1, (free e inside).2]
      simp only [zero, Finset.sum_const_zero, Nat.add_zero]
      omega
    | slot ok =>
      rcases slot_events_pq ok forkM addedOk with
        rfl | ⟨cached, post, cachedOk, replayOk, rfl, next⟩
      · simp only [List.map_nil, List.sum_nil, Finset.sum_const_zero, Nat.add_zero]
        omega
      have cross : Step.epochCross (Step.slot ok) = 1 := by
        simp only [Step.epochCross, ← next, ↓reduceIte]
      rw [cross, Nat.one_mul]
      have split : pre.snoc (Step.slot ok) = pre.append (Run.nil.snoc (Step.slot ok)) := rfl
      have altair : .altair ≤ m.fork := Nat.le_trans (by decide) forkM
      have scoredM := pre.scoresAtMost_leak pq recovers scored
      have sum : (pre.snoc (Step.slot ok)).leakEpochs =
          pre.leakEpochs + Step.leakEpoch (Step.slot ok) := rfl
      -- The pass reads each score at most at the bound through this epoch.
      have passCap : ∀ just pass, EpochStage.Edge config checks .justification cached just →
          EpochStage.Edge config checks .inactivity just pass → ∀ (j : Nat) (score : UInt64),
            (pass.inactivityScores (Nat.le_trans (by decide) forkM)).data[j]? = some score →
              score.toNat ≤ bound + config.INACTIVITY_SCORE_BIAS.toNat *
                (pre.snoc (Step.slot ok)).leakEpochs := by
        intro just pass justified updated j score found
        have justOk : processJustificationAndFinalization cached = .ok just := justified
        rw [sum]
        by_cases leaking : isInInactivityLeak just = .ok true
        · have one : Step.leakEpoch (Step.slot ok) = 1 := by
            simp only [Step.leakEpoch]
            split
            · rfl
            · rename_i no
              exact absurd ⟨cached, just, cachedOk, justOk, leaking, next.symm⟩ no
          rw [one, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc]
          exact ScoresAtMost.pass altair scoredM cachedOk justified updated j score found
        · have updateOk : processInactivityUpdates config just altair = .ok pass := by
            simpa only [EpochStage.Edge, altair, ↓reduceDIte] using updated
          have capped := processInactivityUpdates_noLeak recovers leaking updateOk
            (bound := bound + config.INACTIVITY_SCORE_BIAS.toNat * pre.leakEpochs)
            fun s member => by
              rw [processJustificationAndFinalization_inactivityScores justOk] at member
              obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
              exact scoredM altair s member
          have := capped score (Array.mem_of_getElem? found)
          have : config.INACTIVITY_SCORE_BIAS.toNat * pre.leakEpochs ≤
              config.INACTIVITY_SCORE_BIAS.toNat *
                (pre.leakEpochs + Step.leakEpoch (Step.slot ok)) :=
            Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
          omega
      have sizes := registryGrows_of_chainSteps pre.chainSteps
      have wellM := pre.attestingSetsWellFormed lookahead wellFormed
      have priced := epochReplay_penaltyDebits_priced_cap (checks := checks) forkM lookahead
        cachedOk replayOk wellM (indexable pre _ split) passCap S
        (fun j member => Nat.lt_of_lt_of_le (inside j member) sizes)
        (weight pre _ split) (orbitLe pre _ split forkM) (floor pre _ split) positive
        (uplift pre _ split forkM)
      obtain ⟨weights, quotient⟩ := pq_penalty_constants (preset := preset) (config := config) forkM
      simp only [weights, quotient] at priced
      have key : ∑ j ∈ S, (post.2.map (penaltyDebit j)).sum ≤
          flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T +
            E * (bound + config.INACTIVITY_SCORE_BIAS.toNat *
              (pre.snoc (Step.slot ok)).leakEpochs) / inactivityQuotient preset config := priced
      omega

/-- **The penalty price of `n` epochs with at most `L` leak epochs, the leak first.**

Epoch `e` is charged at the score bound `bound` plus the bias for `min (e + 1) L` leak epochs. -/
def leakPenaltySum (preset : Preset) (config : Config) (F E bound n L : Nat) : Nat :=
  ∑ e ∈ Finset.range n, (F + E * (bound + config.INACTIVITY_SCORE_BIAS.toNat * min (e + 1) L) /
    inactivityQuotient preset config)

/-- **A run with at most `L` leak epochs is priced at most `leakPenaltySum` over its epochs.**

`L = 0` is a tail with no leak, and `L` the epochs crossed is the worst case. -/
theorem Run.leakPenaltyPrice_le {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (F E bound : Nat) {L : Nat} (few : run.leakEpochs ≤ L) :
    run.leakPenaltyPrice F E bound ≤
      leakPenaltySum preset config F E bound (epochAt y - epochAt x) L := by
  induction run with
  | nil => exact Nat.zero_le _
  | @snoc m z pre step ih =>
    have xm := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
    have mz := UInt64.le_iff_toNat_le.mp step.chainStep.currentEpoch_le
    have sum : (pre.snoc step).leakEpochs = pre.leakEpochs + Step.leakEpoch step := rfl
    have prior := ih (by omega)
    have within := (pre.snoc step).leakEpochs_le
    simp only [Run.leakPenaltyPrice]
    have grows : leakPenaltySum preset config F E bound (epochAt m - epochAt x) L ≤
        leakPenaltySum preset config F E bound (epochAt z - epochAt x) L :=
      Finset.sum_le_sum_of_subset (Finset.range_mono (by simp only [epochAt] at xm mz ⊢; omega))
    have cases : Step.epochCross step = 0 ∨
        Step.epochCross step = 1 ∧ epochAt z = epochAt m + 1 := by
      cases step with
      | block => exact .inl rfl
      | slot ok =>
        simp only [Step.epochCross]
        split
        · exact .inr ⟨rfl, by assumption⟩
        · exact .inl rfl
    rcases cases with zero | ⟨one, next⟩
    · rw [zero, Nat.zero_mul, Nat.add_zero]
      exact prior.trans grows
    rw [one, Nat.one_mul]
    have count : epochAt z - epochAt x = (epochAt m - epochAt x) + 1 := by
      simp only [epochAt] at xm next ⊢
      omega
    rw [count, leakPenaltySum, Finset.sum_range_succ]
    refine Nat.add_le_add prior (Nat.add_le_add_left (Nat.div_le_div_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _))) _)
    rw [count] at within
    omega

open DirectSafety DirectSafety.Apriori.Internal in
/-- **`Run.penalties_sum_le_slashed` at the tail's leak epochs.**

The debits are priced by `Run.penaltyDebits_leak`; the slashing charges are as there. -/
theorem Run.penalties_sum_le_slashed_leak {checks : SignatureChecks}
    {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (short : (getCurrentEpoch y.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) (S : Finset ValidatorIndex)
    (inside : ∀ v ∈ S, v.toNat < x.state.validators.data.size)
    (unslashed : ∀ v ∈ S, slashedFlagAt x.state v.toNat ≠ some true)
    {bound : Nat} (scored : ScoresAtMost bound x)
    {E O T U : Nat} (positive : 0 < T)
    (weight : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∑ v ∈ S, eligibleWeight m.state v.toNat ≤ E)
    (orbitLe : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        orbitWeight m.state set (S.image UInt64.toNat) ≤ O)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ v ∈ S, StakeFall.penalties v.toNat events ≤
      tail.leakPenaltyPrice (flagPenaltyPrice preset E T + (U - 1) * flagPenaltyPrice preset O T)
          E bound +
        (S.image UInt64.toNat ∩ newlySlashed x y).card *
          (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) := by
  have indexable : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → m.state.RegistryIndexable :=
    fun pre _ _ => ((history.append pre).invariant genesis.invariant).registryIndexable
  set c := preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
    preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat
  have wellFormed : AttestingSetsWellFormed x.state :=
    history.attestingSetsWellFormed lookahead
      (.of_lt (by rw [genesis.phase0]; decide) _)
  simp only [penalties_eq_debits_add_slashingFalls, Finset.sum_add_distrib]
  apply Nat.add_le_add
  · rw [sum_toNat_image S (fun j => (events.map (penaltyDebit j)).sum)]
    refine tail.penaltyDebits_leak pq lookahead recovers replayed (S.image UInt64.toNat) ?_
      wellFormed scored positive indexable ?_ orbitLe floor uplift
    · intro j member
      obtain ⟨v, chosen, rfl⟩ := Finset.mem_image.mp member
      exact inside v chosen
    · intro m toM rest same
      rw [← sum_toNat_image S (eligibleWeight m.state)]
      exact weight toM rest same
  · rw [sum_toNat_image S (fun j => slashingFalls j events)]
    obtain ⟨-, once⟩ := history.whistleblower_sites genesis tail pq caps raised replayed
    -- Each position pays at most one charge, and only if the tail newly slashes it.
    have each : ∀ j ∈ S.image UInt64.toNat,
        slashingFalls j events ≤ if j ∈ newlySlashed x y then c else 0 := by
      intro j member
      obtain ⟨v, chosen, rfl⟩ := Finset.mem_image.mp member
      obtain ⟨w, found⟩ : ∃ w, x.state.validators.data[v.toNat]? = some w :=
        ⟨_, Array.getElem?_eq_getElem (inside v chosen)⟩
      have open' : w.slashed = false := by
        have := unslashed v chosen
        simp only [slashedFlagAt, found, Option.map_some, ne_eq, Option.some.injEq] at this
        simpa using this
      have falls := Run.slashingFalls_le_countP genesis history tail pq caps raised delay short
        replayed
        found open' v.toNat_lt
      have counted : events.countP (newlySlashedBy v.toNat) ≤
          if v.toNat ∈ newlySlashed x y then 1 else 0 := by
        have one := once v.toNat
        split
        · rename_i fresh
          exact one.trans (by split <;> omega)
        · rename_i old
          have unmarked : (!(x.state.validators.data[v.toNat]?.map (·.slashed)).getD false &&
              (y.state.validators.data[v.toNat]?.map (·.slashed)).getD false) = false := by
            cases marked : (!(x.state.validators.data[v.toNat]?.map (·.slashed)).getD false &&
                (y.state.validators.data[v.toNat]?.map (·.slashed)).getD false)
            · rfl
            · exfalso
              apply old
              refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, marked⟩
              by_contra outside
              simp [Array.getElem?_eq_none (Nat.le_of_not_lt outside)] at marked
          simp only [unmarked, Bool.false_eq_true, ↓reduceIte] at one
          exact one
      refine falls.trans ?_
      split
      · rename_i fresh
        simp only [fresh, ↓reduceIte] at counted
        simpa using Nat.mul_le_mul_right c counted
      · rename_i old
        simp only [old, ↓reduceIte, Nat.le_zero] at counted
        rw [counted, Nat.zero_mul]
    refine (Finset.sum_le_sum each).trans (le_of_eq ?_)
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Finset.filter_mem_eq_inter]

open DirectSafety DirectSafety.Apriori.Internal in
/-- **From PQ, the penalties of positions of `x` unslashed there, at an orbit weight `O`.**

It is `Run.penalties_sum_le_slashed_leak` with the weights read from the caps.

`P` weighs at most `P.card` caps, and its orbit members at most `O`. -/
theorem Run.penalties_positions_le_of_orbit {checks : SignatureChecks}
    {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (short : (getCurrentEpoch y.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) (P : Finset Nat)
    (inside : ∀ j ∈ P, j < x.state.validators.data.size)
    (unslashed : ∀ j ∈ P, slashedFlagAt x.state j ≠ some true)
    {bound : Nat} (scored : ScoresAtMost bound x) {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    {O : Nat}
    (orbitLe : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        ∀ P : Finset Nat, orbitWeight m.state set P ≤ O) :
    ∑ j ∈ P, StakeFall.penalties j events ≤
      tail.leakPenaltyPrice
          (flagPenaltyPrice preset (P.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T +
            (U - 1) * flagPenaltyPrice preset O T)
          (P.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) bound +
        (newlySlashed x y).card *
          (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) := by
  have indexX : x.state.RegistryIndexable := (history.invariant genesis.invariant).registryIndexable
  set S := P.image Nat.toUInt64
  have back : S.image UInt64.toNat = P := by
    ext j
    simp only [S, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨i, member, rfl⟩, rfl⟩
      rw [toNat_toUInt64_of_indexable indexX (inside i member)]
      exact member
    · intro member
      exact ⟨_, ⟨j, member, rfl⟩, toNat_toUInt64_of_indexable indexX (inside j member)⟩
  have card : S.card = P.card := by
    refine le_antisymm Finset.card_image_le ?_
    calc P.card = (S.image UInt64.toNat).card := by rw [back]
      _ ≤ S.card := Finset.card_image_le
  have main := Run.penalties_sum_le_slashed_leak genesis history tail pq caps raised lookahead delay
    recovers short replayed S (fun v member => by
      have := inside v.toNat (back ▸ Finset.mem_image_of_mem _ member)
      exact this)
    (fun v member => unslashed v.toNat (back ▸ Finset.mem_image_of_mem _ member)) scored
    (E := S.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
    (O := O) positive
    (fun pre _ _ => by
      have late : Fork.pq ≤ _ := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
      calc ∑ v ∈ S, eligibleWeight _ v.toNat
          ≤ ∑ _v ∈ S, preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat :=
            Finset.sum_le_sum fun v _ =>
              eligibleWeight_le_max genesis (history.append pre) caps
                (fun _ => raised (Nat.le_trans (by decide) pq)) late v.toNat
        _ = S.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
            rw [Finset.sum_const, smul_eq_mul])
    (fun pre rest split late set read => orbitLe pre rest split late set read _) floor uplift
  rw [sum_toNat_image S (fun j => StakeFall.penalties j events), back, card] at main
  have fewer : (P ∩ newlySlashed x y).card ≤ (newlySlashed x y).card :=
    Finset.card_le_card Finset.inter_subset_right
  have := Nat.mul_le_mul_right (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
    preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) fewer
  omega

/-- **From PQ, the penalties of positions of `x` unslashed there, at the tail's leak epochs.**

It is `Run.penalties_positions_le_of_orbit` with the orbit at `ORBIT_SIZE` caps. -/
theorem Run.penalties_positions_le {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (short : (getCurrentEpoch y.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) (P : Finset Nat)
    (inside : ∀ j ∈ P, j < x.state.validators.data.size)
    (unslashed : ∀ j ∈ P, slashedFlagAt x.state j ≠ some true)
    {bound : Nat} (scored : ScoresAtMost bound x) {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ j ∈ P, StakeFall.penalties j events ≤
      tail.leakPenaltyPrice
          (flagPenaltyPrice preset (P.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T +
            (U - 1) * flagPenaltyPrice preset
              (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T)
          (P.card * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) bound +
        (newlySlashed x y).card *
          (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) := by
  refine Run.penalties_positions_le_of_orbit genesis history tail pq caps raised lookahead delay
    recovers short replayed P inside unslashed scored positive floor uplift
    (O := config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) ?_
  intro m pre rest split late set read P
  exact orbitWeight_le_orbitSize genesis (history.append pre) caps
    (fun _ => raised (Nat.le_trans (by decide) pq)) late read P

end Leak

/-- The penalty price at the leak epochs grows with the flag price and the weight. -/
theorem Run.leakPenaltyPrice_mono {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (run : Run config checks x y) {F F' E E' : Nat} (bound : Nat) (flags : F ≤ F')
    (weights : E ≤ E') : run.leakPenaltyPrice F E bound ≤ run.leakPenaltyPrice F' E' bound := by
  induction run with
  | nil => exact Nat.le_refl _
  | snoc pre step ih =>
    simp only [Run.leakPenaltyPrice]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (Nat.add_le_add flags
      (Nat.div_le_div_right (Nat.mul_le_mul_right _ weights))))

/-- The flag penalty price grows with the weight. -/
theorem flagPenaltyPrice_mono {E E' : Nat} (T : Nat) (weights : E ≤ E') :
    flagPenaltyPrice preset E T ≤ flagPenaltyPrice preset E' T :=
  Nat.div_le_div_right (Nat.mul_le_mul_left _ weights)

/-! ## The headline: the balance charges by headroom, at the tail's leak epochs -/

section Headline

open DirectSafety Cryptography.Bls

/-- What the partial withdrawals pay the keys `K`, each at its first position at `s`. -/
noncomputable def partialsOf (s : ForkedBeaconState preset) (K : Finset BLSPubkey)
    (events : List (BalanceEvent preset)) : Nat :=
  ∑ k ∈ K, StakeFall.partials (keyPosition s.state k) events

/-- The headroom of the keys `K` held at `u`, each at its first position there.

A key present at `x` has its cap at `u` less its effective balance at `x`.

Another key has its effective balance at `u`. -/
noncomputable def headroomOf (x u : ForkedBeaconState preset) (K : Finset BLSPubkey) : Nat :=
  ∑ k ∈ K, if keyPosition u.state k < x.state.validators.data.size then
    StakeFall.capAt u (keyPosition u.state k) - effectiveAt x (keyPosition u.state k)
  else effectiveAt u (keyPosition u.state k)

/-- The opening deficit and the sweep excess at `x` of the keys `K`, at their positions at `u`. -/
noncomputable def deficitOf (x u : ForkedBeaconState preset) (K : Finset BLSPubkey) : Nat :=
  ∑ k ∈ K, (openingDeficitAt x (keyPosition u.state k) +
    StakeFall.openingSweepExcessAt x (keyPosition u.state k))

/-- The penalty price of `n` keys' positions over a tail, at its leak epochs, before slashings.

`O` is the weight of the orbit members. -/
noncomputable def keysPenaltyPriceOrbit {checks : SignatureChecks}
    {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (n T U bound O : Nat) : Nat :=
  tail.leakPenaltyPrice
    (flagPenaltyPrice preset (n * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T +
      (U - 1) * flagPenaltyPrice preset O T)
    (n * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) bound

/-- The penalty price at `ORBIT_SIZE` caps of orbit weight. -/
noncomputable def keysPenaltyPrice {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) (n T U bound : Nat) : Nat :=
  keysPenaltyPriceOrbit tail n T U bound
    (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat)

open DirectSafety.Apriori.Internal in
/-- The penalties of keys at positions inside `x`, unslashed there, at an orbit weight `O`. -/
theorem Run.penalties_keys_le_of_orbit {checks : SignatureChecks}
    {g x y : ForkedBeaconState preset} {fork : Fork} {s : BeaconState preset fork}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (short : (getCurrentEpoch y.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) (K : Finset BLSPubkey) {n : Nat}
    (few : K.card ≤ n) (present : ∀ k ∈ K, ∃ v ∈ s.validators.data.toList, v.pubkey = k)
    (inside : ∀ k ∈ K, keyPosition s k < x.state.validators.data.size)
    (unslashed : ∀ k ∈ K, slashedFlagAt x.state (keyPosition s k) ≠ some true)
    {bound : Nat} (scored : ScoresAtMost bound x) {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    {O : Nat}
    (orbitLe : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        ∀ P : Finset Nat, orbitWeight m.state set P ≤ O) :
    ∑ k ∈ K, StakeFall.penalties (keyPosition s k) events ≤
      keysPenaltyPriceOrbit tail n T U bound O +
        (newlySlashed x y).card *
          (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) := by
  rw [sum_keyPosition_eq K present (fun j => StakeFall.penalties j events)]
  have main := Run.penalties_positions_le_of_orbit genesis history tail pq caps raised lookahead
    delay
    recovers short replayed (K.image (keyPosition s))
    (fun j member => by
      obtain ⟨k, mem, rfl⟩ := Finset.mem_image.mp member
      exact inside k mem)
    (fun j member => by
      obtain ⟨k, mem, rfl⟩ := Finset.mem_image.mp member
      exact unslashed k mem) scored positive floor uplift orbitLe
  have card : (K.image (keyPosition s)).card ≤ n := Finset.card_image_le.trans few
  have mono := tail.leakPenaltyPrice_mono bound
    (Nat.add_le_add (flagPenaltyPrice_mono (preset := preset) T
      (Nat.mul_le_mul_right preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat card))
      (Nat.le_refl ((U - 1) * flagPenaltyPrice preset O T)))
    (Nat.mul_le_mul_right preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat card)
  unfold keysPenaltyPriceOrbit
  omega

/-- The penalties of keys at positions inside `x`, unslashed there, at the price of `n ≥` keys. -/
theorem Run.penalties_keys_le {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    {fork : Fork} {s : BeaconState preset fork}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (short : (getCurrentEpoch y.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events) (K : Finset BLSPubkey) {n : Nat}
    (few : K.card ≤ n) (present : ∀ k ∈ K, ∃ v ∈ s.validators.data.toList, v.pubkey = k)
    (inside : ∀ k ∈ K, keyPosition s k < x.state.validators.data.size)
    (unslashed : ∀ k ∈ K, slashedFlagAt x.state (keyPosition s k) ≠ some true)
    {bound : Nat} (scored : ScoresAtMost bound x) {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    ∑ k ∈ K, StakeFall.penalties (keyPosition s k) events ≤
      keysPenaltyPrice tail n T U bound +
        (newlySlashed x y).card *
          (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) := by
  refine Run.penalties_keys_le_of_orbit genesis history tail pq caps raised lookahead delay recovers
    short replayed K few present inside unslashed scored positive floor uplift
    (O := config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) ?_
  intro m pre rest split late set read P
  exact orbitWeight_le_orbitSize genesis (history.append pre) caps
    (fun _ => raised (Nat.le_trans (by decide) pq)) late read P

open DirectSafety.Apriori.Internal in
/-- **The headline, from PQ: a tail's balance charges by headroom, at an orbit weight `O`.**

The tail runs from `x`, on a run from genesis, to `u` within the horizon `high + 1`.

It ends short of half a slashings vector after `x`, and the recovery rate is at least the bias.

At each state that splits it the base-reward total is at least `T`.

There a seat has at most `U` candidates, and the previous epoch's orbit weighs at most `O`.

The scores at `x` are at most `bound`.

Then twice the falls and three times the rises are at most:

- the penalties of `refKeys x` and of the recent keys at `u`, each at `Run.leakPenaltyPrice`;
- one slashing charge per newly slashed position, for each;
- the observed partials of those keys, their headroom (`headroomOf`) and their opening deficit;
- the window term of each recent key.

The recent keys at `u` count once for the boundary keys too, which are among them. -/
theorem Run.balanceChargesCap_le_priced_of_orbit {checks : SignatureChecks}
    {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    {bound : Nat} (scored : ScoresAtMost bound x) {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    {O : Nat}
    (orbitLe : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        ∀ P : Finset Nat, orbitWeight m.state set P ≤ O) :
    balanceChargesCap tail high ≤
      2 * (keysPenaltyPriceOrbit tail (refKeys x.state).card T U bound O +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsOf x (refKeys x.state) events) +
        3 * (keysPenaltyPriceOrbit tail (recentRefKeys u.state).card T U bound O +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsOf u (recentRefKeys u.state) events +
          (recentRefKeys u.state).card * StakeFall.windowTerm preset +
          headroomOf x u (recentRefKeys u.state) + deficitOf x u (recentRefKeys u.state)) := by
  classical
  have tailEv : tailEvents tail high = events := by
    simp [tailEvents, replayed, Except.toOption]
  -- The falls: the penalties of `refKeys x` at their positions there, and their partials.
  have presentX : ∀ k ∈ refKeys x.state, ∃ v ∈ x.state.validators.data.toList, v.pubkey = k :=
    fun k member => present_of_recentRefKeys (refKeys_subset_recentRefKeys _ member)
  have fallPen := Run.penalties_keys_le_of_orbit genesis history tail pq caps raised lookahead delay
    recovers short replayed (refKeys x.state) (Nat.le_refl _) presentX
    (fun k member => keyPosition_lt (presentX k member))
    (fun k member flagged => by
      obtain ⟨v, read, key⟩ := keyPosition_spec (presentX k member)
      simp only [slashedFlagAt, read, Option.map_some, Option.some.injEq] at flagged
      simp only [refKeys, Finset.mem_filter] at member
      exact member.2 ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? read), key, flagged⟩)
    scored positive floor uplift orbitLe
  have fallEq : fallChargesAt x events =
      ∑ k ∈ refKeys x.state, StakeFall.penalties (keyPosition x.state k) events +
        partialsOf x (refKeys x.state) events := by
    simp only [fallChargesAt, partialsOf, Finset.sum_add_distrib]
  -- The rises: the boundary keys are among the recent keys.
  have boundary : riseChargesCap x u ((recentRefKeys u.state) \ refKeys u.state) events ≤
      riseChargesCap x u (recentRefKeys u.state) events :=
    Finset.sum_le_sum_of_subset Finset.sdiff_subset
  -- Each recent key pays at most its headroom form.
  have each : ∀ k ∈ (recentRefKeys u.state), riseCapAt x u (keyPosition u.state k) events ≤
      (if keyPosition u.state k < x.state.validators.data.size then
          StakeFall.penalties (keyPosition u.state k) events else 0) +
        StakeFall.partials (keyPosition u.state k) events + StakeFall.windowTerm preset +
        (if keyPosition u.state k < x.state.validators.data.size then
            StakeFall.capAt u (keyPosition u.state k) - effectiveAt x (keyPosition u.state k)
          else effectiveAt u (keyPosition u.state k)) +
        (openingDeficitAt x (keyPosition u.state k) +
          StakeFall.openingSweepExcessAt x (keyPosition u.state k)) := by
    intro k _
    refine (Nat.min_le_right _ _).trans ?_
    by_cases here : keyPosition u.state k < x.state.validators.data.size
    · simp only [here, ↓reduceIte]
      omega
    · simp only [here, ↓reduceIte]
      omega
  have riseSum := Finset.sum_le_sum each
  simp only [Finset.sum_add_distrib] at riseSum
  rw [← Finset.sum_filter] at riseSum
  have presentU : ∀ k ∈ (recentRefKeys u.state),
      ∃ v ∈ u.state.validators.data.toList, v.pubkey = k :=
    fun k member => present_of_recentRefKeys member
  have risePen := Run.penalties_keys_le_of_orbit genesis history tail pq caps raised lookahead delay
    recovers short replayed ((recentRefKeys u.state).filter
      (fun k => keyPosition u.state k < x.state.validators.data.size))
    ((Finset.card_filter_le _ _).trans (Nat.le_refl (recentRefKeys u.state).card))
    (fun k member => presentU k (Finset.mem_filter.mp member).1)
    (fun k member => (Finset.mem_filter.mp member).2)
    (fun k member flagged => by
      obtain ⟨inR, -⟩ := Finset.mem_filter.mp member
      obtain ⟨v, read, key⟩ := keyPosition_spec (presentU k inR)
      cases readX : x.state.validators.data[keyPosition u.state k]? with
      | none => simp [slashedFlagAt, readX] at flagged
      | some w =>
        simp only [slashedFlagAt, readX, Option.map_some, Option.some.injEq] at flagged
        obtain ⟨w', readU, marked⟩ := tail.slashedPersistence _ w readX flagged
        rw [read, Option.some.injEq] at readU
        subst readU
        simp only [recentRefKeys, Finset.mem_filter] at inR
        exact inR.2 ⟨v, Array.mem_toList_iff.mpr (Array.mem_of_getElem? read), key, marked⟩)
    scored positive floor uplift orbitLe
  have windowSum : ∑ k ∈ (recentRefKeys u.state), StakeFall.windowTerm preset =
      (recentRefKeys u.state).card * StakeFall.windowTerm preset := by
    rw [Finset.sum_const, smul_eq_mul]
  unfold balanceChargesCap
  rw [tailEv]
  unfold riseChargesCap at boundary ⊢
  simp only [partialsOf, headroomOf, deficitOf, Finset.sum_add_distrib] at fallEq riseSum ⊢
  omega

/-- **The headline, from PQ: a tail's balance charges by headroom, at its leak epochs.**

The tail runs from `x`, on a run from genesis, to `u` within the horizon `high + 1`.

It ends short of half a slashings vector after `x`, and the recovery rate is at least the bias.

At each state that splits it the base-reward total is at least `T`.

There a seat has at most `U` candidates.

The scores at `x` are at most `bound`.

Then twice the falls and three times the rises are at most:

- the penalties of `refKeys x` and of the recent keys at `u`, each at `Run.leakPenaltyPrice`;
- one slashing charge per newly slashed position, for each;
- the observed partials of those keys, their headroom (`headroomOf`) and their opening deficit;
- the window term of each recent key.

The recent keys at `u` count once for the boundary keys too, which are among them. -/
theorem Run.balanceChargesCap_le_priced {checks : SignatureChecks}
    {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    {bound : Nat} (scored : ScoresAtMost bound x) {T U : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size) :
    balanceChargesCap tail high ≤
      2 * (keysPenaltyPrice tail (refKeys x.state).card T U bound +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsOf x (refKeys x.state) events) +
        3 * (keysPenaltyPrice tail (recentRefKeys u.state).card T U bound +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsOf u (recentRefKeys u.state) events +
          (recentRefKeys u.state).card * StakeFall.windowTerm preset +
          headroomOf x u (recentRefKeys u.state) + deficitOf x u (recentRefKeys u.state)) := by
  refine Run.balanceChargesCap_le_priced_of_orbit genesis history tail pq caps raised lookahead
    delay
    recovers short replayed scored positive floor uplift
    (O := config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) ?_
  intro m pre rest split late set read P
  exact orbitWeight_le_orbitSize genesis (history.append pre) caps
    (fun _ => raised (Nat.le_trans (by decide) pq)) late read P

/-- **The headline under the orbit balance scenario, from PQ.**

The scenario prices the previous epoch's orbit at `ORBIT_SIZE * b`.

Every other term is as in `Run.balanceChargesCap_le_priced`. -/
theorem Run.balanceChargesCap_le_priced_scenario {checks : SignatureChecks}
    {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    {bound : Nat} (scored : ScoresAtMost bound x) {T U b : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (scenario : OrbitBalanceScenario (config := config) tail b) :
    balanceChargesCap tail high ≤
      2 * (keysPenaltyPriceOrbit tail (refKeys x.state).card T U bound
            (config.ORBIT_SIZE.toNat * b) +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsOf x (refKeys x.state) events) +
        3 * (keysPenaltyPriceOrbit tail (recentRefKeys u.state).card T U bound
            (config.ORBIT_SIZE.toNat * b) +
          (newlySlashed x u).card * (preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) +
          partialsOf u (recentRefKeys u.state) events +
          (recentRefKeys u.state).card * StakeFall.windowTerm preset +
          headroomOf x u (recentRefKeys u.state) + deficitOf x u (recentRefKeys u.state)) := by
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  refine Run.balanceChargesCap_le_priced_of_orbit genesis history tail pq caps raised lookahead
    delay
    recovers short replayed scored positive floor uplift
    (O := config.ORBIT_SIZE.toNat * b) ?_
  intro m pre rest split late set read P
  have reach := history.append pre
  have wellFormed : AttestingSetsWellFormed m.state :=
    reach.attestingSetsWellFormed lookahead (.of_lt early _)
  have sized : AttestingSetsSized config m.state :=
    reach.attestingSetsSized_of_lt (by rw [genesis.phase0]; decide)
  exact orbitWeight_le_orbitSize_of_scenario scenario split wellFormed sized read P

/-- **The observed charges by headroom are at most any bound on every in-horizon prefix.**

So the headline at each prefix bounds `derivedBalanceChargesCap`. -/
theorem derivedBalanceChargesCap_le_of_prefixes {checks : SignatureChecks}
    {x : ForkedBeaconState preset} (high B : Nat) :
    ∀ {y : ForkedBeaconState preset} (tail : Run config checks x y),
      (getCurrentEpoch x.state).toNat ≤ high + 1 →
      (∀ {u : ForkedBeaconState preset} (pre : Run config checks x u)
        (rest : Run config checks u y), tail = pre.append rest →
          (getCurrentEpoch u.state).toNat ≤ high + 1 → balanceChargesCap pre high ≤ B) →
      derivedBalanceChargesCap high tail ≤ B
  | _, .nil, start, each => each .nil .nil rfl start
  | _, .snoc pre step, start, each => by
    have prior := derivedBalanceChargesCap_le_of_prefixes high B pre start
      fun p r same within => each p (r.snoc step) (by rw [same]; rfl) within
    simp only [derivedBalanceChargesCap]
    split
    · exact max_le prior (each (pre.snoc step) .nil rfl ‹_›)
    · exact prior

end Headline

/-! ## The mainnet rows

The rows price a capped ring at a floor of 34,000,000 ETH and 10 candidates a seat.

`refKeys x` holds at most `CORE_SIZE` keys and the recent keys at the end at most twice that.

The scores at `x`, the slashed count, the partials, the headroom and the deficit are 0 there.

That is a capped reference state at an epoch's start: each key at its cap, none slashed.

Every row takes `floor` (T = 34,000,000 ETH) and `uplift` (U) at each state that splits the tail.

Those values come from the reference registry, which does not bound later candidates.

So every row is conditional on them.

The no-leak row fits for U up to 191; its 62-epoch tolerance is at U = 10.

Every member of that ring holds 8,192 ETH, and no such ring is expected on mainnet. -/

section Rows

/-- `leakPenaltySum` by recursion on the epochs, which the kernel evaluates. -/
def leakPenaltyRec (preset : Preset) (config : Config) (F E bound L : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => leakPenaltyRec preset config F E bound L n +
      (F + E * (bound + config.INACTIVITY_SCORE_BIAS.toNat * min (n + 1) L) /
        inactivityQuotient preset config)

theorem leakPenaltySum_eq_rec (preset : Preset) (config : Config) (F E bound n L : Nat) :
    leakPenaltySum preset config F E bound n L = leakPenaltyRec preset config F E bound L n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [leakPenaltySum, Finset.sum_range_succ, ← leakPenaltySum, ih]; rfl

/-- The flag price of `K` capped keys and a capped orbit at `U` candidates a seat, on mainnet. -/
def flagRowMainnet (U K : Nat) : Nat :=
  flagPenaltyPrice Preset.mainnet (K * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
      (34000000 * 10 ^ 9) +
    (U - 1) * flagPenaltyPrice Preset.mainnet
      (Config.mainnet.ORBIT_SIZE.toNat * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
      (34000000 * 10 ^ 9)

/-- **The headline's price on mainnet over `n` epochs with at most `L` leak epochs.**

Twice the falls of 7,168 keys and three times the rises of 14,336 keys, with their window term.

The orbit is priced at the cap with `U` candidates a seat. -/
def tailChargesRowMainnet (U n L : Nat) : Nat :=
  2 * leakPenaltySum Preset.mainnet Config.mainnet (flagRowMainnet U 7168)
      (7168 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L +
    3 * (leakPenaltySum Preset.mainnet Config.mainnet (flagRowMainnet U 14336)
      (14336 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L +
      14336 * StakeFall.windowTerm Preset.mainnet)

open DirectSafety in
-- Keep the pricing inputs symbolic while composing the bounds.
--
-- Specialize afterward to keep closed mainnet arithmetic out of the composition's conversion.
private theorem balanceChargesCap_le_row {checks : SignatureChecks}
    {g x u : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x u) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    -- The Izar balance cap covers every balance allowed at Electra.
    (raised : .pq ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (recovers : config.INACTIVITY_SCORE_BIAS.toNat ≤ config.INACTIVITY_SCORE_RECOVERY_RATE.toNat)
    (short : (getCurrentEpoch u.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    (scored : ScoresAtMost 0 x) {T U R S : Nat} (positive : 0 < T)
    (floor : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal config m.state = .ok total → T ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ U * set.orbit.data.size)
    (referenceKeys : (refKeys x.state).card ≤ R)
    (recentKeys : (recentRefKeys u.state).card ≤ S)
    (noSlashing : (newlySlashed x u).card = 0)
    (noReferencePartials : partialsOf x (refKeys x.state) events = 0)
    (noRecentPartials : partialsOf u (recentRefKeys u.state) events = 0)
    (noHeadroom : headroomOf x u (recentRefKeys u.state) = 0)
    (noDeficit : deficitOf x u (recentRefKeys u.state) = 0)
    {n L : Nat} (epochs : epochAt u - epochAt x ≤ n) (leaks : tail.leakEpochs ≤ L)
    (F : Nat → Nat)
    (flagValue : ∀ K, F K =
      flagPenaltyPrice preset (K * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T +
        (U - 1) * flagPenaltyPrice preset
          (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T) :
    balanceChargesCap tail high ≤
      2 * leakPenaltySum preset config (F R)
        (R * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L +
      3 * (leakPenaltySum preset config (F S)
        (S * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L +
        S * StakeFall.windowTerm preset) := by
  have main := Run.balanceChargesCap_le_priced genesis history tail pq caps raised lookahead delay
    recovers short replayed scored positive floor uplift
  have priced : ∀ K M : Nat, K ≤ M →
      keysPenaltyPrice tail K T U 0 ≤
        leakPenaltySum preset config (F M)
          (M * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L := by
    intro K M few
    have weight := Nat.mul_le_mul_right preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat few
    have mono := tail.leakPenaltyPrice_mono 0
      (Nat.add_le_add_right (flagPenaltyPrice_mono (preset := preset) T weight)
        ((U - 1) * flagPenaltyPrice preset
          (config.ORBIT_SIZE.toNat * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) T)) weight
    have bounded := tail.leakPenaltyPrice_le (F M)
      (M * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 leaks
    have longer : leakPenaltySum preset config (F M)
        (M * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 (epochAt u - epochAt x) L ≤
      leakPenaltySum preset config (F M)
        (M * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L :=
      Finset.sum_le_sum_of_subset (Finset.range_mono epochs)
    rw [flagValue M] at bounded longer ⊢
    exact mono.trans (bounded.trans longer)
  have falls := priced _ _ referenceKeys
  have rises := priced _ _ recentKeys
  have windows := Nat.mul_le_mul_right (StakeFall.windowTerm preset) recentKeys
  simp only [noSlashing, noReferencePartials, noRecentPartials, noHeadroom, noDeficit,
    Nat.zero_mul, Nat.add_zero] at main
  exact main.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 falls)
    (Nat.mul_le_mul_left 3 (Nat.add_le_add rises windows)))

open DirectSafety in
/-- The tail's mainnet row at T = 34,000,000 ETH, U = 10 and at most 7,168 / 14,336 keys.

Scores, newly slashed count, partials, headroom and deficit are 0 by hypothesis.

From Izar the deficit includes the sweep excess at `x` (`deficitOf`).

So no recent key has a balance above its cap at `x` while its effective balance is above it too.

The tail crosses at most `n` epochs, at most `L` of them in a leak. -/
theorem Run.balanceChargesCap_le_mainnet {checks : SignatureChecks}
    {g x u : ForkedBeaconState Preset.mainnet}
    (genesis : Genesis Config.mainnet checks g) (history : Run Config.mainnet checks g x)
    (tail : Run Config.mainnet checks x u) (pq : .pq ≤ x.fork)
    (short : (getCurrentEpoch u.state).toNat +
        (Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + Preset.mainnet.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent Preset.mainnet)}
    (replayed : tail.balanceEvents high = .ok events)
    (scored : ScoresAtMost 0 x)
    (floor : ∀ {m : ForkedBeaconState Preset.mainnet} (pre : Run Config.mainnet checks x m)
      (rest : Run Config.mainnet checks m u), tail = pre.append rest →
      ∀ total, getBaseRewardTotal Config.mainnet m.state = .ok total →
        34000000 * 10 ^ 9 ≤ total.toNat)
    (uplift : ∀ {m : ForkedBeaconState Preset.mainnet} (pre : Run Config.mainnet checks x m)
      (rest : Run Config.mainnet checks m u), tail = pre.append rest → ∀ (late : .pq ≤ m.fork) set,
      getAttestingSet m.state late (getPreviousEpoch m.state) = .ok set →
        set.orbitCandidateCount.toNat ≤ 10 * set.orbit.data.size)
    (referenceKeys : (refKeys x.state).card ≤ 7168)
    (recentKeys : (recentRefKeys u.state).card ≤ 14336)
    (noSlashing : (newlySlashed x u).card = 0)
    (noReferencePartials : partialsOf x (refKeys x.state) events = 0)
    (noRecentPartials : partialsOf u (recentRefKeys u.state) events = 0)
    (noHeadroom : headroomOf x u (recentRefKeys u.state) = 0)
    (noDeficit : deficitOf x u (recentRefKeys u.state) = 0)
    {n L : Nat} (epochs : epochAt u - epochAt x ≤ n) (leaks : tail.leakEpochs ≤ L) :
    balanceChargesCap tail high ≤ tailChargesRowMainnet 10 n L := by
  exact balanceChargesCap_le_row genesis history tail pq CapOrder.mainnet (fun _ => by decide)
    (by decide) (by decide) (by decide) short replayed scored (by decide) floor uplift
    referenceKeys recentKeys noSlashing noReferencePartials noRecentPartials noHeadroom noDeficit
    epochs leaks (flagRowMainnet 10) (fun _ => rfl)

/-- The flag price of `K` capped keys and an orbit at `orbitBalance`, on mainnet. -/
def flagRowMainnetAt (U K orbitBalance : Nat) : Nat :=
  flagPenaltyPrice Preset.mainnet (K * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat)
      (34000000 * 10 ^ 9) +
    (U - 1) * flagPenaltyPrice Preset.mainnet
      (Config.mainnet.ORBIT_SIZE.toNat * orbitBalance) (34000000 * 10 ^ 9)

/-- **The headline's price on mainnet with the orbit at `orbitBalance`.**

Twice the falls of 7,168 keys and three times the rises of 14,336 keys, with their window term. -/
def tailChargesRowMainnetAt (U n L orbitBalance : Nat) : Nat :=
  2 * leakPenaltySum Preset.mainnet Config.mainnet (flagRowMainnetAt U 7168 orbitBalance)
      (7168 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L +
    3 * (leakPenaltySum Preset.mainnet Config.mainnet (flagRowMainnetAt U 14336 orbitBalance)
      (14336 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat) 0 n L +
      14336 * StakeFall.windowTerm Preset.mainnet)

/-- The landed rows are the cap case of the orbit-balance rows. -/
theorem flagRowMainnet_eq_at (U K : Nat) :
    flagRowMainnet U K =
      flagRowMainnetAt U K Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat := rfl

theorem tailChargesRowMainnet_eq_at (U n L : Nat) :
    tailChargesRowMainnet U n L =
      tailChargesRowMainnetAt U n L Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat := rfl

theorem flagRowMainnetAt_values :
    flagRowMainnetAt 1036 7168 (32 * 10 ^ 9) = 20597766338 ∧
      flagRowMainnetAt 1036 14336 (32 * 10 ^ 9) = 33654433666 ∧
      flagRowMainnetAt 1036 7168 563454255362 = 145839938888 ∧
      flagRowMainnetAt 1036 14336 563454255362 = 158896606216 ∧
      flagRowMainnetAt 1036 7168 563454255363 = 145839939923 ∧
      flagRowMainnetAt 1036 14336 563454255363 = 158896607251 := by
  have root : Nat.sqrt (34000000 * 10 ^ 9) = 184390889 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [flagRowMainnetAt, flagPenaltyPrice, root]
  decide

theorem flagRowMainnet_values :
    flagRowMainnet 10 7168 = 29843811029 ∧ flagRowMainnet 10 14336 = 42900478357 ∧
      flagRowMainnet 1036 7168 = 1943578192943 ∧ flagRowMainnet 1036 14336 = 1956634860271 := by
  have root : Nat.sqrt (34000000 * 10 ^ 9) = 184390889 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  simp only [flagRowMainnet, flagPenaltyPrice, root]
  decide

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The rows with no leak and at the worst leak.**

The ring has 10 candidates a seat.

Its rooms are those of `fullPeriodRoom_mainnet`, at W = 860 and W = 967.

With no leak epoch on the tail (`n_leak = 0`), twice the price is 453,053 ETH against 3,368,139 ETH.

When every epoch of the window is a leak epoch it is about 21,185,933 ETH, which does not fit.

That is a gap in what is proved during a window-long leak. -/
theorem tailChargesRow_mainnet :
    2 * tailChargesRowMainnet 10 860 0 ≤ 3368139 * 10 ^ 9 ∧
      2 * tailChargesRowMainnet 10 860 0 = 453053178261880 ∧
      2 * tailChargesRowMainnet 10 967 0 ≤ 1615051 * 10 ^ 9 ∧
      2 * tailChargesRowMainnet 10 967 0 = 493368436487486 ∧
      3368139 * 10 ^ 9 < 2 * tailChargesRowMainnet 10 860 860 ∧
      1615051 * 10 ^ 9 < 2 * tailChargesRowMainnet 10 967 967 := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  simp only [tailChargesRowMainnet, one, two, leakPenaltySum_eq_rec]
  decide +kernel

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**At 1,036 candidates a seat the price does not fit its room, with no leak.**

Twice the price at W = 967 is about 18,999,180 ETH against 1,615,051 ETH.

That is a gap in what is proved, from pricing the orbit at the cap with `U` = 1,036. -/
theorem tailChargesRowOrbit_mainnet :
    2 * tailChargesRowMainnet 1036 967 0 = 18999179909595866 ∧
      1615051 * 10 ^ 9 < 2 * tailChargesRowMainnet 1036 967 0 := by
  obtain ⟨-, -, one, two⟩ := flagRowMainnet_values
  simp only [tailChargesRowMainnet, one, two, leakPenaltySum_eq_rec]
  decide +kernel

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The same row with the orbit at 32 ETH, under the orbit balance scenario.**

At 1,036 candidates a seat and an orbit balance of 32 ETH, twice the price is about 403,959 ETH.

That fits the room of 1,615,051 ETH.

The room reads the churn of a full ring, which is more than the churn with a 32 ETH orbit.

The row takes `floor` (T = 34,000,000 ETH) and `uplift` (U = 1,036) at each split state.

The observed terms are 0.

The scenario prices the orbit at 32 ETH; the cap-priced row stays a gap. -/
theorem tailChargesRowOrbitBalance_mainnet :
    2 * tailChargesRowMainnetAt 1036 967 0 (32 * 10 ^ 9) = 403959184325516 ∧
      2 * tailChargesRowMainnetAt 1036 967 0 (32 * 10 ^ 9) ≤ 1615051 * 10 ^ 9 := by
  obtain ⟨one, two, -⟩ := flagRowMainnetAt_values
  simp only [tailChargesRowMainnetAt, one, two, leakPenaltySum_eq_rec]
  decide +kernel

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The largest orbit balance the W = 967 room holds, at `U = 1,036` and no leak.**

At 563,454,255,362 Gwei twice the price is 1,615,050.99 ETH, inside the 1,615,051 ETH room.

One Gwei more is outside it. -/
theorem tailChargesRowOrbitBalance_bounds_mainnet :
    2 * tailChargesRowMainnetAt 1036 967 0 563454255362 ≤ 1615051 * 10 ^ 9 ∧
      1615051 * 10 ^ 9 < 2 * tailChargesRowMainnetAt 1036 967 0 563454255363 := by
  obtain ⟨-, -, one, two, three, four⟩ := flagRowMainnetAt_values
  simp only [tailChargesRowMainnetAt, one, two, three, four, leakPenaltySum_eq_rec]
  decide +kernel

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The leak the row with a 32 ETH orbit tolerates under the scalar score bound.**

At `U = 1,036` and an orbit balance of 32 ETH, the row fits the room up to 22 leak epochs.

23 exceed it.

As in the tail pricing, this bounds the budget, not necessarily a run's own price. -/
theorem leakToleranceOrbitBalance_mainnet :
    2 * tailChargesRowMainnetAt 1036 967 22 (32 * 10 ^ 9) ≤ 1615051 * 10 ^ 9 ∧
      1615051 * 10 ^ 9 < 2 * tailChargesRowMainnetAt 1036 967 23 (32 * 10 ^ 9) := by
  obtain ⟨one, two, -⟩ := flagRowMainnetAt_values
  simp only [tailChargesRowMainnetAt, one, two, leakPenaltySum_eq_rec]
  decide +kernel

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The leak each row tolerates, under the scalar score bound with no recovery.**

Twice the worst-placement price fits the room up to 62 leak epochs at W = 860, and 20 at W = 967.

One more leak epoch exceeds it, which bounds the budget, not necessarily a run's own price. -/
theorem leakTolerance_mainnet :
    2 * tailChargesRowMainnet 10 860 62 ≤ 3368139 * 10 ^ 9 ∧
      3368139 * 10 ^ 9 < 2 * tailChargesRowMainnet 10 860 63 ∧
      2 * tailChargesRowMainnet 10 967 20 ≤ 1615051 * 10 ^ 9 ∧
      1615051 * 10 ^ 9 < 2 * tailChargesRowMainnet 10 967 21 := by
  obtain ⟨one, two, -, -⟩ := flagRowMainnet_values
  simp only [tailChargesRowMainnet, one, two, leakPenaltySum_eq_rec]
  decide +kernel

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**How far the row reaches in candidates a seat.**

The rows read `uplift` at each state that splits the tail, so they are conditional on `U`.

With no leak epoch the W = 860 row fits up to `U` = 191, and not at 192.

At `U` = 16 it tolerates 60 leak epochs, and not 61. -/
theorem tailChargesRowSeats_mainnet :
    2 * tailChargesRowMainnet 191 860 0 ≤ 3368139 * 10 ^ 9 ∧
      3368139 * 10 ^ 9 < 2 * tailChargesRowMainnet 192 860 0 ∧
      2 * tailChargesRowMainnet 16 860 60 ≤ 3368139 * 10 ^ 9 ∧
      3368139 * 10 ^ 9 < 2 * tailChargesRowMainnet 16 860 61 := by
  have root : Nat.sqrt (34000000 * 10 ^ 9) = 184390889 :=
    (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  have values : flagRowMainnet 191 7168 = 367451923238 ∧
      flagRowMainnet 191 14336 = 380508590566 ∧
      flagRowMainnet 192 7168 = 369317161427 ∧ flagRowMainnet 192 14336 = 382373828755 ∧
      flagRowMainnet 16 7168 = 41035240163 ∧ flagRowMainnet 16 14336 = 54091907491 := by
    simp only [flagRowMainnet, flagPenaltyPrice, root]
    decide
  obtain ⟨a, b, c, d, e, f⟩ := values
  simp only [tailChargesRowMainnet, a, b, c, d, e, f, leakPenaltySum_eq_rec]
  decide +kernel

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**Per key, the inactivity of a window-long leak, summed over its epochs.**

A capped key charged each epoch at the bound through that epoch pays 180.78 ETH at W = 860.

The penalty bound's price, every epoch at the final score, is 361.13 ETH. -/
theorem leakPerKey_mainnet :
    leakPenaltySum Preset.mainnet Config.mainnet 0
        Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat 0 860 860 = 180776366865 ∧
      860 * (Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat *
          (Config.mainnet.INACTIVITY_SCORE_BIAS.toNat * 860) /
        inactivityQuotient Preset.mainnet Config.mainnet) = 361132812500 := by
  simp only [leakPenaltySum_eq_rec]
  decide +kernel

end Rows

end EthLib.Consensus
