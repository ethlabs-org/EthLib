module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalancePricing
public import EthLib.Consensus.Proofs.Transition.SlashedExit

/-!
# Proofs: the remaining tail balance charges from PQ, priced a priori

pq-orbit-swarm task 494 prices the parts of the tail balance charges that task 459 left open.

A reference key slashed in the tail pays its flag and inactivity debits and its slashing falls.

Task 459 prices the debits.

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
  rcases epochIfLast_cases run.epochedOk with ⟨last, epochOk⟩ | ⟨inside, _⟩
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
  have span := ((CapStep.run pre caps).1.trans cacheStep).trans (CapStep.epochTrace fixed)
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

The charge is `MAX_EFFECTIVE_BALANCE_ELECTRA / MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA`.

The count is that of `j`'s new slashings over the replay. -/
theorem Run.slashingFalls_le_countP {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (short : (getCurrentEpoch y.state).toNat + (preset.EPOCHS_PER_SLASHINGS_VECTOR / 2).toNat <
      (getCurrentEpoch x.state).toNat + preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat)
    {high : Nat} {events : List (BalanceEvent preset)}
    (replayed : tail.balanceEvents high = .ok events)
    {j : Nat} {v : Validator} (atX : x.state.validators.data[j]? = some v)
    (unslashed : v.slashed = false) (fits : j < 2 ^ 64) :
    slashingFalls j events ≤ events.countP (newlySlashedBy j) *
      (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat /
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
          have le := reach.effectiveBalance_capped genesis caps w (Array.mem_of_getElem? found)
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

The tail ends short of half a slashings vector after `x`.

The penalties are task 459's `n` epoch prices plus one slashing charge per position newly slashed.

The charge is `MAX_EFFECTIVE_BALANCE_ELECTRA / MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA`. -/
theorem Run.penalties_sum_le_slashed {checks : SignatureChecks} {g x y : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g x)
    (tail : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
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
    (indexable : ∀ {m : ForkedBeaconState preset} (pre : Run config checks x m)
      (rest : Run config checks m y), tail = pre.append rest → m.state.RegistryIndexable)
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
          (preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat /
            preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat) := by
  set c := preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat /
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
    obtain ⟨-, once⟩ := history.whistleblower_sites genesis tail pq caps replayed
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
      have falls := Run.slashingFalls_le_countP genesis history tail pq caps delay short replayed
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

end EthLib.Consensus
