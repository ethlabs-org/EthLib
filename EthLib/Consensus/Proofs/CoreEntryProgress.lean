module

public import EthLib.Consensus.Proofs.CoreRankedUpdate
public import EthLib.Consensus.Proofs.CoreDisplacementOrder
public import EthLib.Consensus.Proofs.Transition.CoreEntryBound
public import EthLib.Consensus.Proofs.Churn
public import EthLib.Consensus.Proofs.ForkSchedule
public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.Transition.ActiveKept
import Batteries.Data.UInt

/-!
# Proofs: core entry makes progress while an entrant waits

pq-orbit-swarm task 411, for `compute_core_indices_and_update_churn` at pq-orbit 5f07d0fe8.

A *stall* is a ranked core update whose entrant list is non-empty and that admits nobody.

The walk then stops at its first entrant, so the carry it writes is its whole budget.

That budget is the carry it read plus the churn it read, and it is below the first entrant's cost.

That cost is at most three effective balances, or one when no member is retained.

So over consecutive stalls the carry grows by each churn read and stays below that cost.

Once the churns read reach it, the next ranked update with an entrant admits someone.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Fork} {config : Config}

/-! ## One stalled walk -/

/-- **A walk that admits nobody keeps its whole budget, which is below the first entrant's cost.**

The cost is at most `3 * B` when every effective balance read is at most `B`.

With no staying member a successful walk does not displace: displacing then errors.

So the first entrant takes a free seat.

Then its cost is its effective balance, at most `B`. -/
theorem walkCoreEntrants_stall {state : BeaconState preset fork}
    {staying entrants staying' : List ValidatorIndex} {budget left : Gwei}
    (walked : walkCoreEntrants config state staying [] entrants budget = .ok (staying', [], left))
    (waiting : entrants ≠ []) :
    left = budget ∧ staying' = staying ∧
      (∀ B, (∀ index balance, effectiveBalanceAt state index = .ok balance →
          balance.toNat ≤ B) →
        budget.toNat < 3 * B ∧
          (staying = [] → budget.toNat < B)) := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil waiting
  unfold walkCoreEntrants at walked
  obtain ⟨balance, balanceOk, walked⟩ := bind_ok_iff.mp walked
  obtain ⟨cost, costOk, walked⟩ := bind_ok_iff.mp walked
  obtain ⟨free, displacing⟩ := coreEntrantCost_ok costOk
  split at walked
  · -- The first entrant waits: the walk returns its inputs.
    rename_i waits
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at walked
    obtain ⟨rfl, -, rfl⟩ := walked
    refine ⟨rfl, rfl, fun B bounded => ⟨?_, fun empty => ?_⟩⟩
    · have below := UInt64.lt_iff_toNat_lt.mp waits
      have own := bounded first balance balanceOk
      cases displaces :
          decide (config.CORE_SIZE.toNat ≤ staying.length + ([] : List ValidatorIndex).length)
      · rw [free displaces] at below
        omega
      · obtain ⟨-, lowest, -, displaced, displacedOk, costNat⟩ := displacing displaces
        have other := bounded lowest displaced displacedOk
        omega
    · subst empty
      have below := UInt64.lt_iff_toNat_lt.mp waits
      have own := bounded first balance balanceOk
      -- With nobody staying the first entrant cannot displace, so it takes a free seat.
      cases displaces :
          decide (config.CORE_SIZE.toNat ≤
            ([] : List ValidatorIndex).length + ([] : List ValidatorIndex).length)
      · rw [free displaces] at below
        omega
      · obtain ⟨front, lowest, split, -⟩ := displacing displaces
        exact absurd split.symm (by simp)
  · -- The first entrant enters, so the walk admits someone.
    have spec := walkCoreEntrants_spec walked
    obtain ⟨entered, -, -, admittedEq, -⟩ := spec
    simp at admittedEq

/-! ## One ranked update with a waiting entrant -/

/-- The entrants of a ranked core update: the first `CORE_SIZE` ranked outside the retained core. -/
abbrev rankedEntrants (config : Config) (sorted retained : List ValidatorIndex) :
    List ValidatorIndex :=
  (sorted.take config.CORE_SIZE.toNat).filter (!retained.contains ·)

/-- A ranked core update whose entrant list is non-empty: an entrant waits to be ranked in.

`retained` is the retained core, the previous core's members active at the epoch, without repeats.

The update is ranked, as pq-orbit-swarm task 410 defines it.

That is, it is not in an inactivity leak, or `retained` is empty.

It reads the churn `churn`, and its budget is the carry it reads plus `churn`.

Its entrants are the first `CORE_SIZE` of the ranked eligible validators outside `retained`.

`computeCoreIndicesFrom_ranked` gives these facts for every successful ranked update. -/
def RankedWithEntrant (config : Config) (state after : BeaconState preset fork) (pq : .pq ≤ fork)
    (epoch : Epoch) (core : List ValidatorIndex) (churn : Gwei)
    (retained : List ValidatorIndex) : Prop :=
  ∃ (budget : Gwei) (nonExiting sorted staying staying' admitted : List ValidatorIndex)
    (left : Gwei),
    (inInactivityLeak state = .ok false ∨ retained = []) ∧
    getCoreEntryChurnLimit config state = .ok churn ∧
    budget.toNat = (state.coreEntryBalance pq).toNat + churn.toNat ∧
    sortByCoreRank state epoch (retained ++ nonExiting.filter (!retained.contains ·)) =
      .ok sorted ∧
    sortByCoreRank state epoch retained = .ok staying ∧
    rankedEntrants config sorted retained ≠ [] ∧
    walkCoreEntrants config state staying [] (rankedEntrants config sorted retained) budget =
      .ok (staying', admitted, left) ∧
    after = { state with coreEntryBalance := fun _ =>
      if admitted.length < (rankedEntrants config sorted retained).length then left else 0 } ∧
    sortByCoreRank state epoch (staying' ++ admitted) = .ok core

/-- A successful core update returns early in a leak, is `RankedWithEntrant`, or has no entrant.

Its retained core is `active.eraseDups`, from `computeCoreIndicesFrom_ranked`.

With no entrant, the actual ranked list has an empty entrant list, and the carry resets. -/
theorem RankedWithEntrant.of_computed {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core)) :
    ∃ (previousEpoch : Epoch) (previousSet : AttestingSet preset) (active : List ValidatorIndex),
      liftArith (subChecked epoch 1) = .ok previousEpoch ∧
      getAttestingSet state pq previousEpoch = .ok previousSet ∧
      (∀ index, index ∈ active ↔ index ∈ previousSet.core.data.toList ∧
        ∃ validator, state.validators.data[index.toNat]? = some validator ∧
          isActiveValidator validator epoch = true) ∧
      ((inInactivityLeak state = .ok true ∧ active.eraseDups ≠ [] ∧ after = state) ∨
        (∃ churn, RankedWithEntrant config state after pq epoch core churn active.eraseDups) ∨
        ((inInactivityLeak state = .ok false ∨ active.eraseDups = []) ∧
          ∃ (nonExiting sorted : List ValidatorIndex),
            (∀ index ∈ candidates, (∃ validator,
              state.validators.data[index.toNat]? = some validator ∧
                validator.exitEpoch = FAR_FUTURE_EPOCH) → index ∈ nonExiting) ∧
            sortByCoreRank state epoch
              (active.eraseDups ++ nonExiting.filter (!active.eraseDups.contains ·)) = .ok sorted ∧
            rankedEntrants config sorted active.eraseDups = [] ∧
            (after.coreEntryBalance pq).toNat = 0)) := by
  obtain ⟨previousEpoch, previousSet, active, epochOk, setOk, -, activeMem, cases⟩ :=
    computeCoreIndicesFrom_ranked computed
  refine ⟨previousEpoch, previousSet, active, epochOk, setOk, activeMem, ?_⟩
  rcases cases with ⟨leak, nonEmpty, same, -⟩ |
    ⟨ranked, churn, budget, nonExiting, sorted, staying, staying', admitted, left, churnOk,
      budgetNat, -, -, candidatesIn, sortedOk, stayingOk, walkOk, afterEq, coreOk⟩
  · exact .inl ⟨leak, nonEmpty, same⟩
  by_cases waiting : rankedEntrants config sorted active.eraseDups = []
  · -- With no entrant the carry resets.
    refine .inr (.inr ⟨ranked, nonExiting, sorted, candidatesIn, sortedOk, waiting, ?_⟩)
    subst afterEq
    show (if admitted.length < (rankedEntrants config sorted active.eraseDups).length then left
      else 0 : Gwei).toNat = 0
    rw [waiting]
    simp
  · exact .inr (.inl ⟨churn, budget, nonExiting, sorted, staying, staying', admitted, left, ranked,
      churnOk, budgetNat, sortedOk, stayingOk, waiting, walkOk, afterEq, coreOk⟩)

/-! ## A stall -/

/-- **A ranked update with a waiting entrant that admits nobody keeps its whole budget.**

The carry it writes is the carry it read plus the churn it read.

That carry is below `3 * B` when every effective balance it reads is at most `B`.

With an empty retained core it is below `B`. -/
theorem RankedWithEntrant.stall {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {core : List ValidatorIndex} {churn : Gwei} {retained : List ValidatorIndex}
    (ranked : RankedWithEntrant config state after pq epoch core churn retained)
    (nobody : ∀ index ∈ core, index ∈ retained) :
    (after.coreEntryBalance pq).toNat = (state.coreEntryBalance pq).toNat + churn.toNat ∧
      ∀ B, (∀ index balance, effectiveBalanceAt state index = .ok balance →
          balance.toNat ≤ B) →
        (after.coreEntryBalance pq).toNat < 3 * B ∧
          (retained = [] → (after.coreEntryBalance pq).toNat < B) := by
  obtain ⟨budget, nonExiting, sorted, staying, staying', admitted, left, -, -, budgetNat, -,
    stayingOk, waiting, walkOk, rfl, coreOk⟩ := ranked
  -- An admitted entrant is in the core and outside the retained core, so there is none.
  obtain ⟨entered, -, prefixOk, admittedEq, -⟩ := walkCoreEntrants_spec walkOk
  simp only [List.nil_append] at admittedEq
  subst admittedEq
  have none : admitted = [] := by
    cases admitted with
    | nil => rfl
    | cons first rest =>
      exfalso
      have inCore : first ∈ core :=
        (sortByCoreRank_perm coreOk).mem_iff.mpr (List.mem_append_right _ List.mem_cons_self)
      have inEntrants := prefixOk.subset List.mem_cons_self
      have outside : (!retained.contains first) = true := (List.mem_filter.mp inEntrants).2
      have inRetained : retained.contains first = true :=
        List.contains_iff_mem.mpr (nobody first inCore)
      rw [inRetained] at outside
      exact Bool.false_ne_true outside
  subst none
  obtain ⟨rfl, -, bounds⟩ := walkCoreEntrants_stall walkOk waiting
  have longer :
      ([] : List ValidatorIndex).length < (rankedEntrants config sorted retained).length := by
    cases h : rankedEntrants config sorted retained with
    | nil => exact absurd h waiting
    | cons _ _ => simp
  simp only [longer, ↓reduceIte]
  refine ⟨budgetNat, fun B bounded => ⟨(bounds B bounded).1, fun empty => ?_⟩⟩
  have stayingNil : staying = [] := by
    subst empty
    exact List.Perm.nil_eq ((sortByCoreRank_perm stayingOk).symm) |>.symm
  exact (bounds B bounded).2 stayingNil

/-- **Progress in one update.** A ranked update with a waiting entrant admits someone.

That holds when its budget, the carry it reads plus its churn, reaches `3 * B`.

With an empty retained core it holds once the budget reaches `B`. -/
theorem RankedWithEntrant.admits {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {core : List ValidatorIndex} {churn : Gwei} {retained : List ValidatorIndex}
    (ranked : RankedWithEntrant config state after pq epoch core churn retained) (B : Nat)
    (bounded : ∀ index balance, effectiveBalanceAt state index = .ok balance → balance.toNat ≤ B)
    (reached : 3 * B ≤ (state.coreEntryBalance pq).toNat + churn.toNat ∨
      (retained = [] ∧ B ≤ (state.coreEntryBalance pq).toNat + churn.toNat)) :
    ∃ index ∈ core, index ∉ retained := by
  by_contra nobody
  simp only [not_exists, not_and, not_not] at nobody
  obtain ⟨grows, below⟩ := ranked.stall nobody
  obtain ⟨three, one⟩ := below B bounded
  rcases reached with high | ⟨empty, high⟩
  · omega
  · have := one empty
    omega

/-- **An entrant waits (task 411, item 5, the bridge).** The ranked entrant list is non-empty.

That holds when the retained core has fewer than `CORE_SIZE` members, without repeats.

Some non-exiting candidate must also lie outside it.

pq-orbit-swarm task 422 (`Run.coreEntrant_of_decay`) supplies such a candidate along a run.

Here that candidate is a premise. -/
theorem rankedEntrants_ne_nil {state : BeaconState preset fork} {epoch : Epoch}
    {retained nonExiting sorted : List ValidatorIndex} {candidate : ValidatorIndex}
    (computed : sortByCoreRank state epoch (retained ++ nonExiting.filter (!retained.contains ·)) =
      .ok sorted)
    (distinct : retained.Nodup) (short : retained.length < config.CORE_SIZE.toNat)
    (open_ : candidate ∈ nonExiting) (outside : candidate ∉ retained) :
    rankedEntrants config sorted retained ≠ [] := by
  have perm := sortByCoreRank_perm computed
  intro none
  -- Every ranked validator in the first `CORE_SIZE` is retained.
  have inside : ∀ index ∈ sorted.take config.CORE_SIZE.toNat, index ∈ retained := by
    intro index member
    by_contra out
    have : index ∈ rankedEntrants config sorted retained :=
      List.mem_filter.mpr ⟨member, by simpa using out⟩
    simp [none] at this
  by_cases fits : sorted.length ≤ config.CORE_SIZE.toNat
  · rw [List.take_of_length_le fits] at inside
    have : candidate ∈ sorted :=
      perm.mem_iff.mpr
        (List.mem_append_right _ (List.mem_filter.mpr ⟨open_, by simpa using outside⟩))
    exact outside (inside _ this)
  · -- The first `CORE_SIZE` are distinct: a retained index is read once.
    have once : (sorted.take config.CORE_SIZE.toNat).Nodup := by
      rw [List.nodup_iff_count_le_one]
      intro index
      by_cases member : index ∈ sorted.take config.CORE_SIZE.toNat
      · have kept := inside _ member
        have le := (List.take_sublist config.CORE_SIZE.toNat sorted).count_le index
        have fresh : (nonExiting.filter (!retained.contains ·)).count index = 0 :=
          List.count_eq_zero.mpr fun m => by
            have := (List.mem_filter.mp m).2
            simp [kept] at this
        rw [perm.count_eq, List.count_append, fresh] at le
        have := List.nodup_iff_count_le_one.mp distinct index
        omega
      · rw [List.count_eq_zero.mpr member]
        omega
    have := once.length_le_of_subset inside
    rw [List.length_take] at this
    omega

/-- A successful core update reads its retained core: `coreRetained` succeeds. -/
theorem coreRetained_of_computed {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core : List ValidatorIndex}
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core)) :
    ∃ retained, coreRetained state pq epoch = .ok retained := by
  unfold computeCoreIndicesFrom at computed
  obtain ⟨previousEpoch, previousEpochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨previousSet, previousOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨active, activeOk, -⟩ := bind_ok_iff.mp computed
  refine ⟨active.eraseDups, ?_⟩
  unfold coreRetained
  rw [previousEpochOk, ok_bind, previousOk, ok_bind]
  dsimp only
  rw [activeOk, ok_bind]
  rfl

/-- **A short retained core and an open candidate outside it give `RankedWithEntrant`.**

The update returns early in a leak with a non-empty retained core, or it is ranked with an entrant.

`retained` is the retained core (`coreRetained`); the witness holds it up to order.

The candidate must not be exiting: when every candidate exits, there is no entrant. -/
theorem RankedWithEntrant.of_candidate {state after : BeaconState preset fork} {pq : .pq ≤ fork}
    {epoch : Epoch} {candidates core retained : List ValidatorIndex} {candidate : ValidatorIndex}
    (computed : computeCoreIndicesFrom config state pq epoch candidates = .ok (after, core))
    (retainedOk : coreRetained state pq epoch = .ok retained)
    (short : retained.length < config.CORE_SIZE.toNat) (member : candidate ∈ candidates)
    (open_ : ∃ validator, state.validators.data[candidate.toNat]? = some validator ∧
      validator.exitEpoch = FAR_FUTURE_EPOCH)
    (outside : candidate ∉ retained) :
    (inInactivityLeak state = .ok true ∧ retained ≠ [] ∧ after = state) ∨
      ∃ (kept : List ValidatorIndex) (churn : Gwei),
        kept.Perm retained ∧ RankedWithEntrant config state after pq epoch core churn kept := by
  obtain ⟨previousEpoch, previousSet, active, epochOk, setOk, activeMem, cases⟩ :=
    RankedWithEntrant.of_computed computed
  -- `coreRetained` reads the same previous core and keeps the same members.
  unfold coreRetained at retainedOk
  obtain ⟨epoch', epochOk', retainedOk⟩ := bind_ok_iff.mp retainedOk
  rw [epochOk] at epochOk'
  cases Except.ok.inj epochOk'
  obtain ⟨set', setOk', retainedOk⟩ := bind_ok_iff.mp retainedOk
  rw [setOk] at setOk'
  cases Except.ok.inj setOk'
  obtain ⟨read, readOk, retainedOk⟩ := bind_ok_iff.mp retainedOk
  simp only [pure, Except.pure, Except.ok.injEq] at retainedOk
  subst retainedOk
  have readMem := (activeKept_spec readOk).2
  have same : ∀ index, index ∈ active.eraseDups ↔ index ∈ read.eraseDups := by
    intro index
    simp only [List.mem_eraseDups, activeMem, readMem]
  have perm : active.eraseDups.Perm read.eraseDups :=
    (List.perm_ext_iff_of_nodup (nodup_eraseDups _) (nodup_eraseDups _)).mpr same
  rcases cases with ⟨leak, nonEmpty, same'⟩ | ⟨churn, ranked⟩ |
    ⟨-, nonExiting, sorted, candidatesIn, sortedOk, none, -⟩
  · refine .inl ⟨leak, fun empty => nonEmpty ?_, same'⟩
    exact List.Perm.nil_eq (empty ▸ perm.symm) |>.symm
  · exact .inr ⟨active.eraseDups, churn, perm, ranked⟩
  · exact absurd none (rankedEntrants_ne_nil sortedOk (nodup_eraseDups _)
      (perm.length_eq ▸ short) (candidatesIn candidate member open_)
      (fun inside => outside ((same candidate).mp inside)))

/-! ## The carry inside one epoch -/

/-- From PQ the core entry carry of a state is `carry`. -/
def CarryIs (carry : Gwei) (forked : ForkedBeaconState preset) : Prop :=
  ∀ pq : .pq ≤ forked.fork, forked.state.coreEntryBalance pq = carry

/-- **A run inside one epoch keeps the core entry carry.**

Its blocks keep it (`processBlock_coreEntryBalance`).

Its slots cross no epoch boundary, so each only caches the slot and sets it.

Neither writes the carry.

This is the stretch of the run between two epoch boundaries. -/
theorem Run.carry_of_same_epoch {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    {carry : Gwei} (tail : Run config checks x y)
    (same : getCurrentEpoch y.state = getCurrentEpoch x.state) (carried : CarryIs carry x) :
    CarryIs carry y := by
  refine Run.induction_of_same_epoch (fun z _ => CarryIs carry z) carried ?_ ?_ tail same
  · intro _ _ _ _ _ _ ok _ prior pq
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    have kept := processBlock_coreEntryBalance run.processedOk
    simp only [ApplySignedBlockRun.result, kept]
    exact prior pq
  · intro middle _ cached _ _ _ lastEq cachedOk _ prior
    subst lastEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact prior

/-- `before` is the input of the core update in the epoch processing of a slot from `state`.

It is the state after caching the slot and the epoch stages before the update. -/
def UpdateInput (config : Config) (checks : SignatureChecks)
    (state before : BeaconState preset fork) : Prop :=
  ∃ cached, processSlot state = .ok cached ∧
    EpochTrace (EpochStage.action config checks) (EpochStage.stagesBefore .attestingSetUpdate)
      cached before

/-- The update input reads the carry of the state before the slot. -/
theorem UpdateInput.carry {checks : SignatureChecks} {state before : BeaconState preset fork}
    (input : UpdateInput config checks state before) :
    before.coreEntryBalance = state.coreEntryBalance := by
  obtain ⟨cached, cachedOk, head⟩ := input
  obtain ⟨_, cachedEq⟩ := processSlot_ok cachedOk
  rw [coreKept_epochTrace (by decide) head, cachedEq]

/-- **A slot that crosses an epoch runs the update.**

The update reads the carry before the slot and writes the carry after it.

The stages of the epoch before the update keep the carry (`coreKept_epochTrace`).

So do the two stages after it.

`before` is the update input of the slot (`UpdateInput`). -/
theorem advanceSlot_carry_crossing {checks : SignatureChecks}
    {state after : BeaconState preset fork} (pq : .pq ≤ fork)
    (computed : advanceSlot config checks state = .ok after)
    (crossing : getCurrentEpoch state < getCurrentEpoch after) :
    ∃ before next : BeaconState preset fork, UpdateInput config checks state before ∧
      EpochStage.action config checks .attestingSetUpdate before = .ok next ∧
      before.coreEntryBalance pq = state.coreEntryBalance pq ∧
      after.coreEntryBalance pq = next.coreEntryBalance pq := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have cached : run.cached.coreEntryBalance = state.coreEntryBalance := by
    rw [cachedEq]
  obtain ⟨_, epochedOk⟩ | ⟨inside, -⟩ := processEpochIfLastSlot_cases run.epochedOk
  · obtain ⟨before, next, head, updated, tail⟩ := processEpoch_cut .attestingSetUpdate epochedOk
    refine ⟨before, next, ⟨run.cached, run.cachedOk, head⟩, updated, ?_, ?_⟩
    · rw [coreKept_epochTrace (by decide) head, cached]
    · have kept : run.epoched.coreEntryBalance = next.coreEntryBalance :=
        tail.transport (fun a b => b.coreEntryBalance = a.coreEntryBalance) (fun _ => rfl)
          (fun {a b c : BeaconState preset fork} (one : b.coreEntryBalance = a.coreEntryBalance)
            (two : c.coreEntryBalance = b.coreEntryBalance) => two.trans one)
          (fun _ member _ _ ok => coreEntryBalance_of_tail member ok)
      exact congrFun kept pq
  · -- Inside an epoch the next slot keeps the epoch, against the crossing.
    exfalso
    have sum := run.next_toNat
    have rem : run.next.toNat % preset.SLOTS_PER_EPOCH.toNat ≠ 0 := fun zero =>
      inside (UInt64.toNat_inj.mp (by simpa only [UInt64.toNat_mod, UInt64.toNat_zero] using zero))
    have lt := UInt64.lt_iff_toNat_lt.mp crossing
    simp only [getCurrentEpoch_toNat] at lt
    rw [sum, Nat.succ_div] at lt
    rw [sum] at rem
    split at lt
    · rename_i divides
      exact rem (Nat.mod_eq_zero_of_dvd divides)
    · omega

/-- From PQ a slot step is its slot: no upgrade is due (`processUpgrades_eq_of_pq`). -/
theorem advanceSlotAcross_of_pq {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (pq : .pq ≤ x.fork) (computed : advanceSlotAcross config checks x = .ok y) :
    ∃ after, advanceSlot config checks x.state = .ok after ∧ y = ⟨x.fork, after⟩ := by
  obtain ⟨after, afterOk, upgraded⟩ := bind_ok_iff.mp computed
  exact ⟨after, afterOk, processUpgrades_eq_of_pq pq upgraded⟩

/-- The epoch whose core the update of `state` computes: current epoch, plus lookahead, plus 1. -/
def coreUpdateEpoch (state : BeaconState preset fork) : Except AccessorError Epoch :=
  liftArith do addChecked (← addChecked (getCurrentEpoch state) preset.MIN_SEED_LOOKAHEAD) 1

/-- From PQ the update stage is a core update.

It writes the carry that `computeCoreIndicesFrom` writes, from the carry it reads. -/
theorem attestingSetUpdate_core {checks : SignatureChecks} {before next : BeaconState preset fork}
    (pq : .pq ≤ fork)
    (updated : EpochStage.action config checks .attestingSetUpdate before = .ok next) :
    ∃ (epoch : Epoch) (candidates : List ValidatorIndex) (after : BeaconState preset fork)
      (core : List ValidatorIndex),
      coreUpdateEpoch before = .ok epoch ∧ getAttestingCandidates before epoch = .ok candidates ∧
      computeCoreIndicesFrom config before pq epoch candidates = .ok (after, core) ∧
      next.coreEntryBalance pq = after.coreEntryBalance pq := by
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  rw [processAttestingSetUpdate_eq] at edge
  obtain ⟨epoch, epochOk, edge⟩ := bind_ok_iff.mp edge
  obtain ⟨candidates, candidatesOk, edge⟩ := bind_ok_iff.mp edge
  obtain ⟨⟨after, core⟩, coreOk, edge⟩ := bind_ok_iff.mp edge
  obtain ⟨_, -, edge⟩ := bind_ok_iff.mp edge
  obtain ⟨_, -, edge⟩ := bind_ok_iff.mp edge
  simp only [pure, Except.pure, Except.ok.injEq] at edge
  subst edge
  exact ⟨epoch, candidates, after, core, epochOk, candidatesOk, coreOk, rfl⟩

/-! ## The churn floor and the figures -/

/-- The core entry churn is at least `MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA`.

That holds when that floor is a whole number of increments, as on mainnet and minimal. -/
theorem getCoreEntryChurnLimit_ge {state : BeaconState preset fork} {churn : Gwei}
    (computed : getCoreEntryChurnLimit config state = .ok churn)
    (aligned : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat %
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0) :
    config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ churn.toNat := by
  obtain ⟨total, -, -, rounded⟩ := getExitChurnLimit_ok_iff.mp computed
  rw [toNat_roundToIncrement rounded, UInt64.toNat_max]
  generalize config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat = least at aligned ⊢
  generalize preset.EFFECTIVE_BALANCE_INCREMENT.toNat = step at aligned ⊢
  generalize (total / config.CHURN_LIMIT_QUOTIENT_GLOAS).toNat = rest
  -- Rounding down to a multiple of `step` keeps a multiple of `step` below it.
  have floor : least ≤ max least rest - max least rest % step := by
    have high : least ≤ max least rest := Nat.le_max_left _ _
    rcases Nat.eq_zero_or_pos step with zero | positive
    · subst zero
      simp only [Nat.mod_zero] at aligned ⊢
      omega
    have whole : step ∣ least := Nat.dvd_of_mod_eq_zero aligned
    have := Nat.mod_add_div (max least rest) step
    have := Nat.mod_add_div least step
    have below : least / step ≤ max least rest / step := Nat.div_le_div_right high
    have := Nat.mul_le_mul_left step below
    omega
  exact floor

/-- For a positive `cost`, `n` is the least number of updates that reach it, at `rate` each. -/
def LeastUpdates (cost rate n : Nat) : Prop :=
  (n - 1) * rate < cost ∧ cost ≤ n * rate

/-- **Figures (task 411, item 3).** The least count of updates that reaches the cost from zero.

Each update adds the least churn of its preset, 128 ETH on mainnet and 64 ETH on minimal.

An entrant costs at most three times the largest effective balance.

With an empty retained core it costs at most that balance.

A starting carry, a cheaper entrant or a higher churn can reach the cost sooner. -/
theorem coreEntry_figures :
    -- The two least churns and the two maxima.
    let mainnet := Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
    let minimal := Config.minimal.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
    let izar := Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    let electra := Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
    -- At Izar's maximum, 8,192 ETH.
    LeastUpdates (3 * izar) mainnet 192 ∧ LeastUpdates izar mainnet 64 ∧
      LeastUpdates (3 * izar) minimal 384 ∧ LeastUpdates izar minimal 128 ∧
      -- When no effective balance is above 2,048 ETH.
      LeastUpdates (3 * electra) mainnet 48 ∧ LeastUpdates electra mainnet 16 ∧
      LeastUpdates (3 * electra) minimal 96 ∧ LeastUpdates electra minimal 32 ∧
      -- The minimal preset has the same two maxima.
      Preset.minimal.MAX_EFFECTIVE_BALANCE_IZAR.toNat = izar ∧
      Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat = electra ∧
      -- Each least churn is a whole number of increments.
      mainnet % Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 ∧
      minimal % Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
  unfold LeastUpdates
  decide

/-- The churns of the first `n` updates of a sequence, summed. -/
def churnsRead (churns : Nat → Gwei) (n : Nat) : Nat :=
  ((List.range n).map fun j => (churns j).toNat).sum

theorem churnsRead_succ (churns : Nat → Gwei) (n : Nat) :
    churnsRead churns (n + 1) = churnsRead churns n + (churns n).toNat := by
  simp [churnsRead, List.range_succ]

/-- With each of the first `n` churns at least `c`, they sum to at least `n * c`. -/
theorem churnsRead_ge {churns : Nat → Gwei} {c : Nat} :
    ∀ n, (∀ j < n, c ≤ (churns j).toNat) → n * c ≤ churnsRead churns n
  | 0, _ => by simp [churnsRead]
  | n + 1, each => by
    rw [churnsRead_succ, Nat.succ_mul]
    have := churnsRead_ge n fun j below => each j (by omega)
    have := each n (by omega)
    omega

/-! ## Along a run -/

/-- The core update of the update input `before` stalls, reading the churn `churn`.

It is ranked, an entrant waits and nobody is admitted (`RankedWithEntrant.stall`).

The witness holds the update's retained core (`coreRetained`) up to order. -/
def UpdateStalls (config : Config) (checks : SignatureChecks) (before : BeaconState preset fork)
    (pq : .pq ≤ fork) (churn : Gwei) : Prop :=
  ∀ next epoch candidates after core,
    EpochStage.action config checks .attestingSetUpdate before = .ok next →
    coreUpdateEpoch before = .ok epoch → getAttestingCandidates before epoch = .ok candidates →
    computeCoreIndicesFrom config before pq epoch candidates = .ok (after, core) →
    ∃ retained kept, coreRetained before pq epoch = .ok retained ∧ kept.Perm retained ∧
      RankedWithEntrant config before after pq epoch core churn kept ∧ ∀ index ∈ core, index ∈ kept

/-- The current epoch of a forked state, as a number. -/
abbrev epochAt (forked : ForkedBeaconState preset) : Nat :=
  (getCurrentEpoch forked.state).toNat

/-- Each slot of a run that crosses an epoch runs an update that stalls.

The update from the `k`-th epoch after the run's first reads the churn `churns k`. -/
def Run.Stalls {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (churns : Nat → Gwei) : Prop :=
  ∀ {z last : ForkedBeaconState preset} (ok : advanceSlotAcross config checks z = .ok last),
    run.Contains (.slot ok) → getCurrentEpoch z.state < getCurrentEpoch last.state →
    ∀ (pq : .pq ≤ z.fork) (before : BeaconState preset z.fork),
      UpdateInput config checks z.state before →
      UpdateStalls config checks before pq (churns (epochAt z - epochAt x))

/-- **Carry growth along a run (task 411, item 1).** From PQ, the carry grows by each churn read.

Over a run whose updates stall, it is the first carry plus the churns of the epochs crossed.

Each churn read is at least `MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA` when that floor is aligned. -/
theorem Run.carry_of_stalls {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (pq : .pq ≤ x.fork) (run : Run config checks x y) {churns : Nat → Gwei}
    (stalls : run.Stalls churns) :
    ∃ pq' : .pq ≤ y.fork, epochAt x ≤ epochAt y ∧
      (y.state.coreEntryBalance pq').toNat =
        (x.state.coreEntryBalance pq).toNat + churnsRead churns (epochAt y - epochAt x) ∧
      (config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat %
          preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 →
        ∀ j < epochAt y - epochAt x,
          config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ (churns j).toNat) := by
  revert stalls
  induction run with
  | nil =>
    intro _
    exact ⟨pq, Nat.le_refl _, by simp [churnsRead], fun _ j below => by omega⟩
  | @snoc middle last pre step ih =>
    intro stalls
    obtain ⟨pqM, mono, carried, floor⟩ := ih fun ok member => stalls ok (.earlier member step)
    cases step with
    | @block f s t engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      have same : epochAt ⟨f, blockRun.processed⟩ = epochAt ⟨f, s⟩ := by
        simp only [epochAt, getCurrentEpoch, (frame_processBlock blockRun.processedOk).slot]
      refine ⟨pqM, same ▸ mono, ?_, same ▸ floor⟩
      simp only [ApplySignedBlockRun.result, processBlock_coreEntryBalance blockRun.processedOk]
      rw [same]
      exact carried
    | slot ok =>
      obtain ⟨after, afterOk, rfl⟩ := advanceSlotAcross_of_pq pqM ok
      have up : epochAt middle ≤ epochAt ⟨middle.fork, after⟩ := by
        simp only [epochAt, getCurrentEpoch_toNat, advanceSlot_slot afterOk]
        exact Nat.div_le_div_right (Nat.le_succ _)
      have most := (Step.slot ok).chainStep.epoch_le_succ
      by_cases crossing : getCurrentEpoch middle.state < getCurrentEpoch after
      · have next : epochAt ⟨middle.fork, after⟩ = epochAt middle + 1 := by
          have := UInt64.lt_iff_toNat_lt.mp crossing
          simp only [epochAt] at most ⊢
          omega
        obtain ⟨before, next', input, updated, read, written⟩ :=
          advanceSlot_carry_crossing pqM afterOk crossing
        obtain ⟨epoch, candidates, after', core, epochOk, candidatesOk, computed, nextEq⟩ :=
          attestingSetUpdate_core pqM updated
        obtain ⟨_, _, -, -, ranked, nobody⟩ := stalls ok (.last pre _) crossing pqM before input
          next' epoch candidates after' core updated epochOk candidatesOk computed
        obtain ⟨grows, -⟩ := ranked.stall nobody
        obtain ⟨-, -, -, -, -, -, -, -, churnOk, -⟩ := ranked
        refine ⟨pqM, by omega, ?_, fun aligned j below => ?_⟩
        · show (after.coreEntryBalance pqM).toNat = _
          rw [written, nextEq, grows, read, carried, next, Nat.sub_add_comm mono, churnsRead_succ]
          omega
        · rcases Nat.lt_or_ge j (epochAt middle - epochAt x) with early | late
          · exact floor aligned j early
          · have : j = epochAt middle - epochAt x := by omega
            subst this
            exact getCoreEntryChurnLimit_ge churnOk aligned
      · have same : epochAt ⟨middle.fork, after⟩ = epochAt middle := by
          have := UInt64.lt_iff_toNat_lt.not.mp crossing
          simp only [epochAt] at up ⊢
          omega
        have kept := (Run.nil.snoc (.slot ok)).carry_of_same_epoch
          (UInt64.toNat_inj.mp same)
          (show CarryIs (middle.state.coreEntryBalance pqM) middle from fun _ => rfl)
        refine ⟨pqM, same ▸ mono, ?_, same ▸ floor⟩
        rw [kept pqM, same]
        exact carried

/-- **Progress along a run (task 411, item 2).** After a run of stalls, an entrant is admitted.

`updated` is the actual update from `before`, the update input of the slot after the run.

Its retained core is short and an open candidate lies outside it, and it is ranked.

It admits once the carry it reads plus its churn reaches `3 * B`, or `B` with an empty core.

The admitted index is in the computed core and outside the retained core it read. -/
theorem Run.admits_of_stalls {checks : SignatureChecks} {x y : ForkedBeaconState preset}
    (pq : .pq ≤ x.fork) (run : Run config checks x y) {churns : Nat → Gwei}
    (stalls : run.Stalls churns) {pq' : .pq ≤ y.fork} {before next : BeaconState preset y.fork}
    (input : UpdateInput config checks y.state before)
    (updated : EpochStage.action config checks .attestingSetUpdate before = .ok next) (B : Nat)
    (bounded : ∀ index balance, effectiveBalanceAt before index = .ok balance →
      balance.toNat ≤ B)
    (entrant : ∀ epoch candidates retained, coreUpdateEpoch before = .ok epoch →
      getAttestingCandidates before epoch = .ok candidates →
      coreRetained before pq' epoch = .ok retained →
      retained.length < config.CORE_SIZE.toNat ∧
        (inInactivityLeak before = .ok false ∨ retained = []) ∧
        ∃ candidate ∈ candidates, candidate ∉ retained ∧ ∃ validator,
          before.validators.data[candidate.toNat]? = some validator ∧
            validator.exitEpoch = FAR_FUTURE_EPOCH)
    (reached : ∀ churn epoch retained, coreUpdateEpoch before = .ok epoch →
      getCoreEntryChurnLimit config before = .ok churn →
      coreRetained before pq' epoch = .ok retained →
      3 * B ≤ (x.state.coreEntryBalance pq).toNat +
          churnsRead churns (epochAt y - epochAt x) + churn.toNat ∨
        (retained = [] ∧ B ≤ (x.state.coreEntryBalance pq).toNat +
          churnsRead churns (epochAt y - epochAt x) + churn.toNat)) :
    ∃ (epoch : Epoch) (candidates : List ValidatorIndex) (after : BeaconState preset y.fork)
      (core retained : List ValidatorIndex),
      coreUpdateEpoch before = .ok epoch ∧ getAttestingCandidates before epoch = .ok candidates ∧
      computeCoreIndicesFrom config before pq' epoch candidates = .ok (after, core) ∧
      next.coreEntryBalance pq' = after.coreEntryBalance pq' ∧
      coreRetained before pq' epoch = .ok retained ∧ ∃ index ∈ core, index ∉ retained := by
  obtain ⟨_, -, carried, -⟩ := run.carry_of_stalls pq stalls
  have read : (before.coreEntryBalance pq').toNat = (x.state.coreEntryBalance pq).toNat +
      churnsRead churns (epochAt y - epochAt x) := by
    rw [congrFun input.carry pq']
    exact carried
  obtain ⟨epoch, candidates, after, core, epochOk, candidatesOk, computed, nextEq⟩ :=
    attestingSetUpdate_core pq' updated
  obtain ⟨retained, retainedOk⟩ := coreRetained_of_computed computed
  obtain ⟨short, ranked, candidate, member, outside, open_⟩ :=
    entrant epoch candidates retained epochOk candidatesOk retainedOk
  refine ⟨epoch, candidates, after, core, retained, epochOk, candidatesOk, computed, nextEq,
    retainedOk, ?_⟩
  rcases RankedWithEntrant.of_candidate computed retainedOk short member open_ outside with
    ⟨leak, nonEmpty, -⟩ | ⟨kept, churn, perm, witness⟩
  · rcases ranked with notLeak | empty
    · rw [notLeak] at leak
      exact absurd (Except.ok.inj leak) (by decide)
    · exact absurd empty nonEmpty
  obtain ⟨-, -, -, -, -, -, -, -, churnOk, -⟩ := id witness
  have target := reached churn epoch retained epochOk churnOk retainedOk
  rw [← read] at target
  obtain ⟨index, inCore, notKept⟩ := witness.admits B bounded (by
    rcases target with high | ⟨empty, high⟩
    · exact .inl high
    · exact .inr ⟨(empty ▸ perm).eq_nil, high⟩)
  exact ⟨index, inCore, fun inside => notKept (perm.mem_iff.mpr inside)⟩

/-- **On a mainnet schedule, after enough stalls the next update admits some entrant.**

The theorem does not say which validator that is, or that a given one is ever admitted.

It holds from any carry, since each churn read is at least 128 ETH.

`cap` bounds every effective balance in the update's input registry.

On a run from genesis it can be 8,192 ETH, Izar's maximum.

Then 191 stalls are enough, or 63 when the retained core is empty.

When no effective balance there is above 2,048 ETH, 47 stalls are enough, or 15.

`coreEntry_figures` counts one more in each case: the update that admits also adds its churn. -/
theorem Run.admits_mainnet {checks : SignatureChecks} {config : Config}
    (scheduled : config.ScheduledFrom Config.mainnet) {x y : ForkedBeaconState Preset.mainnet}
    (pq : .pq ≤ x.fork) (run : Run config checks x y) {churns : Nat → Gwei}
    (stalls : run.Stalls churns) {pq' : .pq ≤ y.fork}
    {before next : BeaconState Preset.mainnet y.fork}
    (input : UpdateInput config checks y.state before)
    (updated : EpochStage.action config checks .attestingSetUpdate before = .ok next)
    -- Every effective balance in the update's input registry is at most `cap`.
    (cap : Nat) (bounded : ∀ index balance, effectiveBalanceAt before index = .ok balance →
      balance.toNat ≤ cap)
    (entrant : ∀ epoch candidates retained, coreUpdateEpoch before = .ok epoch →
      getAttestingCandidates before epoch = .ok candidates →
      coreRetained before pq' epoch = .ok retained →
      retained.length < config.CORE_SIZE.toNat ∧
        (inInactivityLeak before = .ok false ∨ retained = []) ∧
        ∃ candidate ∈ candidates, candidate ∉ retained ∧ ∃ validator,
          before.validators.data[candidate.toNat]? = some validator ∧
            validator.exitEpoch = FAR_FUTURE_EPOCH)
    -- With one more update, the least churns add up to the cost of the entrant.
    (late : 3 * cap ≤ (epochAt y - epochAt x + 1) *
        Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ∨
      (cap ≤ (epochAt y - epochAt x + 1) *
        Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ∧
      ∀ epoch retained, coreUpdateEpoch before = .ok epoch →
        coreRetained before pq' epoch = .ok retained → retained = [])) :
    ∃ (epoch : Epoch) (candidates : List ValidatorIndex)
      (after : BeaconState Preset.mainnet y.fork) (core retained : List ValidatorIndex),
      coreUpdateEpoch before = .ok epoch ∧ getAttestingCandidates before epoch = .ok candidates ∧
      computeCoreIndicesFrom config before pq' epoch candidates = .ok (after, core) ∧
      next.coreEntryBalance pq' = after.coreEntryBalance pq' ∧
      coreRetained before pq' epoch = .ok retained ∧ ∃ index ∈ core, index ∉ retained := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, aligned, -⟩ := coreEntry_figures
  -- The member keeps mainnet's churn floor; only its fork epochs differ.
  have same : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA =
      Config.mainnet.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA := by
    obtain ⟨-, -, _, _, _, _, _, _, _, _, _, rfl⟩ := scheduled
    rfl
  rw [← same] at late aligned
  obtain ⟨_, -, -, floor⟩ := run.carry_of_stalls pq stalls
  have read := churnsRead_ge _ (floor aligned)
  refine run.admits_of_stalls pq stalls input updated _ bounded entrant ?_
  intro churn epoch retained epochOk churnOk retainedOk
  have own := getCoreEntryChurnLimit_ge churnOk aligned
  rcases late with high | ⟨high, empty⟩
  · rw [Nat.succ_mul (epochAt y - epochAt x)] at high
    exact .inl (by omega)
  · rw [Nat.succ_mul (epochAt y - epochAt x)] at high
    exact .inr ⟨empty epoch retained epochOk retainedOk, by omega⟩

/-- **On a minimal schedule, after enough stalls the next update admits some entrant.**

It is `Run.admits_mainnet` with a churn of at least 64 ETH.

At a `cap` of 8,192 ETH, 383 stalls are enough, or 127 when the retained core is empty.

At 2,048 ETH, 95 stalls are enough, or 31. -/
theorem Run.admits_minimal {checks : SignatureChecks} {config : Config}
    (scheduled : config.ScheduledFrom Config.minimal) {x y : ForkedBeaconState Preset.minimal}
    (pq : .pq ≤ x.fork) (run : Run config checks x y) {churns : Nat → Gwei}
    (stalls : run.Stalls churns) {pq' : .pq ≤ y.fork}
    {before next : BeaconState Preset.minimal y.fork}
    (input : UpdateInput config checks y.state before)
    (updated : EpochStage.action config checks .attestingSetUpdate before = .ok next)
    -- Every effective balance in the update's input registry is at most `cap`.
    (cap : Nat) (bounded : ∀ index balance, effectiveBalanceAt before index = .ok balance →
      balance.toNat ≤ cap)
    (entrant : ∀ epoch candidates retained, coreUpdateEpoch before = .ok epoch →
      getAttestingCandidates before epoch = .ok candidates →
      coreRetained before pq' epoch = .ok retained →
      retained.length < config.CORE_SIZE.toNat ∧
        (inInactivityLeak before = .ok false ∨ retained = []) ∧
        ∃ candidate ∈ candidates, candidate ∉ retained ∧ ∃ validator,
          before.validators.data[candidate.toNat]? = some validator ∧
            validator.exitEpoch = FAR_FUTURE_EPOCH)
    -- With one more update, the least churns add up to the cost of the entrant.
    (late : 3 * cap ≤ (epochAt y - epochAt x + 1) *
        Config.minimal.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ∨
      (cap ≤ (epochAt y - epochAt x + 1) *
        Config.minimal.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ∧
      ∀ epoch retained, coreUpdateEpoch before = .ok epoch →
        coreRetained before pq' epoch = .ok retained → retained = [])) :
    ∃ (epoch : Epoch) (candidates : List ValidatorIndex)
      (after : BeaconState Preset.minimal y.fork) (core retained : List ValidatorIndex),
      coreUpdateEpoch before = .ok epoch ∧ getAttestingCandidates before epoch = .ok candidates ∧
      computeCoreIndicesFrom config before pq' epoch candidates = .ok (after, core) ∧
      next.coreEntryBalance pq' = after.coreEntryBalance pq' ∧
      coreRetained before pq' epoch = .ok retained ∧ ∃ index ∈ core, index ∉ retained := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, aligned⟩ := coreEntry_figures
  -- The member keeps minimal's churn floor; only its fork epochs differ.
  have same : config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA =
      Config.minimal.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA := by
    obtain ⟨-, -, _, _, _, _, _, _, _, _, _, rfl⟩ := scheduled
    rfl
  rw [← same] at late aligned
  obtain ⟨_, -, -, floor⟩ := run.carry_of_stalls pq stalls
  have read := churnsRead_ge _ (floor aligned)
  refine run.admits_of_stalls pq stalls input updated _ bounded entrant ?_
  intro churn epoch retained epochOk churnOk retainedOk
  have own := getCoreEntryChurnLimit_ge churnOk aligned
  rcases late with high | ⟨high, empty⟩
  · rw [Nat.succ_mul (epochAt y - epochAt x)] at high
    exact .inl (by omega)
  · rw [Nat.succ_mul (epochAt y - epochAt x)] at high
    exact .inr ⟨empty epoch retained epochOk retainedOk, by omega⟩

end EthLib.Consensus
