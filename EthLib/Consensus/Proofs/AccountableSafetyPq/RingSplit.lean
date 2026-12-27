module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingCeiling
public import EthLib.Consensus.Proofs.StakeFall.Window
public import EthLib.Consensus.Proofs.StakeFall.Attribution
public import EthLib.Consensus.Proofs.Transition.SlashedPersistence
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.RunKept
public import EthLib.Consensus.Proofs.Transition.RunAttestingSets
public import EthLib.Consensus.Proofs.Transition.AttestingSetsSized
public import EthLib.Consensus.Proofs.Transition.EpochDecomposition
public import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.PendingConsolidations
public import EthLib.Consensus.Proofs.Transition.InactivityLeakCore
public import EthLib.Consensus.Proofs.AttestingSetUpdate
public import EthLib.Consensus.Proofs.PlausibleLivenessSteps
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCoreLedger
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.CoreWindow
import all EthLib.Consensus.Proofs.Transition.EffectiveKept

/-!
# The ring of a later state splits into the ring at `x`, entrants and credits (S2)

`RingSplit` bounds the effective stake of the attesting set that a later state reads.

A member of a core or orbit that `x` holds counts at most its reserve at `x` and its credits.

A member of a later orbit drawn from the registry of `x` could be drawn at `x` too.

So the largest `ORBIT_SIZE` reserves that `x` leaves to the draw bound such members together.

A member that entered a later core paid its effective balance at its update input.

It rises from there by at most one upward band and its credits.

The updates pay at most the bank of `x` and one core entry churn per epoch.

A validator that joins the registry after `x` counts at most its credits.

`ringSplit` proves `RingSplit` from three facts of the parameters.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Uint64 StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Replays and balance paths -/

/-- The replay of two runs in a row splits into the replay of each. -/
theorem balanceEvents_split {x m y : ForkedBeaconState preset} (pre : Run config checks x m)
    (post : Run config checks m y) (high : Nat) {events : List (BalanceEvent preset)}
    (ok : (pre.append post).balanceEvents high = .ok events) :
    ∃ first second, pre.balanceEvents high = .ok first ∧ post.balanceEvents high = .ok second ∧
      events = first ++ second := by
  induction post generalizing events with
  | nil => exact ⟨events, [], ok, rfl, by simp⟩
  | snoc post step ih =>
    simp only [Run.append, Run.balanceEvents, bind_ok_iff] at ok
    obtain ⟨prior, priorOk, rest⟩ := ok
    obtain ⟨first, second, firstOk, secondOk, rfl⟩ := ih priorOk
    split at rest
    · rename_i covered
      obtain ⟨added, addedOk, rest⟩ := bind_ok_iff.mp rest
      simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      refine ⟨first, second ++ added, firstOk, ?_, by simp⟩
      simp [Run.balanceEvents, secondOk, covered, addedOk, bind, Except.bind, pure, Except.pure]
    · rename_i covered
      simp only [pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      refine ⟨first, second, firstOk, ?_, rfl⟩
      simp [Run.balanceEvents, secondOk, covered, bind, Except.bind, pure, Except.pure]

/-- The credits of the second part of a replay are at most those of the whole. -/
theorem credits_le_of_suffix (i : Nat) (first second : List (BalanceEvent preset)) :
    credits i second ≤ credits i (first ++ second) := by
  rw [credits_append]
  exact Nat.le_add_left _ _

/-- Along a balance path the effective balance stays at most the larger of its start and the cap.

The cap does not move. -/
theorem BalancePath.effective_le_max_cap {p : Preset} {m u : BalancePoint} {b : Nat}
    (path : BalancePath p m u b) : u.effective ≤ max m.effective m.cap ∧ u.cap = m.cap := by
  induction path with
  | nil => exact ⟨Nat.le_max_left _ _, rfl⟩
  | move _ _ ih => exact ih
  | update _ ok ih =>
    obtain ⟨le, cap⟩ := ih
    dsimp only at le cap ⊢
    refine ⟨?_, cap⟩
    rcases updatedEffectiveBalance_eq_or_le ok with same | ⟨-, capped⟩
    · rw [same]
      exact le
    · have := UInt64.le_iff_toNat_le.mp capped
      omega

/-- **From a state within its bands, an effective balance rises by at most one band and credits.**

Below its cap the balance is at most one band above the effective balance.

At its cap the effective balance cannot rise. -/
theorem effective_le_of_hysteresis_path {n w : ForkedBeaconState preset}
    (held : Hysteresis n.state) (matched : BalancesMatch n.state) {i a : Nat}
    (path : BalancePath preset (pointAt n i) (pointAt w i) a) :
    effectiveAt w i ≤ effectiveAt n i + preset.upwardBand + a := by
  have funded := path.funded
  obtain ⟨capped, -⟩ := BalancePath.effective_le_max_cap path
  simp only [pointAt] at funded capped
  by_cases below : effectiveAt n i < capAt n i
  · have := actualBalanceAt_le_of_hysteresis held matched below
    omega
  · omega

/-! ## Validators that join the registry -/

/-- A step from a state of a run from genesis funds the effective balance of a new position.

Its effective balance is at most its balance. -/
theorem admission_effective_le {g x y : ForkedBeaconState preset}
    (run : Run config checks g x) (genesis : Genesis config checks g)
    (sources : PendingSources x.state) (pq : .pq ≤ x.fork) (step : Step config checks x y)
    (i : Nat) (absent : x.state.validators.data.size ≤ i) :
    effectiveAt y i ≤ actualBalanceAt y i := by
  have matched := reachable_balancesMatch run genesis
  change x.state.balances.data.size = x.state.validators.data.size at matched
  have izar : Fork.izar ≤ x.fork := Nat.le_trans (by decide) pq
  cases step with
  | block engine signed due ok =>
    obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
    exact admissionFunded_block matched
      (fun early => (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le early.2 izar)).elim)
      blockRun.processedOk i absent
  | slot ok =>
    obtain ⟨next, advanced, upgraded⟩ := bind_ok_iff.mp ok
    have funded := admissionFunded_slot matched sources advanced i absent
    obtain rfl := processUpgrades_eq_of_pq (forked := ⟨x.fork, next⟩) pq upgraded
    exact funded

/-- **A position past the registry of `x` counts at most its credits.**

It starts with no balance, and its admission funds its effective balance from its balance. -/
theorem new_effective_le_credits {g x w : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (shared : Run config checks g x) (run : Run config checks x w)
    -- The state `x` is at PQ or later.
    (pq : .pq ≤ x.fork)
    {high : Nat}
    -- The epoch of `w` is at most `high + 1`.
    (cover : (getCurrentEpoch w.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The balance events of `run` are `events`.
    (replayed : run.balanceEvents high = .ok events)
    {i : Nat}
    -- The position `i` is new since `x`.
    (fresh : x.state.validators.data.size ≤ i) :
    -- Its balance and its effective balance at `w` are at most its credits.
    max (effectiveAt w i) (actualBalanceAt w i) ≤ credits i events := by
  induction run generalizing events with
  | nil =>
    cases replayed
    have matched : x.state.balances.data.size = x.state.validators.data.size :=
      reachable_balancesMatch shared genesis
    have noBalance : x.state.balances.data[i]? = none :=
      Array.getElem?_eq_none (by rw [matched]; exact fresh)
    simp [effectiveAt, actualBalanceAt, credits, Array.getElem?_eq_none fresh, noBalance]
  | @snoc m u pre step ih =>
    have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have epoch := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    have covered : (getCurrentEpoch m.state).toNat ≤ high + 1 := by omega
    simp only [Run.balanceEvents, bind_ok_iff, covered, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at replayed
    obtain ⟨earlier, earlierOk, added, addedOk, rfl⟩ := replayed
    have prior := ih covered earlierOk
    have single : (Run.nil.snoc step).balanceEvents high = .ok added := by
      simp [Run.balanceEvents, covered, addedOk, bind, Except.bind, pure, Except.pure]
    rw [credits_append]
    by_cases inside : i < m.state.validators.data.size
    · obtain ⟨a, paid, path⟩ := run_balancePath (Run.nil.snoc step) forkM cover single i inside
      have funded := path.funded
      simp only [pointAt] at funded
      omega
    · have level := run_level (Run.nil.snoc step) forkM cover single i
      have reach := shared.append pre
      have matchedM : m.state.balances.data.size = m.state.validators.data.size :=
        reachable_balancesMatch reach genesis
      have zero : actualBalanceAt m i = 0 := by
        have none : m.state.balances.data[i]? = none :=
          Array.getElem?_eq_none (by rw [matchedM]; omega)
        simp [actualBalanceAt, none]
      have funded := admission_effective_le reach genesis
        (reach.pendingConsolidation_sources genesis delay) forkM step i (by omega)
      omega

/-! ## The set that an update writes -/

/-- A trace of the epoch stages from a state ends at one state. -/
private theorem epochTrace_eq {fork : Fork} {stages : List EpochStage}
    {s t t' : BeaconState preset fork}
    (one : EpochTrace (EpochStage.action config checks) stages s t)
    (two : EpochTrace (EpochStage.action config checks) stages s t') : t = t' := by
  induction one generalizing t' with
  | nil => cases two; rfl
  | cons ok _ ih =>
    cases two with
    | cons ok' rest' =>
      rw [ok] at ok'
      cases ok'
      exact ih rest'

/-- **The set that an update writes, two epochs after its input.**

Its core is the core that the update writes.

Each member of its orbit is a candidate at the update input: active at the epoch and unslashed. -/
theorem written_set
    -- The shortest seed lookahead is one epoch.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    {fork : Fork}
    -- The fork is PQ or later.
    {pq : .pq ≤ fork}
    {u after : BeaconState preset fork}
    -- The attesting-set update at `u` succeeds and gives `after`.
    (computed : processAttestingSetUpdate config u pq = .ok after) :
    -- The epoch that the update writes fits 64 bits.
    (getCurrentEpoch u).toNat + 2 < 2 ^ 64 ∧
    -- The update writes a set `S` for that epoch.
    ∃ S : AttestingSet preset, getAttestingSet after pq (getCurrentEpoch u + 2) = .ok S ∧
      -- The core of `S` is `updateWritten`.
      S.core.data.toList.toFinset = updateWritten config pq u ∧
      -- Each orbit member of `S` is unslashed and active at that epoch.
      ∀ i ∈ S.orbit.data.toList, ∃ v, u.validators.data[i.toNat]? = some v ∧
        isActiveValidator v (getCurrentEpoch u + 2) = true ∧ v.slashed = false := by
  have writtenEq : updateWritten config pq u = heldCore pq after (getCurrentEpoch u + 2) := by
    unfold updateWritten
    rw [computed]
  rw [processAttestingSetUpdate_eq] at computed
  obtain ⟨epoch, epochOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨⟨middle, core⟩, coreOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨written, writtenOk, computed⟩ := bind_ok_iff.mp computed
  obtain ⟨ring, ringOk, computed⟩ := bind_ok_iff.mp computed
  simp only [pure, Except.pure, Except.ok.injEq] at computed
  subst computed
  obtain ⟨⟨kept, rfl⟩, -, -⟩ := computeCoreIndicesFrom_spec coreOk
  obtain ⟨writtenEpoch, -, -⟩ := computeAttestingSet_spec writtenOk
  obtain ⟨sum, sumOk, oneOk⟩ := bind_ok_iff.mp (mapError_ok_iff.mp epochOk)
  have sumEq := (addChecked_ok_iff.mp sumOk).2
  have epochEq := (addChecked_ok_iff.mp oneOk).2
  rw [lookahead] at sumEq
  simp only [UInt64.toNat_one] at sumEq epochEq
  have fits : (getCurrentEpoch u).toNat + 2 < 2 ^ 64 := by
    have := epoch.toNat_lt
    omega
  have epochIs : epoch = getCurrentEpoch u + 2 := UInt64.toNat_inj.mp (by
    rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega)
  subst epochIs
  have read : getAttestingSet { { u with coreEntryBalance := fun _ => kept } with
      attestingSets := fun _ => ring } pq (getCurrentEpoch u + 2) = .ok written := by
    unfold getAttestingSet
    dsimp only
    rw [readCircular_writeCircular ringOk]
    simp [writtenEpoch, bind, Except.bind, pure, Except.pure]
  obtain ⟨-, active⟩ := getAttestingCandidates_spec candidatesOk
  refine ⟨fits, written, read, ?_, ?_⟩
  · rw [writtenEq, heldCore_of_ok read]
  · intro i member
    unfold computeAttestingSet at writtenOk
    obtain ⟨orbit, orbitOk, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨storedCore, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨storedOrbit, storedOrbitOk, writtenOk⟩ := bind_ok_iff.mp writtenOk
    obtain ⟨_, -, writtenOk⟩ := bind_ok_iff.mp writtenOk
    simp only [pure, Except.pure, Except.ok.injEq] at writtenOk
    subst writtenOk
    have orbitEq := toAttestingSetIndices_ok storedOrbitOk
    obtain ⟨fromPool, -⟩ := computeOrbitIndices_spec orbitOk
    have inOrbit : i ∈ orbit := by
      rw [← orbitEq]
      exact member
    exact active i (List.mem_filter.mp (fromPool i inOrbit)).1

/-- **An update of a run, seen from the state after its slot.**

That state `n` holds the validators the update read, one epoch on.

It reads every set as the update's output does, and its balances are within their bands. -/
theorem updateAt_written
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    {first last : ForkedBeaconState preset} {run : Run config checks first last} {fork : Fork}
    -- The fork is PQ or later.
    (pq : .pq ≤ fork)
    {m u : BeaconState preset fork}
    -- `u` is the input of the attesting-set update in the slot step from `m`.
    (input : Run.UpdateAt run m u) :
    -- The update succeeds with `after`, and `n` is the state after its slot step.
    ∃ n after : BeaconState preset fork,
      processAttestingSetUpdate config u pq = .ok after ∧
      -- That state holds the validators that the update read.
      n.validators = u.validators ∧
      -- It is one epoch later.
      (getCurrentEpoch n).toNat = (getCurrentEpoch u).toNat + 1 ∧
      -- It reads every attesting set as the update's output does.
      (∀ e, getAttestingSet n pq e = getAttestingSet after pq e) ∧
      -- Its effective balances are within their bands.
      Hysteresis n ∧
      -- The run contains that slot step.
      ∃ computed : advanceSlotAcross config checks ⟨fork, m⟩ = .ok ⟨fork, n⟩,
        run.Contains (Step.slot computed) := by
  obtain ⟨epochEq, -, -, -, -⟩ := input.facts pq
  obtain ⟨slotRun, next, computed, contains, boundary, epoched, head, updated⟩ := input
  obtain ⟨before, next', head', updated', tail⟩ := processEpoch_cut .attestingSetUpdate epoched
  obtain rfl := epochTrace_eq head head'
  rw [updated] at updated'
  cases updated'
  have edge := EpochStage.action_cases.mp updated
  simp only [EpochStage.Edge, pq, ↓reduceDIte] at edge
  have nextEpoch : (getCurrentEpoch slotRun.result).toNat = (getCurrentEpoch m).toNat + 1 := by
    rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat]
    exact nextSlot_epoch_of_boundary slotRun.next_toNat boundary
  refine ⟨slotRun.result, next, edge, ?_, ?_, ?_, ?_, ?_⟩
  · -- The update and the stages after it keep the registry.
    have tailKeeps : slotRun.epoched.validators = next.validators :=
      tail.transport (fun (s t : BeaconState preset fork) => t.validators = s.validators)
        (fun _ => rfl) (fun one two => two.trans one)
        (fun _ member _ _ ok => validators_of_tail member ok)
    show slotRun.epoched.validators = u.validators
    rw [tailKeeps, processAttestingSetUpdate_validators edge]
  · rw [epochEq]
    exact nextEpoch
  · -- The stages after the update keep the ring, which a read takes without the slot.
    intro e
    have tailSets : SetsKept next slotRun.epoched :=
      tail.transport SetsKept SetsKept.refl (fun one two => one.trans two)
        fun k member _ _ ok => setsKept_epochStage (fun same => by
          subst same; exact absurd member (by decide)) ok
    exact tailSets.getAttestingSet_eq pq e
  · exact hysteresis_of_pq_boundary computed pq bands (UInt64.lt_iff_toNat_lt.mpr
      (show (getCurrentEpoch m).toNat < (getCurrentEpoch slotRun.result).toNat by omega))
  · exact ⟨computed, contains⟩

/-! ## The core chain of a ledger -/

/-- **A member of a core that a ledger's update writes was in `x`'s next core, or admitted.**

It was admitted by that update or by one before it. -/
theorem Run.CoreLedger.written_cases {fork : Fork}
    -- The fork is PQ or later.
    {pq : .pq ≤ fork}
    {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : Nat}
    {updates : List (BeaconState preset fork)}
    -- `updates` are the inputs of the core updates that `run` holds up to `state`.
    (ledger : Run.CoreLedger pq run state churn updates) :
    -- Take a member `v` of the core that update `j` writes.
    ∀ j (h : j < updates.length) v, v ∈ updateWritten config pq updates[j] →
      -- Either the source holds `v` in its next core.
      v ∈ heldCore pq source (getCurrentEpoch source + 1) ∨
        -- Or an update up to `j` admitted it.
        ∃ i, ∃ hi : i < updates.length, i ≤ j ∧
          v ∈ updateWritten config pq updates[i] \ updateRead pq updates[i] := by
  intro j
  induction j with
  | zero =>
    intro h v member
    by_cases inRead : v ∈ updateRead pq updates[0]
    · left
      rw [ledger.readAt 0 h] at inRead
      simpa [chainRead] using inRead
    · exact .inr ⟨0, h, Nat.le_refl _, Finset.mem_sdiff.mpr ⟨member, inRead⟩⟩
  | succ j ih =>
    intro h v member
    by_cases inRead : v ∈ updateRead pq updates[j + 1]
    · rw [ledger.readAt (j + 1) h] at inRead
      have chained : chainRead config pq source updates (j + 1) =
          updateWritten config pq updates[j] := by
        unfold chainRead
        simp [List.getElem?_eq_getElem (by omega : j < updates.length)]
      rw [chained] at inRead
      rcases ih (by omega) v inRead with old | ⟨i, hi, le, admitted⟩
      · exact .inl old
      · exact .inr ⟨i, hi, by omega, admitted⟩
    · exact .inr ⟨j + 1, h, Nat.le_refl _, Finset.mem_sdiff.mpr ⟨member, inRead⟩⟩

/-- An update's entry limit is at most the exit churn at a bound on its total. -/
theorem coreEntryLimitAt_le_of_total {fork : Fork} {u : BeaconState preset fork} {T : Gwei}
    (totals : ∀ total, getTotalActiveBalance u = .ok total → total.toNat ≤ T.toNat) :
    coreEntryLimitAt config u ≤ exitChurnAt config preset T := by
  unfold coreEntryLimitAt
  split
  · rename_i limit computed
    obtain ⟨total, totalOk, -, -⟩ := getExitChurnLimit_ok_iff.mp computed
    rw [getCoreEntryChurnLimit_eq_exitChurnAt totalOk computed]
    exact exitChurnAt_mono config (totals total totalOk)
  · exact Nat.zero_le _

/-- **A ledger admits at most the source's bank and one exit churn at `T` per update.**

`T` bounds the total at each update input of the ledger's run. -/
theorem Run.CoreLedger.admitted_le_churn {fork : Fork}
    -- The fork is PQ or later.
    {pq : .pq ≤ fork}
    {source state : BeaconState preset fork} {last : ForkedBeaconState preset}
    {run : Run config checks ⟨fork, source⟩ last} {churn : Nat}
    {updates : List (BeaconState preset fork)}
    -- `updates` are the inputs of the core updates that `run` holds up to `state`.
    (ledger : Run.CoreLedger pq run state churn updates)
    {T : Gwei}
    -- The total active balance is at most `T` at each update input of the run.
    (ceiling : ∀ {mid u : BeaconState preset fork}, Run.UpdateAt run mid u →
      ∀ total, getTotalActiveBalance u = .ok total → total.toNat ≤ T.toNat) :
    -- The admitted stake fits the entry balance of the source and one churn per update.
    coreAdmittedSum config pq updates ≤
      (source.coreEntryBalance pq).toNat + updates.length * exitChurnAt config preset T := by
  have spent := ledger.popped
  have each : ∀ y ∈ updates.map (coreEntryLimitAt config), y ≤ exitChurnAt config preset T := by
    intro y member
    obtain ⟨u, inside, rfl⟩ := List.mem_map.mp member
    obtain ⟨i, h, rfl⟩ := List.getElem_of_mem inside
    obtain ⟨mid, input, -, -⟩ := ledger.onRun i h
    exact coreEntryLimitAt_le_of_total (ceiling input)
  have limits : coreEntryLimitSum config updates ≤
      updates.length * exitChurnAt config preset T := by
    simpa using List.sum_le_length_nsmul _ _ each
  omega

/-- A sum over a list is the sum over its positions. -/
theorem list_sum_map_eq_range {α : Type} (l : List α) (f : α → Nat) :
    (l.map f).sum = ∑ i ∈ Finset.range l.length, (l[i]?.map f).getD 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ih]
    simp [Nat.add_comm]

/-- **Members charged each to an update that admitted it weigh at most the admitted stake.**

Each member weighs its effective balance at the input of its update. -/
theorem sum_le_coreAdmittedSum {fork : Fork} (pq : .pq ≤ fork)
    (updates : List (BeaconState preset fork)) (P : Finset ValidatorIndex)
    (σ : ValidatorIndex → Nat)
    (charged : ∀ v ∈ P, ∃ h : σ v < updates.length,
      v ∈ updateWritten config pq updates[σ v] \ updateRead pq updates[σ v]) :
    ∑ v ∈ P, (updates[σ v]?.map fun u => effectiveBalanceNat u v).getD 0 ≤
      coreAdmittedSum config pq updates := by
  classical
  have maps : ∀ v ∈ P, σ v ∈ Finset.range updates.length := fun v member =>
    Finset.mem_range.mpr (charged v member).1
  rw [← Finset.sum_fiberwise_of_maps_to maps, coreAdmittedSum, list_sum_map_eq_range]
  refine Finset.sum_le_sum fun i inside => ?_
  have hi := Finset.mem_range.mp inside
  rw [List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
  unfold coreAdmittedAt Models.stake
  calc ∑ v ∈ P.filter (fun v => σ v = i),
        (updates[σ v]?.map fun u => effectiveBalanceNat u v).getD 0
      = ∑ v ∈ P.filter (fun v => σ v = i), effectiveBalanceNat updates[i] v := by
        refine Finset.sum_congr rfl fun v member => ?_
        rw [(Finset.mem_filter.mp member).2, List.getElem?_eq_getElem hi, Option.map_some,
          Option.getD_some]
    _ ≤ ∑ v ∈ updateWritten config pq updates[i] \ updateRead pq updates[i],
        effectiveBalanceNat updates[i] v := by
        refine Finset.sum_le_sum_of_subset fun v member => ?_
        obtain ⟨inP, same⟩ := Finset.mem_filter.mp member
        obtain ⟨h, admitted⟩ := charged v inP
        subst same
        exact admitted

/-! ## One member of a later ring -/

/-- **An entrant counts at most what its update charged, one upward band and its credits.**

The state after its update's slot is within its bands, with the update's effective balances. -/
theorem Run.CoreLedger.entrant_le
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    {xs zs : BeaconState preset .pq} {w : ForkedBeaconState preset}
    (shared : Run config checks g ⟨.pq, xs⟩) {run : Run config checks ⟨.pq, xs⟩ ⟨.pq, zs⟩}
    (more : Run config checks ⟨.pq, zs⟩ w)
    -- The fork is PQ or later.
    {pq : (Fork.pq) ≤ .pq}
    {churn : Nat} {updates : List (BeaconState preset .pq)}
    -- `updates` are the inputs of the core updates of the run to `zs`.
    (ledger : Run.CoreLedger pq run zs churn updates)
    {high : Nat}
    -- The epoch of `w` is at most `high + 1`.
    (cover : (getCurrentEpoch w.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The balance events of `run` and `more` together are `events`.
    (replayed : (run.append more).balanceEvents high = .ok events)
    {i : Nat}
    -- The run has an update `i`.
    (hi : i < updates.length)
    {v : ValidatorIndex}
    -- The update `i` admits `v` to the core.
    (admitted : v ∈ updateWritten config pq updates[i] \ updateRead pq updates[i]) :
    -- The effective balance at `w` is at most the update's, one band and the credits.
    effectiveAt w v.toNat ≤
      effectiveBalanceNat updates[i] v + preset.upwardBand + credits v.toNat events := by
  obtain ⟨mid, input, -, -⟩ := ledger.onRun i hi
  obtain ⟨n, after, computed, valsEq, -, setsN, held, slot, contains⟩ :=
    updateAt_written bands pq input
  obtain ⟨-, S, readAfter, coreEq, -⟩ := written_set window.lookahead computed
  obtain ⟨pre, post, hsplit⟩ := Run.contains_split run (Step.slot slot) contains
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have reach := shared.append (pre.snoc (Step.slot slot))
  have rangeN := reach.attestingSetsInRange (AttestingSetsInRange.of_lt early _)
  have readN : getAttestingSet n pq (getCurrentEpoch updates[i] + 2) = .ok S := by
    rw [setsN]
    exact readAfter
  have inCore : v ∈ S.core.data.toList := by
    rw [← List.mem_toFinset, coreEq]
    exact (Finset.mem_sdiff.mp admitted).1
  have inside : v.toNat < n.validators.data.size :=
    rangeN pq _ S readN v (by
      rw [AttestingSet.members_eq_mergeSort, (List.mergeSort_perm _ _).mem_iff]
      exact List.mem_append_left _ inCore)
  have whole : run.append more = (pre.snoc (Step.slot slot)).append (post.append more) := by
    rw [hsplit, Run.append_assoc]
  rw [whole] at replayed
  obtain ⟨first, second, -, secondOk, rfl⟩ :=
    balanceEvents_split (pre.snoc (Step.slot slot)) (post.append more) high replayed
  obtain ⟨a, paid, path⟩ := run_balancePath (post.append more) pq cover secondOk v.toNat inside
  have matched : BalancesMatch n := reachable_balancesMatch reach genesis
  have rise := effective_le_of_hysteresis_path (n := ⟨.pq, n⟩) held matched path
  have same : effectiveAt ⟨.pq, n⟩ v.toNat = effectiveBalanceNat updates[i] v := by
    rw [effectiveBalanceNat_eq_balanceAt]
    simp only [effectiveAt, balanceAt, valsEq]
  have suffix := credits_le_of_suffix v.toNat first second
  omega

/-- **A later orbit member from the registry of `x` could be drawn at `x`.**

It is unslashed and active at an epoch at least two after `x`'s, in a state that a run reaches.

So it was unslashed at `x`, with an exit after `x`'s epoch. -/
theorem drawable_of_candidate {xs n : BeaconState preset .pq}
    (pre : Run config checks ⟨.pq, xs⟩ ⟨.pq, n⟩) {e : Epoch}
    (late : (getCurrentEpoch xs).toNat + 2 ≤ e.toNat) {i : ValidatorIndex} {v : Validator}
    (found : n.validators.data[i.toNat]? = some v) (active : isActiveValidator v e = true)
    (clean : v.slashed = false) (inside : i.toNat < xs.validators.data.size) :
    i.toNat ∈ drawable (⟨.pq, xs⟩ : ForkedBeaconState preset) := by
  have readX := Array.getElem?_eq_getElem inside
  obtain ⟨later, laterFound, cycle⟩ :=
    (Run.registryLifecycle_of_pq pre
      (show Fork.izar ≤ Fork.pq by decide)).validators i.toNat _ readX
  rw [found] at laterFound
  cases laterFound
  have unslashed : xs.validators.data[i.toNat].slashed = false := by
    cases flag : xs.validators.data[i.toNat].slashed
    · rfl
    · obtain ⟨w, read, marked⟩ := pre.slashedPersistence i.toNat _ readX flag
      rw [found] at read
      cases read
      simp [clean] at marked
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  have exitLate : getCurrentEpoch xs < xs.validators.data[i.toNat].exitEpoch := by
    by_cases far : xs.validators.data[i.toNat].exitEpoch = FAR_FUTURE_EPOCH
    · rw [far]
      have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      have := e.toNat_lt
      exact UInt64.lt_iff_toNat_lt.mpr (by omega)
    · rw [← cycle.exitEpoch far]
      have := UInt64.lt_iff_toNat_lt.mp active.2
      exact UInt64.lt_iff_toNat_lt.mpr (by omega)
  unfold drawable
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr inside, ?_⟩
  simp [readX, unslashed, exitLate]

/-! ## Sums over a ring -/

/-- The reserves of a set of indices are the reserves of their positions. -/
theorem sum_reserveAt_eq (x : ForkedBeaconState preset) (T : Finset ValidatorIndex) :
    ∑ v ∈ T, reserveAt x v.toNat = reserveOf x (T.image (·.toNat)) := by
  unfold reserveOf
  rw [Finset.sum_image fun a _ b _ same => UInt64.toNat_inj.mp same]

/-- A set of at most `k` positions inside a set has at most its largest reserve of `k` positions. -/
theorem reserveOf_le_largestReserve {x : ForkedBeaconState preset} {k : Nat}
    {T U : Finset Nat} (sub : T ⊆ U) (card : T.card ≤ k) :
    reserveOf x T ≤ largestReserve x k U :=
  Finset.le_sup (f := reserveOf x) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, card⟩)

/-- The ring at `x` of its current or next epoch is at most `ring`. -/
theorem ringAt_le_ring (x : ForkedBeaconState preset) (px : .pq ≤ x.fork) {e : Epoch}
    (which : e = getCurrentEpoch x.state ∨ e = getCurrentEpoch x.state + 1) :
    reserveOf x (corePositions x px e) + largestReserve x config.ORBIT_SIZE.toNat
      ((drawable x ∪ orbitPositions x px e) \ corePositions x px e) ≤
      (stakeSeen config x px).ring := by
  rcases which with rfl | rfl
  · exact Nat.le_max_left _ _
  · exact Nat.le_max_right _ _

/-- A member of a core that a state reads is a position of its registry. -/
theorem toNat_lt_of_heldCore {fork : Fork} {pq : .pq ≤ fork} {s : BeaconState preset fork}
    (range : AttestingSetsInRange s) {e : Epoch} {v : ValidatorIndex}
    (member : v ∈ heldCore pq s e) : v.toNat < s.validators.data.size := by
  unfold heldCore at member
  split at member
  · rename_i set read
    exact range pq e set read v (by
      rw [AttestingSet.members_eq_mergeSort, (List.mergeSort_perm _ _).mem_iff]
      exact List.mem_append_left _ (List.mem_toFinset.mp member))
  · simp at member

/-- A sum splits over three tests applied in turn. -/
theorem sum_split_four {α : Type} (M : Finset α) (p q r : α → Prop) [DecidablePred p]
    [DecidablePred q] [DecidablePred r] (f : α → Nat) :
    ∑ v ∈ M, f v = ∑ v ∈ M with p v, f v + ∑ v ∈ {v ∈ M | ¬ p v} with q v, f v +
      ∑ v ∈ {v ∈ {v ∈ M | ¬ p v} | ¬ q v} with r v, f v +
      ∑ v ∈ {v ∈ {v ∈ M | ¬ p v} | ¬ q v} with ¬ r v, f v := by
  rw [← Finset.sum_filter_add_sum_filter_not M p f,
    ← Finset.sum_filter_add_sum_filter_not {v ∈ M | ¬ p v} q f,
    ← Finset.sum_filter_add_sum_filter_not {v ∈ {v ∈ M | ¬ p v} | ¬ q v} r f]
  omega

/-- A pointwise bound by two terms bounds the sum by the two sums. -/
theorem sum_le_sum_add {α : Type} (T : Finset α) {f a b : α → Nat}
    (le : ∀ v ∈ T, f v ≤ a v + b v) : ∑ v ∈ T, f v ≤ ∑ v ∈ T, a v + ∑ v ∈ T, b v := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum le

/-! ## The ring of a set that a later state reads -/

/-- **The bound of `RingSplit` for any set that a state of the tail reads for its epochs.**

The set is read at `zs` for its current or next epoch, and weighed at a later state `w`.

The updates of the run from `x` to `zs` read totals of at most `A`.

Credits run over the replay from `x` to `w`. -/
theorem ring_le_of_read
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawability delay is positive.
    (delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    {g : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    {xs zs : BeaconState preset .pq} {w : ForkedBeaconState preset}
    (shared : Run config checks g ⟨.pq, xs⟩) (run : Run config checks ⟨.pq, xs⟩ ⟨.pq, zs⟩)
    (more : Run config checks ⟨.pq, zs⟩ w) {A high : Nat}
    -- The total active balance is at most `A` at each update input of the run.
    (ceiling : ∀ {fork : Fork} {mid u : BeaconState preset fork}, Run.UpdateAt run mid u →
      ∀ total, getTotalActiveBalance u = .ok total → total.toNat ≤ (UInt64.ofNat A).toNat)
    -- The epoch of `w` is at most `high + 1`.
    (cover : (getCurrentEpoch w.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)}
    -- The balance events of `run` and `more` together are `events`.
    (replayed : (run.append more).balanceEvents high = .ok events)
    {e : Epoch}
    -- The epoch `e` is at or after the epoch of `zs`.
    (low : (getCurrentEpoch zs).toNat ≤ e.toNat)
    -- The epoch `e` is at most one after the epoch of `zs`.
    (top : e.toNat ≤ (getCurrentEpoch zs).toNat + 1)
    -- The fork is PQ or later.
    {pq : (Fork.pq) ≤ .pq}
    {S : AttestingSet preset}
    -- The attesting set that `zs` holds for `e` is `S`.
    (read : getAttestingSet zs pq e = .ok S) :
    -- The members count at `w` at most the ring at `x`, a band per core seat, entries and credits.
    ∑ v ∈ S.members.toFinset, effectiveAt w v.toNat ≤
      (stakeSeen config ⟨.pq, xs⟩ pq).ring + preset.upwardBand * config.CORE_SIZE.toNat +
        entriesWithin config preset (stakeSeen config ⟨.pq, xs⟩ pq)
          (high + 1 - (getCurrentEpoch xs).toNat) A +
        ∑ v ∈ S.members.toFinset, credits v.toNat events := by
  classical
  have early : g.fork < .pq := by rw [genesis.phase0]; decide
  have epochXZ := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps run.chainSteps)
  have epochZW := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps more.chainSteps)
  change (getCurrentEpoch xs).toNat ≤ (getCurrentEpoch zs).toNat at epochXZ
  change (getCurrentEpoch zs).toNat ≤ (getCurrentEpoch w.state).toNat at epochZW
  have sizedZ := (shared.append run).attestingSetsSized_of_lt (config := config) early
  obtain ⟨coreSmall, orbitSmall⟩ := sizedZ pq e S read
  have rangeX := shared.attestingSetsInRange (AttestingSetsInRange.of_lt early _)
  have mem : ∀ v, v ∈ S.members ↔ v ∈ S.core.data.toList ∨ v ∈ S.orbit.data.toList := fun v => by
    rw [AttestingSet.members_eq_mergeSort, (List.mergeSort_perm _ _).mem_iff, List.mem_append]
  -- A member of the registry of `x` counts its reserve there and its credits.
  have old : ∀ i, i < xs.validators.data.size →
      effectiveAt w i ≤ reserveAt ⟨.pq, xs⟩ i + credits i events := fun i inside =>
    effectiveAt_le_reserveAt_add_credits (run.append more) pq cover replayed inside
  -- A position past it counts its credits.
  have new : ∀ i, xs.validators.data.size ≤ i → effectiveAt w i ≤ credits i events :=
    fun i fresh => (Nat.le_max_left _ _).trans
      (new_effective_le_credits genesis delay shared (run.append more) pq cover replayed fresh)
  have orbitCard : ∀ T : Finset ValidatorIndex, (∀ v ∈ T, v ∈ S.orbit.data.toList) →
      T.card ≤ config.ORBIT_SIZE.toNat := fun T sub =>
    (Finset.card_le_card fun v h => List.mem_toFinset.mpr (sub v h)).trans
      ((List.toFinset_card_le _).trans (by simpa using orbitSmall))
  have coreCard : ∀ T : Finset ValidatorIndex, (∀ v ∈ T, v ∈ S.core.data.toList) →
      T.card ≤ config.CORE_SIZE.toNat := fun T sub =>
    (Finset.card_le_card fun v h => List.mem_toFinset.mpr (sub v h)).trans
      ((List.toFinset_card_le _).trans (by simpa using coreSmall))
  have notCoreOrbit : ∀ v ∈ S.members.toFinset, v ∉ S.core.data.toList →
      v ∈ S.orbit.data.toList := fun v h out =>
    ((mem v).mp (List.mem_toFinset.mp h)).resolve_left out
  generalize hB : preset.upwardBand * config.CORE_SIZE.toNat = B
  by_cases near : e.toNat ≤ (getCurrentEpoch xs).toNat + 1
  · -- The set is held at `x`: its core at `x` and its orbit among the reserves `x` leaves.
    obtain ⟨t, same, kept⟩ := runKept_of_pq (config := config) (checks := checks) pq run
    cases same
    have apart : RingApart xs zs e :=
      RingApart.of_window window.lookahead window.three near (by omega)
    have readX : getAttestingSet xs pq e = .ok S := by
      rw [← kept.attesting pq e apart]
      exact read
    have which : e = getCurrentEpoch xs ∨ e = getCurrentEpoch xs + 1 := by
      rcases Nat.lt_or_ge e.toNat ((getCurrentEpoch xs).toNat + 1) with lt | ge
      · exact .inl (UInt64.toNat_inj.mp (by omega))
      · refine .inr (UInt64.toNat_inj.mp ?_)
        have := e.toNat_lt
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
        omega
    have coreC : heldCore pq xs e = S.core.data.toList.toFinset := heldCore_of_ok readX
    have inRange : ∀ v ∈ S.members.toFinset, v.toNat < xs.validators.data.size := fun v h =>
      rangeX pq e S readX v (List.mem_toFinset.mp h)
    have step1 := sum_le_sum_add S.members.toFinset (fun v h => old _ (inRange v h))
    have splitRes := Finset.sum_filter_add_sum_filter_not S.members.toFinset
      (fun v => v ∈ S.core.data.toList) (fun v => reserveAt ⟨.pq, xs⟩ v.toNat)
    have coreBound : ∑ v ∈ S.members.toFinset.filter (fun v => v ∈ S.core.data.toList),
        reserveAt ⟨.pq, xs⟩ v.toNat ≤ reserveOf ⟨.pq, xs⟩ (corePositions ⟨.pq, xs⟩ pq e) := by
      rw [sum_reserveAt_eq]
      refine Finset.sum_le_sum_of_subset (Finset.image_subset_image fun v h => ?_)
      show v ∈ heldCore pq xs e
      rw [coreC]
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp h).2
    have seatBound : ∑ v ∈ S.members.toFinset.filter (fun v => v ∉ S.core.data.toList),
        reserveAt ⟨.pq, xs⟩ v.toNat ≤ largestReserve ⟨.pq, xs⟩ config.ORBIT_SIZE.toNat
          ((drawable ⟨.pq, xs⟩ ∪ orbitPositions ⟨.pq, xs⟩ pq e) \
            corePositions ⟨.pq, xs⟩ pq e) := by
      rw [sum_reserveAt_eq]
      refine reserveOf_le_largestReserve ?_ ((Finset.card_image_le).trans
        (orbitCard _ fun v hv => notCoreOrbit v (Finset.mem_filter.mp hv).1
          (Finset.mem_filter.mp hv).2))
      intro i h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨inM, notCore⟩ := Finset.mem_filter.mp hv
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ ?_, fun inCore => ?_⟩
      · simp only [orbitPositions, readX]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨v, notCoreOrbit v inM notCore, rfl⟩)
      · unfold corePositions at inCore
        obtain ⟨v', hv', same⟩ := Finset.mem_image.mp inCore
        change v' ∈ heldCore pq xs e at hv'
        rw [UInt64.toNat_inj.mp same, coreC] at hv'
        exact notCore (List.mem_toFinset.mp hv')
    have ring := ringAt_le_ring (config := config) ⟨.pq, xs⟩ pq which
    omega
  · -- The set was written by an update of the run, at least two epochs after `x`.
    have far : (getCurrentEpoch xs).toNat + 2 ≤ e.toNat := by omega
    have sizedX := shared.attestingSetsSized_of_lt (config := config) early
    have nodupX := shared.attestingSetsNodup_of_lt early
    obtain ⟨updates, ledger⟩ := Run.coreLedger (churn := 2 ^ 64) window.lookahead window.three
      pq run sizedX nodupX (fun _ _ limit _ => Nat.le_of_lt limit.toNat_lt)
    have length := ledger.length
    have hjlt : e.toNat - 2 - (getCurrentEpoch xs).toNat < updates.length := by omega
    obtain ⟨mid, input, -, -⟩ := ledger.onRun _ hjlt
    have epochJ := ledger.epochAt _ hjlt
    obtain ⟨n, after, computed, valsEq, epochN, setsN, -, slot, contains⟩ :=
      updateAt_written bands pq input
    obtain ⟨-, S', readAfter, coreEq, orbitCand⟩ := written_set window.lookahead computed
    have eIs : getCurrentEpoch updates[e.toNat - 2 - (getCurrentEpoch xs).toNat] + 2 = e := by
      apply UInt64.toNat_inj.mp
      have := e.toNat_lt
      rw [UInt64.toNat_add, show (2 : UInt64).toNat = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [eIs] at readAfter orbitCand
    obtain ⟨pre, post, hsplit⟩ := Run.contains_split run (Step.slot slot) contains
    obtain ⟨t, same, kept⟩ := runKept_of_pq (config := config) (checks := checks) pq post
    cases same
    have apart : RingApart n zs e :=
      RingApart.of_window window.lookahead window.three (by omega) (by omega)
    have sameS : S = S' := by
      have reads := kept.attesting pq e apart
      rw [read, setsN, readAfter] at reads
      exact Except.ok.inj reads
    subst sameS
    -- The core of `x`'s next epoch, and the set's core.
    have bankEq : (stakeSeen config ⟨.pq, xs⟩ pq).bank = (xs.coreEntryBalance pq).toNat := rfl
    have which : getCurrentEpoch xs + 1 = getCurrentEpoch xs ∨
        getCurrentEpoch xs + 1 = getCurrentEpoch xs + 1 := .inr rfl
    have ring := ringAt_le_ring (config := config) ⟨.pq, xs⟩ pq which
    have parts := sum_split_four S.members.toFinset
      (· ∈ heldCore pq xs (getCurrentEpoch xs + 1)) (· ∈ S.core.data.toList)
      (fun v => v.toNat < xs.validators.data.size) (fun v => effectiveAt w v.toNat)
    have partsCredits := sum_split_four S.members.toFinset
      (· ∈ heldCore pq xs (getCurrentEpoch xs + 1)) (· ∈ S.core.data.toList)
      (fun v => v.toNat < xs.validators.data.size) (fun v => credits v.toNat events)
    -- Members of `x`'s next core.
    have one := sum_le_sum_add (S.members.toFinset.filter
      (· ∈ heldCore pq xs (getCurrentEpoch xs + 1))) (a := fun v => reserveAt ⟨.pq, xs⟩ v.toNat)
      (b := fun v => credits v.toNat events)
      (fun v h => old _ (toNat_lt_of_heldCore rangeX (Finset.mem_filter.mp h).2))
    have oneRes : ∑ v ∈ S.members.toFinset.filter (· ∈ heldCore pq xs (getCurrentEpoch xs + 1)),
        reserveAt ⟨.pq, xs⟩ v.toNat ≤
          reserveOf ⟨.pq, xs⟩ (corePositions ⟨.pq, xs⟩ pq (getCurrentEpoch xs + 1)) := by
      rw [sum_reserveAt_eq]
      exact Finset.sum_le_sum_of_subset
        (Finset.image_subset_image fun v h => (Finset.mem_filter.mp h).2)
    -- Entrants: each was admitted by an update up to the one that wrote the set.
    have charged : ∀ v ∈ (S.members.toFinset.filter
        (¬ · ∈ heldCore pq xs (getCurrentEpoch xs + 1))).filter (· ∈ S.core.data.toList),
        ∃ i, ∃ hi : i < updates.length,
          v ∈ updateWritten config pq updates[i] \ updateRead pq updates[i] := by
      intro v h
      obtain ⟨h', inK⟩ := Finset.mem_filter.mp h
      obtain ⟨-, notC⟩ := Finset.mem_filter.mp h'
      have written : v ∈ updateWritten config pq updates[e.toNat - 2 -
          (getCurrentEpoch xs).toNat] := by
        rw [← coreEq]
        exact List.mem_toFinset.mpr inK
      rcases Run.CoreLedger.written_cases ledger _ hjlt v written with held | ⟨i, hi, -, admitted⟩
      · exact absurd held notC
      · exact ⟨i, hi, admitted⟩
    choose! σ hσ hadm using charged
    have three := sum_le_sum_add ((S.members.toFinset.filter
        (¬ · ∈ heldCore pq xs (getCurrentEpoch xs + 1))).filter (· ∈ S.core.data.toList))
      (f := fun v => effectiveAt w v.toNat)
      (a := fun v => (updates[σ v]?.map fun u => effectiveBalanceNat u v).getD 0 +
        preset.upwardBand)
      (b := fun v => credits v.toNat events) (fun v h => by
        have bound := Run.CoreLedger.entrant_le window bands genesis shared more ledger cover
          replayed (hσ v h) (hadm v h)
        rw [List.getElem?_eq_getElem (hσ v h), Option.map_some, Option.getD_some]
        omega)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul] at three
    have admittedLe := sum_le_coreAdmittedSum pq updates _ σ fun v h => ⟨hσ v h, hadm v h⟩
    have churned := Run.CoreLedger.admitted_le_churn ledger (T := UInt64.ofNat A)
      fun input => ceiling input
    have threeCard := coreCard ((S.members.toFinset.filter
        (¬ · ∈ heldCore pq xs (getCurrentEpoch xs + 1))).filter (· ∈ S.core.data.toList))
      fun v h => (Finset.mem_filter.mp h).2
    have bandCard : Finset.card ((S.members.toFinset.filter
        (¬ · ∈ heldCore pq xs (getCurrentEpoch xs + 1))).filter (· ∈ S.core.data.toList)) *
          preset.upwardBand ≤ preset.upwardBand * config.CORE_SIZE.toNat := by
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul_left _ threeCard
    have epochs : updates.length ≤ high + 1 - (getCurrentEpoch xs).toNat := by omega
    have churnScaled := Nat.mul_le_mul_right (exitChurnAt config preset (UInt64.ofNat A)) epochs
    -- Orbit members from the registry of `x`: among the reserves that `x` leaves to the draw.
    have two := sum_le_sum_add (((S.members.toFinset.filter
        (¬ · ∈ heldCore pq xs (getCurrentEpoch xs + 1))).filter (¬ · ∈ S.core.data.toList)).filter
        (fun v => v.toNat < xs.validators.data.size))
      (a := fun v => reserveAt ⟨.pq, xs⟩ v.toNat) (b := fun v => credits v.toNat events)
      (fun v h => old _ (Finset.mem_filter.mp h).2)
    have twoRes : ∑ v ∈ ((S.members.toFinset.filter
        (¬ · ∈ heldCore pq xs (getCurrentEpoch xs + 1))).filter (¬ · ∈ S.core.data.toList)).filter
        (fun v => v.toNat < xs.validators.data.size), reserveAt ⟨.pq, xs⟩ v.toNat ≤
          largestReserve ⟨.pq, xs⟩ config.ORBIT_SIZE.toNat
            ((drawable ⟨.pq, xs⟩ ∪ orbitPositions ⟨.pq, xs⟩ pq (getCurrentEpoch xs + 1)) \
              corePositions ⟨.pq, xs⟩ pq (getCurrentEpoch xs + 1)) := by
      rw [sum_reserveAt_eq]
      refine reserveOf_le_largestReserve ?_ ((Finset.card_image_le).trans
        (orbitCard _ fun v hv => ?_))
      · intro i h
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp h
        obtain ⟨hv', inside⟩ := Finset.mem_filter.mp hv
        obtain ⟨hv'', notK⟩ := Finset.mem_filter.mp hv'
        obtain ⟨inM, notC⟩ := Finset.mem_filter.mp hv''
        obtain ⟨val, found, active, clean⟩ := orbitCand v (notCoreOrbit v inM notK)
        rw [← valsEq] at found
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
          (drawable_of_candidate (pre.snoc (Step.slot slot)) far found active clean inside),
          fun inCore => ?_⟩
        unfold corePositions at inCore
        obtain ⟨v', hv'', same⟩ := Finset.mem_image.mp inCore
        rw [UInt64.toNat_inj.mp same] at hv''
        exact notC hv''
      · obtain ⟨hv', -⟩ := Finset.mem_filter.mp hv
        obtain ⟨hv'', notK⟩ := Finset.mem_filter.mp hv'
        exact notCoreOrbit v (Finset.mem_filter.mp hv'').1 notK
    -- Orbit members that joined after `x`: their credits.
    have four : ∑ v ∈ ((S.members.toFinset.filter
        (¬ · ∈ heldCore pq xs (getCurrentEpoch xs + 1))).filter (¬ · ∈ S.core.data.toList)).filter
        (fun v => ¬ v.toNat < xs.validators.data.size), effectiveAt w v.toNat ≤
        ∑ v ∈ ((S.members.toFinset.filter
        (¬ · ∈ heldCore pq xs (getCurrentEpoch xs + 1))).filter (¬ · ∈ S.core.data.toList)).filter
        (fun v => ¬ v.toNat < xs.validators.data.size), credits v.toNat events :=
      Finset.sum_le_sum fun v h => new _ (Nat.le_of_not_lt (Finset.mem_filter.mp h).2)
    unfold entriesWithin
    rw [bankEq]
    rw [← hB]
    omega

/-! ## S2 -/

/-- A bound for each set a state reads for its current epoch bounds its ring. -/
theorem ringOf_sum_le {s : ForkedBeaconState preset} (ps : .pq ≤ s.fork) {f h : Nat → Nat}
    {K : Nat}
    (each : ∀ S, getAttestingSet s.state ps (getCurrentEpoch s.state) = .ok S →
      ∑ v ∈ S.members.toFinset, f v.toNat ≤ K + ∑ v ∈ S.members.toFinset, h v.toNat) :
    ∑ i ∈ ringOf s ps, f i ≤ K + ∑ i ∈ ringOf s ps, h i := by
  unfold ringOf
  split
  · rename_i S read
    rw [Finset.sum_image fun a _ b _ same => UInt64.toNat_inj.mp same,
      Finset.sum_image fun a _ b _ same => UInt64.toNat_inj.mp same]
    exact each S read
  · simp

/-- **S2: the ring of a later state is the ring at `x`, the entrants and the credits.**

It holds at the end of a tail and at each update input of the last step of a prefix.

The preset reads the seed one epoch ahead and keeps three sets, with bands of an increment or more.

The withdrawal delay is positive, so a pending consolidation names a source in the registry. -/
theorem ringSplit (window : RingWindow preset) (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    RingSplit config checks preset := by
  have delay : 0 < config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := withdrawDelay
  intro g x y genesis shared tail px py high A events _ cover replayed bounded
  obtain ⟨fx, xs⟩ := x
  obtain rfl : fx = .pq := fork_eq_pq px
  refine ⟨?_, ?_⟩
  · -- The end of the tail.
    cases tail with
    | nil =>
      refine ringOf_sum_le py fun S read => ?_
      exact ring_le_of_read window bands delay genesis shared Run.nil Run.nil
        (fun input => by
          obtain ⟨_, _, _, contains, -⟩ := input
          cases contains)
        cover replayed (Nat.le_refl _) (Nat.le_succ _) read
    | @snoc m y pre step =>
      obtain ⟨fm, ms⟩ := m
      obtain rfl : fm = .pq := fork_eq_pq (Nat.le_trans px (fork_le_of_chainSteps pre.chainSteps))
      obtain ⟨fy, ys⟩ := y
      obtain rfl : fy = .pq := fork_eq_pq py
      have ceiling : TailCeiling pre (UInt64.ofNat A) := bounded pre step .nil rfl
      have next := ChainStep.epoch_le_succ step.chainStep
      have later := UInt64.le_iff_toNat_le.mp
        (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
      change (getCurrentEpoch ys).toNat ≤ (getCurrentEpoch ms).toNat + 1 at next
      change (getCurrentEpoch ms).toNat ≤ (getCurrentEpoch ys).toNat at later
      obtain ⟨t, same, kept⟩ :=
        runKept_of_pq (config := config) (checks := checks) py (Run.nil.snoc step)
      cases same
      have apart : RingApart ms ys (getCurrentEpoch ys) :=
        RingApart.of_window window.lookahead window.three next (Nat.le_succ _)
      refine ringOf_sum_le py fun S read => ?_
      have readM : getAttestingSet ms py (getCurrentEpoch ys) = .ok S := by
        rw [← kept.attesting py _ apart]
        exact read
      exact ring_le_of_read window bands delay genesis shared pre (Run.nil.snoc step)
        (fun input => ceiling.2 input) cover replayed later next readM
  · -- An update input of the last step of a prefix.
    intro s ps before input
    obtain ⟨a, m', pre, step, rest, hsplit, ⟨mid, upd⟩, beforeOk⟩ := input
    obtain ⟨fs, ss⟩ := s
    obtain rfl : fs = .pq := fork_eq_pq ps
    obtain ⟨epochEq, setsEq, -, -, -⟩ := upd.facts ps
    obtain ⟨n, -, -, valsEq, -, -, -, slot, contains⟩ := updateAt_written bands ps upd
    obtain ⟨pre', post', hsplit'⟩ := Run.contains_split _ (Step.slot slot) contains
    -- The prefix up to the update's slot, and the rest of the tail.
    have prefixEq : ((pre.append pre').snoc (Step.slot slot)).append post' = pre.snoc step := by
      have single : pre.snoc step = pre.append (Run.nil.snoc step) := rfl
      rw [single, hsplit', Run.append_assoc]
      rfl
    have tailEq :
        ((pre.append pre').snoc (Step.slot slot)).append (post'.append rest) = tail := by
      rw [← hsplit, ← prefixEq, Run.append_assoc]
    have ceiling : TailCeiling (pre.append pre') (UInt64.ofNat A) := bounded _ _ _ tailEq
    rw [← prefixEq] at beforeOk
    obtain ⟨early, earlyOk, prefix_⟩ :=
      Run.balanceEvents_prefix ((pre.append pre').snoc (Step.slot slot)) post' high before beforeOk
    have toEnd := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (post'.append rest).chainSteps)
    change (getCurrentEpoch n).toNat ≤ (getCurrentEpoch y.state).toNat at toEnd
    refine ringOf_sum_le ps fun S read => ?_
    have readMid : getAttestingSet mid ps (getCurrentEpoch mid) = .ok S := by
      rw [← epochEq, ← setsEq]
      exact read
    have bound := ring_le_of_read window bands delay genesis shared (pre.append pre')
      (Run.nil.snoc (Step.slot slot)) (fun input => ceiling.2 input)
      (show (getCurrentEpoch n).toNat ≤ high + 1 by omega) earlyOk
      (Nat.le_refl _) (Nat.le_succ _) readMid
    have effEq : ∀ v ∈ S.members.toFinset,
        effectiveAt ⟨.pq, ss⟩ v.toNat = effectiveAt ⟨.pq, n⟩ v.toNat := fun v _ => by
      simp only [effectiveAt, valsEq]
    rw [Finset.sum_congr rfl effEq]
    exact bound.trans (Nat.add_le_add_left
      (Finset.sum_le_sum fun v _ => credits_le_of_prefix v.toNat prefix_) _)

end EthLib.Consensus.DirectSafety
