module

public import EthLib.Consensus.Proofs.StakeFall.Opening
public import EthLib.Consensus.Proofs.StakeFall.Ledger
import EthLib.Consensus.Proofs.Transition.SlotCap
import EthLib.Consensus.Proofs.Transition.BlockLedger
import EthLib.Consensus.Proofs.Transition.IzarCapChange
import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances
import EthLib.Base.Proofs.Uint64

/-!
# Proofs: a balance path for a registry position present at the start of a PQ run

In a block the threshold requests precede the balance changes.

In a slot the effective balance update reads the final balance.

Between these observations the path needs only the net change, which costs at most the credits.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {fork : Fork} {s t : BeaconState preset fork} {i a : Nat} {x : BalancePoint}

private theorem request_cap {izar : .izar ≤ fork} {request : SetSweepThresholdRequest}
    (ok : processSetSweepThresholdRequest s izar request = .ok t) (i : Nat) :
    capAt ⟨fork, t⟩ i = capAt ⟨fork, s⟩ i ∨ actualBalanceAt ⟨fork, s⟩ i ≤ capAt ⟨fork, t⟩ i := by
  unfold processSetSweepThresholdRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' first | split at ok | contradiction | (cases ok; exact .inl rfl)
  have read := ‹liftAccessor (getBalance s _) = _›
  rw [liftAccessor, mapError_ok_iff, getBalance_eq_ok_iff] at read
  rw [liftAccessor, mapError_ok_iff] at ok
  obtain ⟨_, rfl⟩ := setValidator_ok ok
  simp only [capAt, BeaconState.putValidator, Serialization.Ssz.RootedForkList.data_set,
    Array.getElem?_set]
  split
  · subst i
    right
    simp only [actualBalanceAt, read, Option.map_some, Option.getD_some,
      withdrawalMaxEffectiveBalance, izar, ↓reduceIte]
    exact UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp (by assumption))
  · exact .inl rfl

private theorem batch_path {izar : .izar ≤ fork} {requests : List SetSweepThresholdRequest}
    (ok : requests.foldlM (processSetSweepThresholdRequest · izar ·) s = .ok t)
    {e : Nat} (pre : BalancePath preset x ⟨actualBalanceAt ⟨fork, s⟩ i, e, capAt ⟨fork, s⟩ i⟩ a) :
    BalancePath preset x ⟨actualBalanceAt ⟨fork, s⟩ i, e, capAt ⟨fork, t⟩ i⟩ a := by
  induction requests generalizing s with
  | nil => cases ok; exact pre
  | cons request rest ih =>
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨m, first, others⟩ := ok
    have same : actualBalanceAt ⟨fork, m⟩ i = actualBalanceAt ⟨fork, s⟩ i := by
      simp only [actualBalanceAt, IzarCapChange.balances_of_request first]
    rw [← same]
    apply ih others
    rw [same]
    rcases request_cap first i with kept | covered
    · rw [kept]; exact pre
    · exact pre.request _ covered

private theorem block_path (pq : .pq ≤ fork) {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork} (ok : processBlock config checks engine s block = .ok t)
    (inside : i < s.validators.data.size) (pre : BalancePath preset x (pointAt ⟨fork, s⟩ i) a) :
    BalancePath preset x (pointAt ⟨fork, t⟩ i)
      (a + (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) := by
  have izar : .izar ≤ fork := Nat.le_trans (by decide) pq
  have gloas : .glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  have eff := effectiveKept_processBlock ok i inside
  obtain ⟨_, last, started, operated, -, synced⟩ := processBlock_operationsInput ok
  obtain ⟨run, rfl⟩ := started.exists_run
  have notDuring : ¬ (.altair ≤ fork ∧ fork < .izar) := fun h => Nat.not_lt_of_le izar h.2
  simp only [notDuring, ↓reduceDIte, pure, Except.pure, Except.ok.injEq] at synced
  subst t
  have paid := run.parentedOk gloas
  obtain ⟨m, requests, balances, kept, r, batch, validators, -⟩ :=
    BlockLedger.processParentExecutionPayload_before_thresholds izar paid
  have found := Array.getElem?_eq_getElem inside
  obtain ⟨w, read, same⟩ := kept i _ found
  have start : capAt ⟨fork, m⟩ i = capAt ⟨fork, s⟩ i := by
    simp [capAt, read, found, withdrawalMaxEffectiveBalance, izar, same]
  have bal : actualBalanceAt ⟨fork, m⟩ i = actualBalanceAt ⟨fork, s⟩ i := by
    simp only [actualBalanceAt, balances]
  obtain ⟨wp, atP, -⟩ :=
    (registryLifecycle_processParentExecutionPayload_atFork paid).validators i _ found
  obtain ⟨_, _, headed⟩ := processBlockHeader_eq run.headedOk
  obtain ⟨_, revealed⟩ := processRandao_eq run.revealedOk
  have input : run.result.validators = run.parented.validators := by
    rw [StateBeforeOperationsRun.result, run.votedSkipped (Nat.le_trans (by decide) pq), revealed,
      processBlockExecution_validators (run.executedOk (Nat.le_trans (by decide) pq)), headed]
  obtain ⟨v, atV, eq⟩ := BlockLedger.processOperations_maxEffectiveBalance gloas operated
    (show run.result.validators.data[i]? = some wp by rw [input]; exact atP)
  have finish : capAt ⟨fork, last⟩ i = capAt ⟨fork, r⟩ i := by
    simp [capAt, ← validators, atV, atP, withdrawalMaxEffectiveBalance, izar, eq]
  have path := batch_path (i := i) (e := effectiveAt ⟨fork, s⟩ i) (x := x) (a := a) batch
    (by rw [start, bal]; exact pre)
  rw [bal] at path
  unfold pointAt
  rw [eff, finish]
  exact path.move _

private theorem slot_update {z y : ForkedBeaconState preset} (pq : .pq ≤ z.fork)
    (ok : advanceSlotAcross config checks z = .ok y) (inside : i < z.state.validators.data.size) :
    effectiveAt y i = effectiveAt z i ∨
      ∃ b e c r : Gwei, actualBalanceAt y i = b.toNat ∧ effectiveAt z i = e.toNat ∧
        capAt y i = c.toNat ∧ effectiveAt y i = r.toNat ∧
        updatedEffectiveBalance preset c b e = .ok r := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  rw [processUpgrades_eq_of_pq (forked := ⟨z.fork, advanced⟩) pq upgraded]
  obtain ⟨next, cached, epoched, -, cache, epoch, rfl⟩ := advanceSlot_ok advancedOk
  obtain ⟨writes, rfl⟩ := processSlot_ok cache
  rcases epochIfLast_cases epoch with ⟨-, epochOk⟩ | ⟨-, rfl⟩
  · obtain ⟨c, before, after, -, kept, grows, raised, update, validators, balances, -, -⟩ :=
      balanceDrift_epoch_cut epochOk
    have mid : i < before.validators.data.size := by
      rw [raised.1]; exact Nat.lt_of_lt_of_le inside grows
    have found := Array.getElem?_eq_getElem mid
    obtain ⟨b, _, _, _, owned, -⟩ :=
      (IzarEffectiveBalance.processEffectiveBalanceUpdates_ok update).2 i _ found
    obtain ⟨res, atRes, scalar⟩ :=
      processEffectiveBalanceUpdates_effectiveBalance_eq_sweepCap update found owned
    have eff : effectiveAt ⟨z.fork, before⟩ i = effectiveAt z i :=
      (raised.2 i).2.trans (kept i inside)
    refine .inr ⟨_, _, _, _, ?_, ?_, ?_, ?_, scalar⟩
    · simp [actualBalanceAt, balances, owned]
    · rw [← eff]; simp [effectiveAt, found]
    · have izar : .izar ≤ z.fork := Nat.le_trans (by decide) pq
      simp [capAt, validators, atRes, effectiveBalanceUpdateCap,
        withdrawalMaxEffectiveBalance, izar]
    · simp [effectiveAt, validators, atRes]
  · exact .inl rfl

private theorem slot_path {z y : ForkedBeaconState preset} (pq : .pq ≤ z.fork)
    (ok : advanceSlotAcross config checks z = .ok y) (inside : i < z.state.validators.data.size)
    (pre : BalancePath preset x (pointAt z i) a) :
    BalancePath preset x (pointAt y i) (a + (actualBalanceAt y i - actualBalanceAt z i)) := by
  have cap : capAt y i = capAt z i := by
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
    rw [processUpgrades_eq_of_pq (forked := ⟨z.fork, advanced⟩) pq upgraded]
    obtain ⟨_, atEnd, same⟩ := slot_max_eq pq advancedOk i _ (Array.getElem?_eq_getElem inside)
    simp [capAt, atEnd, Array.getElem?_eq_getElem inside, same]
  have moved : BalancePath preset x ⟨actualBalanceAt y i, effectiveAt z i, capAt y i⟩
      (a + (actualBalanceAt y i - actualBalanceAt z i)) := by
    rw [cap]; exact pre.move _
  unfold pointAt
  rcases slot_update pq ok inside with same | ⟨b, e, c, r, bal, old, limit, result, scalar⟩
  · rw [same]; exact moved
  · rw [bal, old, limit] at moved
    rw [bal, result, limit]
    exact moved.update scalar

/-- Each existing position follows a balance path that spends at most its recorded credits. -/
theorem run_balancePath {z y : ForkedBeaconState preset} (run : Run config checks z y)
    (pq : .pq ≤ z.fork) {high : Nat} (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    (i : Nat) (inside : i < z.state.validators.data.size) :
    ∃ a ≤ credits i events, BalancePath preset (pointAt z i) (pointAt y i) a := by
  induction run generalizing events with
  | nil => exact ⟨0, Nat.zero_le _, .nil⟩
  | @snoc m u pre step ih =>
    have forkM := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have insideM := Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)
    have epoch := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    have covered : (getCurrentEpoch m.state).toNat ≤ high + 1 := by omega
    simp only [Run.balanceEvents, bind_ok_iff, covered, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq] at replayed
    obtain ⟨earlier, earlierOk, added, addedOk, rfl⟩ := replayed
    obtain ⟨a, bound, path⟩ := ih covered earlierOk
    have level := run_level (Run.nil.snoc step) forkM cover (events := added)
      (by simp [Run.balanceEvents, covered, addedOk, bind, Except.bind, pure, Except.pure]) i
    refine ⟨a + (actualBalanceAt u i - actualBalanceAt m i), ?_, ?_⟩
    · rw [credits_append]; omega
    cases step with
    | slot ok => exact slot_path forkM ok insideM path
    | block engine signed due ok =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
      exact block_path forkM run.processedOk insideM path

private theorem step_effective {m z : ForkedBeaconState preset} (step : Step config checks m z)
    (pq : .pq ≤ m.fork) (inside : i < m.state.validators.data.size) :
    effectiveAt z i = effectiveAt m i ∨
      effectiveAt z i ≤ min (actualBalanceAt z i) (capAt z i) := by
  cases step with
  | block engine signed due ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact .inl (effectiveKept_processBlock run.processedOk i inside)
  | slot ok =>
    rcases slot_update pq ok inside with same | ⟨b, e, c, r, bal, old, limit, result, scalar⟩
    · exact .inl same
    rw [bal, old, limit, result]
    rcases updatedEffectiveBalance_eq_or_le scalar with rfl | ⟨below, capped⟩
    · exact .inl rfl
    exact .inr (Nat.le_min.mpr ⟨UInt64.le_iff_toNat_le.mp below, UInt64.le_iff_toNat_le.mp capped⟩)

/-- A stayer keeps its opening effective balance or funds the last change from the floor.

Only penalties and queued partial withdrawals can lower that floor after the change. -/
theorem run_effective_le_level {g R z y : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g)
    (history : Run config checks g R) (pre : Run config checks R z) (after : Run config checks z y)
    (pq : .pq ≤ R.fork) (caps : CapOrder preset) (within : y.state.RegistryWithinLimit)
    {i : Nat} (inside : i < R.state.validators.data.size)
    (stays : ∀ w, y.state.validators.data[i]? = some w → getCurrentEpoch y.state < w.exitEpoch)
    {high : Nat} (cover : (getCurrentEpoch z.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : pre.balanceEvents high = .ok events) :
    effectiveAt z i ≤ max (effectiveAt R i)
      (min (actualBalanceAt z i) (capAt z i) + (penalties i events + partials i events)) := by
  rw [← charged_eq]
  induction pre generalizing events with
  | nil => exact Nat.le_max_left _ _
  | @snoc m u pre step ih =>
    have forkM := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have insideM := Nat.lt_of_lt_of_le inside (registryGrows_of_chainSteps pre.chainSteps)
    rcases step_effective step forkM insideM with same | funded
    · have epoch := UInt64.le_iff_toNat_le.mp
        (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
      have covered : (getCurrentEpoch m.state).toNat ≤ high + 1 := by omega
      simp only [Run.balanceEvents, bind_ok_iff, covered, ↓reduceIte, pure, Except.pure,
        Except.ok.injEq] at replayed
      obtain ⟨earlier, earlierOk, added, addedOk, rfl⟩ := replayed
      have prior := ih ((Run.nil.snoc step).append after) covered earlierOk
      have floor := run_floor genesis (history.append pre) (Run.nil.snoc step) after forkM caps
        within insideM stays (Nat.le_refl _) cover (events := added)
        (by simp [Run.balanceEvents, covered, addedOk, bind, Except.bind, pure, Except.pure])
      rw [charged_append]
      omega
    · exact Nat.le_trans funded (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_max_right _ _))

end EthLib.Consensus.StakeFall
