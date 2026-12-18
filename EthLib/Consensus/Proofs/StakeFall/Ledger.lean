module

public import EthLib.Consensus.Proofs.StakeFall.Attribution
import EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
import Batteries.Data.UInt

/-!
# Proofs: from PQ, the replay of a run books every move of a balance

A step records each pass that moves balances as a balance event, with its states before and after.

From PQ, the passes that a step does not record keep every balance.

So along a run the balance at a position moves by exactly what the events credit and debit there.
-/

@[expose] public section

namespace EthLib.Consensus.StakeFall

open Base DirectSafety

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- What one recorded pass adds to the balance at position `i`. -/
def creditAt (i : Nat) (event : BalanceEvent preset) : Nat :=
  actualBalanceAt event.after i - actualBalanceAt event.before i

/-- What one recorded pass takes from the balance at position `i`. -/
def debitAt (i : Nat) (event : BalanceEvent preset) : Nat :=
  actualBalanceAt event.before i - actualBalanceAt event.after i

/-- What recorded passes add to the balance at position `i`.

They are rewards, deposits, receipts of consolidations, and the rewards of a slashing's reporter. -/
def credits (i : Nat) (events : List (BalanceEvent preset)) : Nat :=
  (events.map (creditAt i)).sum

/-- What recorded passes take from the balance at position `i`. -/
def debits (i : Nat) (events : List (BalanceEvent preset)) : Nat :=
  (events.map (debitAt i)).sum

theorem credits_append (i : Nat) (one two : List (BalanceEvent preset)) :
    credits i (one ++ two) = credits i one + credits i two := by
  simp [credits, List.map_append, List.sum_append]

theorem debits_append (i : Nat) (one two : List (BalanceEvent preset)) :
    debits i (one ++ two) = debits i one + debits i two := by
  simp [debits, List.map_append, List.sum_append]

/-- The balance at `i` of a replay's state, less what its events credit there, plus their debits.

A pass that records its event, or that keeps the balances, keeps this level. -/
def level {fork : Fork} (i : Nat) (p : BalanceReplay preset fork) : ℤ :=
  (actualBalanceAt ⟨fork, p.1⟩ i : ℤ) - credits i p.2 + debits i p.2

/-- A recorded pass keeps the level, since its event holds the states before and after it. -/
theorem record_level {fork : Fork} (i : Nat) (source : BalanceSource)
    {limits : BeaconState preset fork → Except TransitionError (Nat × Nat)}
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork}
    (ok : recordBalance source limits action pre = .ok post) : level i post = level i pre := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, -, after, -, rfl⟩ := ok
  simp only [level, credits, debits, creditAt, debitAt, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  omega

/-- A fold of passes that each keep the level keeps it. -/
theorem foldlM_level {α : Type} {fork : Fork} (i : Nat)
    {g : BalanceReplay preset fork → α → Except TransitionError (BalanceReplay preset fork)}
    (step : ∀ p x p', g p x = .ok p' → level i p' = level i p)
    {items : List α} {pre post : BalanceReplay preset fork} (ok : items.foldlM g pre = .ok post) :
    level i post = level i pre :=
  foldlM_ok_invariant (fun p => level i p = level i pre)
    (fun _ _ _ prior computed => (step _ _ _ computed).trans prior) rfl ok

/-- A carried pass that keeps the balances keeps the level. -/
theorem carry_level {fork : Fork} (i : Nat)
    {action : BeaconState preset fork → Except TransitionError (BeaconState preset fork)}
    {pre post : BalanceReplay preset fork} (ok : carryBalance action pre = .ok post)
    (keep : ∀ u, action pre.1 = .ok u → u.balances = pre.1.balances) :
    level i post = level i pre := by
  simp only [carryBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨u, acted, rfl⟩ := ok
  simp only [level, actualBalanceAt, keep u acted]

/-- A fold of steps that each keep the balances keeps them. -/
theorem foldlM_balances {α ε : Type} {fork : Fork}
    {g : BeaconState preset fork → α → Except ε (BeaconState preset fork)}
    (keep : ∀ u x u', g u x = .ok u' → u'.balances = u.balances)
    {items : List α} {s t : BeaconState preset fork} (ok : items.foldlM g s = .ok t) :
    t.balances = s.balances :=
  foldlM_ok_invariant (fun u => u.balances = s.balances)
    (fun _ _ _ prior computed => (keep _ _ _ computed).trans prior) rfl ok

/-- The rewards pass records each reward and each penalty, so it keeps the level. -/
theorem replayRewards_level {fork : Fork} (i : Nat) {pre post : BalanceReplay preset fork}
    (ok : replayRewards (config := config) pre = .ok post) : level i post = level i pre :=
  replayRewards_induction (config := config) (fun p => level i p = level i pre)
    (fun prior computed => (record_level i _ computed).trans prior)
    (fun _ prior computed => (record_level i _ computed).trans prior) rfl ok

/-- From PQ, the payload of the parent books every move of a balance in its events.

Only its consolidation requests move balances, and each records an event.

The payment of the builder, the deposit, withdrawal and builder requests keep the balances.

So do the preregistrations, the exit requests and the record of the payload. -/
theorem parent_level {fork : Fork} {gloas : .glamsterdam ≤ fork} (pq : .pq ≤ fork) (i : Nat)
    {body : BeaconBlockBody preset fork} {pre post : BalanceReplay preset fork}
    (ok : parentBalanceReplay (config := config) (checks := checks) gloas body pre = .ok post) :
    level i post = level i pre := by
  unfold parentBalanceReplay at ok
  obtain ⟨parented, parentedOk, ok⟩ := bind_ok_iff.mp ok
  by_cases empty : (body.signedExecutionPayloadBid gloas).message.parentBlockHash ≠
      (pre.1.latestExecutionPayloadBid gloas).blockHash
  · -- An empty parent keeps the state.
    rw [ite_eq_left empty] at ok
    obtain rfl := Except.ok.inj ok
    rcases processParentExecutionPayload_ok parentedOk with ⟨-, -, same⟩ | ⟨full, -⟩ | ⟨full, -⟩
    · simp only [level, same]
    · exact absurd full empty
    · exact absurd full empty
  rw [ite_eq_right empty] at ok
  simp only [bind_ok_iff] at ok
  obtain ⟨p1, p1ok, p2, p2ok, p3ok⟩ := ok
  have one := carry_level i p1ok fun u acted => by
    simp only [bind_ok_iff] at acted
    obtain ⟨settled, settledOk, deposited, depositedOk, withdrawnOk⟩ := acted
    rw [foldlM_balances (fun _ _ _ computed => processWithdrawalRequest_balances computed)
      withdrawnOk,
      foldlM_balances (fun _ _ _ computed => (processDepositRequest_registry_balances computed).2)
        depositedOk,
      settleParentPayment_eq settledOk]
  have two := foldlM_level i (fun _ _ _ computed => record_level i _ computed) p2ok
  have three := carry_level i p3ok fun u acted => by
    simp only [bind_ok_iff, show Fork.izar ≤ fork from Nat.le_trans (by decide) pq, ↓reduceDIte,
      pure, Except.pure, Except.ok.injEq] at acted
    obtain ⟨deposited, depositedOk, exited, exitedOk, preregistered, preregisteredOk,
      builderPreregistered, builderPreregisteredOk, requested, exitsOk, -, -, rfl⟩ := acted
    rw [← Array.foldlM_toList] at preregisteredOk builderPreregisteredOk exitsOk
    show requested.balances = p2.1.balances
    rw [foldlM_balances (fun _ _ _ computed => by
        rcases processVoluntaryExitRequest_cases computed with rfl | ⟨_, exited⟩
        · rfl
        · exact (initiateValidatorExit_balances_eq_and_pendingConsolidations_eq exited).1)
        exitsOk,
      foldlM_balances (fun _ _ _ computed => by
        obtain ⟨_, rfl⟩ := processBuilderPreregistrationRequest_eq computed
        rfl) builderPreregisteredOk,
      foldlM_balances (fun _ _ _ computed => by
        obtain ⟨_, rfl⟩ := processValidatorPreregistrationRequest_eq computed
        rfl) preregisteredOk,
      foldlM_balances (fun _ _ _ computed => by
        obtain ⟨_, _, rfl⟩ := processBuilderExitRequest_builders computed
        rfl) exitedOk,
      foldlM_balances (fun _ _ _ computed => by
        obtain ⟨_, _, _, rfl⟩ := processBuilderDepositRequest_builders computed
        rfl) depositedOk]
  rw [three, two, one]

/-- From PQ, the replay of a block books every move of a balance in its events.

The header and the randao keep the balances; every other pass records its event. -/
theorem block_level {fork : Fork} (pq : .pq ≤ fork) (i : Nat) {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {events : List (BalanceEvent preset)}
    (replayed : gloasBlockBalanceReplay (config := config) (checks := checks)
      (Nat.le_trans (by decide) pq) engine s block = .ok (t, events)) :
    actualBalanceAt ⟨fork, s⟩ i + credits i events =
      actualBalanceAt ⟨fork, t⟩ i + debits i events := by
  have heze : .hegota ≤ fork := Nat.le_trans (by decide) pq
  have notHeze : ¬ fork < .hegota := Nat.not_lt_of_le heze
  have notBefore : ¬ fork < .pq := Nat.not_lt_of_le pq
  have notIzar : ¬ fork < .izar := fun izar => notBefore (Nat.lt_trans izar (by decide))
  unfold gloasBlockBalanceReplay at replayed
  simp only [bind_ok_iff, notHeze, notBefore, notIzar, ↓reduceDIte] at replayed
  obtain ⟨p1, p1ok, p2, p2ok, p3, p3ok, p4, p4ok, p5, p5ok, p6, p6ok, p7, p7ok, p8, p8ok,
    lastOk⟩ := replayed
  simp only [pure, Except.pure, Except.ok.injEq] at p5ok lastOk
  subst p5ok lastOk
  have one := parent_level (config := config) (checks := checks) pq i p1ok
  have two := carry_level i p2ok fun u acted => by
    obtain ⟨_, _, rfl⟩ := processBlockHeader_eq acted
    rfl
  have three := record_level i .withdrawals p3ok
  have four := carry_level i p4ok fun u acted => by
    obtain ⟨_, rfl⟩ := processRandao_eq acted
    rfl
  have six := foldlM_level i (fun _ _ _ computed => record_level i _ computed) p6ok
  have seven := foldlM_level i (fun _ _ _ computed => record_level i _ computed) p7ok
  have eight := foldlM_level i (fun _ _ _ computed => record_level i _ computed) p8ok
  have total := eight.trans (seven.trans (six.trans (four.trans (three.trans (two.trans one)))))
  simp only [level, credits, debits, List.map_nil, List.sum_nil] at total
  simp only [credits, debits]
  omega

/-- From PQ, the epoch passes before the payments book every move of a balance in their events.

Justification, inactivity scores, registry updates and the reset keep the balances. -/
theorem epoch_level {fork : Fork} (pq : .pq ≤ fork) (i : Nat) {s t : BeaconState preset fork}
    (before : epochBeforePayments config checks s = .ok t) {events : List (BalanceEvent preset)}
    (replayed : epochBalanceReplay (config := config) (checks := checks) s = .ok (t, events)) :
    actualBalanceAt ⟨fork, s⟩ i + credits i events =
      actualBalanceAt ⟨fork, t⟩ i + debits i events := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  obtain ⟨reset, deposited, ep, -, -, recordedEq⟩ := funding_epoch_site before replayed
  have justifiedBalance := (ep.justifiedOk.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).2.1
  have scoredBalance := (ep.scoredOk.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).2.1
  have rewarded := replayRewards_level (config := config) i ep.replay
  have registeredBalance := processRegistryUpdates_balances ep.registeredOk
  have resetBalance := (ep.resetOk.records ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩).2.1
  subst recordedEq
  simp only [electra, ↓reduceDIte, credits, debits, creditAt, debitAt, List.map_append,
    List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil]
  simp only [level, credits, debits, List.map_nil, List.sum_nil] at rewarded
  simp only [actualBalanceAt, justifiedBalance, scoredBalance, registeredBalance,
    resetBalance] at rewarded ⊢
  omega

/-- From PQ no upgrade is due, so the upgrades after a slot record no event. -/
theorem upgradeBalanceReplay_of_pq {s : ForkedBeaconState preset} (pq : .pq ≤ s.fork) :
    upgradeBalanceReplay (config := config) (checks := checks) s = .ok [] := by
  have due : upgradeDue config s = false := by
    obtain ⟨fork, state⟩ := s
    dsimp only at pq
    cases fork <;> first
      | exact absurd pq (by decide)
      | simp [upgradeDue, Config.nextFork]
  unfold upgradeBalanceReplay
  simp [due, pure, Except.pure]

/-- From PQ, a slot books every move of a balance in its events.

Inside an epoch it moves none; at the end of one, the epoch passes record their events. -/
theorem slot_level {z y : ForkedBeaconState preset}
    (ok : advanceSlotAcross config checks z = .ok y) (pq : .pq ≤ z.fork) (i : Nat)
    {events : List (BalanceEvent preset)} (replayed : (Step.slot ok).balanceEvents = .ok events) :
    actualBalanceAt z i + credits i events = actualBalanceAt y i + debits i events := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  have yEq : y = ⟨z.fork, advanced⟩ := processUpgrades_eq_of_pq pq upgraded
  obtain ⟨run, advancedEq⟩ := advanceSlot_steps advancedOk
  obtain ⟨writes, cachedEq⟩ := processSlot_ok run.cachedOk
  have crossed := upgradeBalanceReplay_of_pq (config := config) (checks := checks)
    (s := ⟨z.fork, advanced⟩) pq
  subst yEq
  have cachedBalance : actualBalanceAt z i = actualBalanceAt ⟨z.fork, run.cached⟩ i := by
    rw [cachedEq]
    rfl
  rcases epochIfLast_cases run.epochedOk with ⟨last, epochOk⟩ | ⟨inside, same⟩
  · obtain ⟨middle, -, recorded, replayOk, -, -, balancesEq, beforeOk⟩ :=
      epochBalanceReplay_result_before run.cached run.epoched epochOk
    have stepEvents := Step.balanceEvents_epoch_slot ok run.cachedOk run.liftedNextOk last replayOk
      advancedOk crossed
    have eventsEq := Except.ok.inj (replayed.symm.trans stepEvents)
    subst eventsEq
    have epoch := epoch_level pq i beforeOk replayOk
    have advancedBalance :
        actualBalanceAt ⟨z.fork, advanced⟩ i = actualBalanceAt ⟨z.fork, middle⟩ i := by
      rw [advancedEq]
      simp only [actualBalanceAt, balancesEq]
    rw [List.append_nil, cachedBalance, advancedBalance]
    omega
  · have stepEvents : (Step.slot ok).balanceEvents = .ok [] := by
      simp [Step.balanceEvents, run.cachedOk, run.liftedNextOk, inside, advancedOk, crossed,
        pure, Except.pure, bind, Except.bind]
    have eventsEq := Except.ok.inj (replayed.symm.trans stepEvents)
    subst eventsEq
    have advancedBalance :
        actualBalanceAt ⟨z.fork, advanced⟩ i = actualBalanceAt ⟨z.fork, run.cached⟩ i := by
      rw [advancedEq]
      simp only [actualBalanceAt, same]
    rw [cachedBalance, advancedBalance]
    simp [credits, debits]

/-- From PQ, along a run, the balance at a position moves by exactly what the events book there.

The events must cover every step of the run. -/
theorem run_level {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (pq : .pq ≤ x.fork) {high : Nat} (cover : (getCurrentEpoch y.state).toNat ≤ high + 1)
    {events : List (BalanceEvent preset)} (replayed : run.balanceEvents high = .ok events)
    (i : Nat) :
    actualBalanceAt x i + credits i events = actualBalanceAt y i + debits i events := by
  induction run generalizing events with
  | nil =>
    cases replayed
    simp [credits, debits]
  | @snoc m z pre step ih =>
    have forkM : .pq ≤ m.fork := Nat.le_trans pq (fork_le_of_chainSteps pre.chainSteps)
    have epochMZ := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps (Run.nil.snoc step).chainSteps)
    simp only [Run.balanceEvents, bind_ok_iff] at replayed
    obtain ⟨earlier, earlierOk, last⟩ := replayed
    rw [ite_eq_left (by omega)] at last
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at last
    obtain ⟨added, addedOk, rfl⟩ := last
    have prior := ih (by omega) earlierOk
    have stepEq : actualBalanceAt m i + credits i added = actualBalanceAt z i + debits i added := by
      cases step with
      | block engine signed due ok =>
        exact block_level forkM i
          (Step.balanceEvents_block_gloas (Nat.le_trans (by decide) forkM) addedOk)
      | slot ok => exact slot_level ok forkM i addedOk
    rw [credits_append, debits_append]
    omega

end EthLib.Consensus.StakeFall
