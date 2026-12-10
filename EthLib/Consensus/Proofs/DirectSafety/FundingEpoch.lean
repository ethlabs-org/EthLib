module

public import EthLib.Consensus.Proofs.DirectSafety.IntervalFunding
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
import EthLib.Consensus.Proofs.Transition.Invariants

/-!
# Funding across an epoch

The epoch passes conserve the funded stake and the deposit balance to consume.

The exceptions are one epoch of deposit churn and the credits recorded by the replay.

The epoch is cut on the shared schedule: the replay covers the stages before the payments.

The payments write only the queues of builders, and nothing before Gloas.

The stages after the effective-balance update keep the funding.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Classical

noncomputable section

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

private theorem funding_kept_prefix {fork : Fork} {s t : BeaconState preset fork}
    (credit : Nat)
    (size : t.validators.data.size = s.validators.data.size)
    (life : FiniteExitLifecycle s t) (slot : t.slot = s.slot)
    (queue : t.pendingConsolidations = s.pendingConsolidations)
    (effective : ∀ i, i < s.validators.data.size →
      effectiveAt ⟨fork, t⟩ i = effectiveAt ⟨fork, s⟩ i)
    (balances : (∑ i ∈ Finset.range s.validators.data.size,
      (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) ≤ credit) :
    fundedStake ⟨fork, t⟩ ≤ fundedStake ⟨fork, s⟩ + credit := by
  have epoch : getCurrentEpoch t = getCurrentEpoch s := by simp [getCurrentEpoch, slot]
  have sources : fundingSources t = fundingSources s := by
    unfold fundingSources
    rw [queue]
  have bound := fundingPotential_change_of_finiteExit (fundingSources t) (fundingSources s)
    (fun i => actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)
    size life (by rw [epoch]) (fun _ h => Or.inl (sources ▸ h)) (fun i => ?_)
  · rw [fundingPotential_eq, fundingPotential_eq] at bound
    omega
  · by_cases inside : i < s.validators.data.size
    · rw [effective i inside]; omega
    · have outside : s.validators.data[i]? = none := Array.getElem?_eq_none (by omega)
      have outsideT : t.validators.data[i]? = none := Array.getElem?_eq_none (by omega)
      simp only [effectiveAt, outside, outsideT, Option.map_none, Option.getD_none,
        Nat.zero_max]
      omega

private def FundingOrdinary (events : List (BalanceEvent preset)) : Prop :=
  ∀ e ∈ events, e.source ≠ .deposits ∧ e.source ≠ .consolidations

private theorem funding_ordinary_record {fork : Fork} {pre post : BalanceReplay preset fork}
    {source : BalanceSource} {limits action}
    (initial : FundingOrdinary pre.2) (ordinary : source ≠ .deposits ∧ source ≠ .consolidations)
    (ok : recordBalance source limits action pre = .ok post) : FundingOrdinary post.2 := by
  simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at ok
  obtain ⟨⟨credit, debit⟩, _, _, _, rfl⟩ := ok
  intro e member
  rcases List.mem_append.mp member with old | new
  · exact initial e old
  · obtain rfl := List.mem_singleton.mp new
    exact ordinary

private theorem funding_ordinary_rewards {fork : Fork} {pre post : BalanceReplay preset fork}
    (initial : FundingOrdinary pre.2)
    (ok : replayRewards (config := config) pre = .ok post) : FundingOrdinary post.2 :=
  replayRewards_induction (fun pre => FundingOrdinary pre.2)
    (fun prior ok => funding_ordinary_record prior (by decide) ok)
    (fun penalty prior ok => funding_ordinary_record prior
      (by rcases penalty with rfl | rfl <;> decide) ok) initial ok

/-- The recorded reward credits bound the sum of positive balance changes. -/
theorem funding_rewards_balance {fork : Fork} {s t : BeaconState preset fork}
    {events : List (BalanceEvent preset)}
    (replayed : replayRewards (config := config) (s, []) = .ok (t, events)) :
    (∑ i ∈ Finset.range s.validators.data.size,
      (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) ≤
      (events.map fundingCredit).sum := by
  have coverage := coverage_rewards (pre := (s, [])) (coverage_refl ⟨fork, s⟩) replayed
  have bounded := replayRewards_bounded (by simp [EventsBounded]) replayed
  have ordinary := funding_ordinary_rewards (by simp [FundingOrdinary]) replayed
  have balanceBound : (∑ i ∈ Finset.range s.validators.data.size,
      (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) ≤
      (events.map fundingCredit).sum := by
    calc
      _ ≤ ∑ i ∈ Finset.range s.validators.data.size,
          (events.map fun e => coverageDelta false e.before e.after i).sum :=
        Finset.sum_le_sum (fun i _ => coverage false i)
      _ ≤ (events.map fun e => e.credits).sum :=
        coverage_sum_events events _ false
      _ ≤ (events.map fundingCredit).sum := by
        have pointwise : ∀ e ∈ events, e.credits ≤ fundingCredit e := by
          intro e member
          have bound := (bounded e member).1
          have ord := ordinary e member
          cases source : e.source <;> simp_all [fundingCredit]
        clear coverage bounded ordinary replayed
        induction events with
        | nil => simp
        | cons e rest ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (pointwise e (by simp))
            (ih (fun e h => pointwise e (by simp [h])))
  exact balanceBound

private theorem funding_rewards {fork : Fork} {s t : BeaconState preset fork}
    (ok : processRewardsAndPenalties config s = .ok t)
    {events : List (BalanceEvent preset)}
    (replayed : replayRewards (config := config) (s, []) = .ok (t, events)) :
    fundedStake ⟨fork, t⟩ ≤ fundedStake ⟨fork, s⟩ + (events.map fundingCredit).sum := by
  have registry : t.validators = s.validators := by
    rw [processRewardsAndPenalties_frame ok]
  exact funding_kept_prefix _ (congrArg (·.data.size) registry)
    (RegistryLifecycle.of_data (congrArg (·.data) registry)).finiteExit
    (frame_processRewardsAndPenalties ok).slot
    (by rw [processRewardsAndPenalties_frame ok])
    (fun i _ => by simp only [effectiveAt, registry]) (funding_rewards_balance replayed)

private theorem funding_same {fork : Fork} {s t : BeaconState preset fork}
    (registry : t.validators = s.validators) (balances : t.balances = s.balances)
    (slot : t.slot = s.slot) (queue : t.pendingConsolidations = s.pendingConsolidations) :
    fundedStake ⟨fork, t⟩ = fundedStake ⟨fork, s⟩ := by
  simp only [fundedStake, effectiveAt, actualBalanceAt, registry, balances,
    getCurrentEpoch, slot, queue]
  rfl

private theorem funding_registry {fork : Fork} {s t : BeaconState preset fork}
    (ok : processRegistryUpdates config s = .ok t) :
    fundedStake ⟨fork, t⟩ ≤ fundedStake ⟨fork, s⟩ := by
  have bound := funding_kept_prefix 0 (sameSizes_processRegistryUpdates ok).1
    (EpochStage.Edge.finiteExitLifecycle (k := .registry) (config := config)
      (checks := SignatureChecks.acceptAll) ok) (frame_processRegistryUpdates ok).slot
    (processRegistryUpdates_kept ok).2 (effectiveKept_registry ok)
    (by simp only [actualBalanceAt, processRegistryUpdates_balances ok, Nat.sub_self,
          Finset.sum_const_zero]
        exact Nat.le_refl _)
  simpa using bound

/-- The seat pass does not raise the funding, and keeps the deposit carry.

From PQ it writes activations and exits only from the far future.

It keeps the effective balances, the balances and the pending consolidations. -/
private theorem funding_seats {fork : Fork} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks .seats s t) :
    fundedStake ⟨fork, t⟩ + fundingCarry ⟨fork, t⟩ ≤
      fundedStake ⟨fork, s⟩ + fundingCarry ⟨fork, s⟩ := by
  have seated := edge
  simp only [EpochStage.Edge] at seated
  split at seated
  · obtain ⟨_, _, prunedOk, seatedOk, exitedOk⟩ := seated
    obtain ⟨kept, balances, queue⟩ := seatPass_kept prunedOk seatedOk exitedOk
    have carry := edge.depositCarry nofun
    have bound := funding_kept_prefix 0 edge.seats_sameSizes.1 edge.finiteExitLifecycle
      edge.slot_eq queue
      (fun i _ => by
        cases found : s.validators.data[i]? with
        | none =>
          have outside : t.validators.data[i]? = none := Array.getElem?_eq_none (by
            rw [edge.seats_sameSizes.1]
            exact (Array.getElem?_eq_none_iff.mp found))
          simp [effectiveAt, found, outside]
        | some old =>
          obtain ⟨new, newFound, same⟩ := kept i old found
          simp [effectiveAt, found, newFound, same.2.1])
      (by simp only [actualBalanceAt, balances, Nat.sub_self, Finset.sum_const_zero]
          exact Nat.le_refl _)
    simp only [fundingCarry, carry]
    omega
  · subst seated
    exact Nat.le_refl _

private theorem funding_slashings {fork : Fork} {s t : BeaconState preset fork}
    (indexable : s.RegistryIndexable)
    (ok : processSlashings s = .ok t) : fundedStake ⟨fork, t⟩ ≤ fundedStake ⟨fork, s⟩ := by
  obtain ⟨_, _, credits, _⟩ := delayed_slashing_bounds s t indexable ok
  have registry : t.validators = s.validators := by rw [processSlashings_frame ok]
  have bound := funding_kept_prefix 0 (sameSizes_processSlashings ok).1
    (RegistryLifecycle.of_data (congrArg (·.data) registry)).finiteExit
    (frame_processSlashings ok).slot
    (by rw [processSlashings_frame ok])
    (fun i _ => by simp only [effectiveAt, registry]) ?_
  · simpa using bound
  · have covered := coverage_event_sum
      (⟨.slashings, ⟨fork, s⟩, ⟨fork, t⟩, 0, 0⟩ : BalanceEvent preset)
      s.validators.data.size false
    change (∑ i ∈ Finset.range s.validators.data.size,
      (actualBalanceAt ⟨fork, t⟩ i - actualBalanceAt ⟨fork, s⟩ i)) ≤ balanceCredits s t at covered
    omega

/-- The reserve rewards write only balances. -/
private theorem reserve_kept {fork : Fork} {a b : BeaconState preset fork}
    (edge : EpochStage.Edge config checks .reserveRewards a b) :
    b.validators = a.validators ∧ b.slot = a.slot ∧
      b.pendingConsolidations = a.pendingConsolidations := by
  simp only [EpochStage.Edge] at edge
  split at edge
  · exact processReserveRewards_rel (fun a b => b.validators = a.validators ∧ b.slot = a.slot ∧
        b.pendingConsolidations = a.pendingConsolidations) (fun _ => ⟨rfl, rfl, rfl⟩)
      (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.trans one.2.2⟩)
      (fun raised => by
        obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
        exact ⟨rfl, rfl, rfl⟩) edge
  · subst edge
    exact ⟨rfl, rfl, rfl⟩

/-- From PQ, reserve rewards within their issuance raise the funding by at most the issuance. -/
private theorem funding_reserve {fork : Fork} {a b : BeaconState preset fork}
    (edge : EpochStage.Edge config checks .reserveRewards a b) {issuance : Nat}
    (credits : balanceCredits a b ≤ issuance) :
    fundedStake ⟨fork, b⟩ ≤ fundedStake ⟨fork, a⟩ + issuance := by
  obtain ⟨registry, slot, queue⟩ := reserve_kept edge
  refine funding_kept_prefix _ (congrArg (·.data.size) registry)
    (RegistryLifecycle.of_data (congrArg (·.data) registry)).finiteExit slot queue
    (fun i _ => by simp only [effectiveAt, registry]) (le_trans ?_ credits)
  -- Each index beyond the balances of `b` credits nothing.
  have restrict : (∑ i ∈ Finset.range a.validators.data.size,
      (actualBalanceAt ⟨fork, b⟩ i - actualBalanceAt ⟨fork, a⟩ i)) =
      ∑ i ∈ Finset.range a.validators.data.size ∩ Finset.range b.balances.data.size,
        (actualBalanceAt ⟨fork, b⟩ i - actualBalanceAt ⟨fork, a⟩ i) := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro i inside outside
    have beyond : b.balances.data.size ≤ i := by
      simp only [Finset.mem_inter, Finset.mem_range, not_and, not_lt] at outside
      exact outside (Finset.mem_range.mp inside)
    simp [actualBalanceAt, Array.getElem?_eq_none beyond]
  rw [restrict]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (by intros; omega)

/-- A stage that keeps the validators, the balances, the slot and the queue keeps the funding. -/
private theorem funding_stage {fork : Fork} {k : EpochStage} {s t : BeaconState preset fork}
    (edge : EpochStage.Edge config checks k s t)
    (other : k ≠ .rewards ∧ k ≠ .reserveRewards ∧ k ≠ .registry ∧ k ≠ .slashings ∧
      k ≠ .pendingDeposits ∧ k ≠ .pendingConsolidations ∧ k ≠ .effectiveBalances)
    (seats : k ≠ .seats) :
    fundedStake ⟨fork, t⟩ = fundedStake ⟨fork, s⟩ :=
  have kept := edge.records other seats
  funding_same kept.1 kept.2.1 kept.2.2.2.2 kept.2.2.1

/-- The stages before the payments.

The replay events are the rewards and the slashings.

From Electra they also include the pending deposits and the consolidations.

The stages before pending deposits change the funding by at most the credits they record.

From PQ the reserve rewards record their issuance.

That issuance bounds their credits when the events stay within their limits.

From Electra the pending deposits and consolidations then change it by at most a cap.

From PQ the seat pass follows them, and must not raise the potential with the carry. -/
theorem funding_before_of {fork : Fork} {s t : BeaconState preset fork}
    (potential : BeaconState preset fork → Nat) {cap : Nat}
    (ordinary : ∀ {k a b}, EpochStage.Edge config checks k a b →
      k ≠ .rewards ∧ k ≠ .reserveRewards ∧ k ≠ .registry ∧ k ≠ .slashings ∧
        k ≠ .pendingDeposits ∧ k ≠ .pendingConsolidations ∧ k ≠ .effectiveBalances →
        k ≠ .seats → potential b = potential a)
    (seats : ∀ {a b}, EpochStage.Edge config checks .seats a b →
      potential b + fundingCarry ⟨fork, b⟩ ≤ potential a + fundingCarry ⟨fork, a⟩)
    (rewards : ∀ {a b events}, processRewardsAndPenalties config a = .ok b →
      replayRewards (config := config) (a, []) = .ok (b, events) →
      potential b ≤ potential a + (events.map fundingCredit).sum)
    (reserve : ∀ {a b} {issuance : Nat}, EpochStage.Edge config checks .reserveRewards a b →
      balanceCredits a b ≤ issuance → potential b ≤ potential a + issuance)
    (registry : ∀ {a b}, a.slot = s.slot → processRegistryUpdates config a = .ok b →
      potential b ≤ potential a)
    (slashings : ∀ {a b}, a.validators.data.size = s.validators.data.size →
      processSlashings a = .ok b → potential b ≤ potential a)
    (pendingBound : ∀ {a b} (electra : .pectra ≤ fork), a.slot = s.slot →
      s.validators.data.size ≤ a.validators.data.size → BalancesMatch a → ExitsOrdered a →
      PendingConsolidationInvariant config a →
      processPendingBalances config checks a = .ok b →
      ∃ deposited, processPendingDepositsAtFork config checks a electra = .ok deposited ∧
        processPendingConsolidations deposited electra = .ok b ∧
        potential b + (b.depositBalanceToConsume electra).toNat ≤
          potential a + (a.depositBalanceToConsume electra).toNat + cap +
            withdrawnConsolidationCredit ⟨.deposits, ⟨fork, a⟩, ⟨fork, deposited⟩, 0, 0⟩)
    (matched : BalancesMatch s) (ordered : ExitsOrdered s)
    (pending : PendingConsolidationInvariant config s)
    (ok : epochBeforePayments config checks s = .ok t)
    (events : List (BalanceEvent preset))
    (replayed : epochBalanceReplay (config := config) (checks := checks) s = .ok (t, events))
    (bounded : EventsBounded events) :
    potential t + fundingCarry ⟨fork, t⟩ ≤
      potential s + fundingCarry ⟨fork, s⟩ + cap + (events.map fundingCredit).sum := by
  obtain ⟨reset, deposited, consolidated, ⟨⟨justified, scored, rewarded, reserved, registered,
    slashed, justifiedOk, scoredOk, rewardedOk, reservedOk, registeredOk, slashedOk, resetOk⟩,
    rewardEvents, limit, rewardReplay, reserveEvents, reserveReplay, _⟩, depositedOk,
    consolidatedOk, seatedOk, equal⟩ :=
    funding_epoch_site_seats ok replayed
  -- The seat pass follows the pending consolidations.
  have seatsFunding := seats seatedOk
  suffices bound : potential consolidated + fundingCarry ⟨fork, consolidated⟩ ≤
      potential s + fundingCarry ⟨fork, s⟩ + cap + (events.map fundingCredit).sum by omega
  have stages : EpochPrefix config checks s reset :=
    ⟨_, _, _, _, _, _, justifiedOk, scoredOk, rewardedOk, reservedOk, registeredOk, slashedOk,
      resetOk⟩
  have trace := stages.trace
  -- Justification, inactivity and the eth1 reset keep the funding, as epoch stages.
  have justifiedFunding :=
    ordinary justifiedOk ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩ nofun
  have scoredFunding := ordinary scoredOk ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩ nofun
  have rewardFunding := rewards rewardedOk rewardReplay
  -- From PQ the reserve rewards add one event, whose limit bounds their credits.
  obtain ⟨added, reserveEq, reserveFunding⟩ : ∃ added, reserveEvents = rewardEvents ++ added ∧
      potential reserved ≤ potential rewarded + (added.map fundingCredit).sum := by
    simp only [epochReplayAction] at reserveReplay
    split at reserveReplay
    · simp only [recordBalance, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
        Prod.mk.injEq] at reserveReplay
      obtain ⟨⟨credit, debit⟩, limitsOk, after, actionOk, rfl, rfl⟩ := reserveReplay
      cases limitsOk
      refine ⟨_, rfl, ?_⟩
      have member : (⟨.reserve, ⟨fork, rewarded⟩, ⟨fork, after⟩,
          preset.reserveIssuanceAt config rewarded, 0⟩ : BalanceEvent preset) ∈ events := by
        rw [equal]
        simp
      have credits := (bounded _ member).1
      simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, fundingCredit,
        Nat.add_zero] using reserve reservedOk credits
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at reserveReplay
      obtain ⟨rfl, rfl⟩ := reserveReplay
      exact ⟨[], by simp, by simp⟩
  have scoredSlot : scored.slot = s.slot :=
    (scoredOk.records ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩).2.2.2.2.trans
      (justifiedOk.records ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩).2.2.2.2
  have reservedKept := reserve_kept reservedOk
  have registryFunding := registry (reservedKept.2.1.trans
    ((frame_processRewardsAndPenalties rewardedOk).slot.trans scoredSlot)) registeredOk
  have registeredSize : registered.validators.data.size = s.validators.data.size := by
    rw [(sameSizes_processRegistryUpdates registeredOk).1, reservedKept.1,
      processRewardsAndPenalties_frame rewardedOk,
      (scoredOk.records ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩).1,
      (sameSizes_processJustificationAndFinalization justifiedOk).1]
  have slashFunding := slashings registeredSize slashedOk
  have resetFunding := ordinary resetOk ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩ nofun
  dsimp only at equal
  rw [reserveEq] at equal
  rw [equal]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, fundingCredit, Nat.add_zero]
  by_cases electra : .pectra ≤ fork
  · have kept {P : BeaconState preset fork → Prop}
        (step : ∀ {k : EpochStage} {a b : BeaconState preset fork},
          EpochStage.Edge config checks k a b → P a → P b) (start : P s) : P reset :=
      trace.transport (fun a b => P a → P b) (fun _ => id) (fun one two => two ∘ one)
        (fun _ _ _ _ computed => step (EpochStage.action_cases.mp computed)) start
    have resetPending := kept (fun edge => edge.pendingConsolidationInvariant) pending
    -- After justification, the stages up to the eth1 reset are mutator frames.
    obtain ⟨carry, frame, resetMatch⟩ := funding_epoch_prefix electra
      ⟨_, _, _, _, _, _, justifiedOk, scoredOk, rewardedOk, reservedOk, registeredOk, slashedOk,
        resetOk⟩ matched
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at depositedOk consolidatedOk
    have resetOrder : ExitsOrdered reset := frame.exitsOrdered <| by
      simpa only [ExitsOrdered, (processJustificationAndFinalization_keeps
        justifiedOk).2.2.2.2.2.1] using ordered
    have pendingOk : processPendingBalances config checks reset = .ok consolidated := by
      simp only [processPendingBalances, electra, ↓reduceDIte, bind_ok_iff]
      exact ⟨deposited, depositedOk, consolidatedOk⟩
    have justifiedSize : s.validators.data.size ≤ justified.validators.data.size := by
      rw [(sameSizes_processJustificationAndFinalization justifiedOk).1]
    have resetSlot : reset.slot = s.slot := frame.slot.trans
      (justifiedOk.records ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩).2.2.2.2
    obtain ⟨deposited', depositedOk', _, pendingFunding⟩ := pendingBound electra resetSlot
      (justifiedSize.trans frame.registryGrows) resetMatch resetOrder resetPending pendingOk
    rw [Except.ok.inj (depositedOk'.symm.trans depositedOk), carry] at pendingFunding
    simp only [electra, ↓reduceDIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      fundingCredit, fundingCarry, ↓reduceIte, Nat.add_zero]
    have withdrawn : withdrawnConsolidationCredit
        ⟨.deposits, ⟨fork, reset⟩, ⟨fork, deposited⟩, consumedDeposits reset deposited electra,
          0⟩ =
        withdrawnConsolidationCredit ⟨.deposits, ⟨fork, reset⟩, ⟨fork, deposited⟩, 0, 0⟩ := rfl
    rw [withdrawn]
    omega
  · -- Before Electra the pending stages are absent and nothing is carried.
    simp only [EpochStage.Edge, electra, ↓reduceDIte] at depositedOk consolidatedOk
    subst depositedOk consolidatedOk
    simp only [electra, ↓reduceDIte, List.map_nil, List.sum_nil, fundingCarry]
    omega

private theorem funding_before {fork : Fork} {s t : BeaconState preset fork}
    (gloas : Bool) (flag : gloas = false → fork < .glamsterdam)
    (indexable : s.RegistryIndexable)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (matched : BalancesMatch s) (ordered : ExitsOrdered s)
    (pending : PendingConsolidationInvariant config s)
    (signers : .pq ≤ fork → SignersWithinActive s)
    (settled : .pq ≤ fork → ActiveNotWithdrawable s)
    (ok : epochBeforePayments config checks s = .ok t)
    (events : List (BalanceEvent preset))
    (replayed : epochBalanceReplay (config := config) (checks := checks) s = .ok (t, events)) :
    fundedStake ⟨fork, t⟩ + fundingCarry ⟨fork, t⟩ ≤
      fundedStake ⟨fork, s⟩ + fundingCarry ⟨fork, s⟩ + Apriori.depositCapFor config gloas +
        (events.map fundingCredit).sum :=
  funding_before_of (fun a => fundedStake ⟨fork, a⟩) funding_stage funding_seats
    (fun ok replayed => funding_rewards ok replayed)
    (fun edge credits => funding_reserve edge credits)
    (fun _ ok => funding_registry ok)
    (fun {a _} size ok => funding_slashings (by
      change a.validators.data.size ≤ 2 ^ 64
      rw [size]
      exact indexable) ok)
    (fun electra _ _ matched ordered pending ok =>
      funding_pending_balances electra gloas flag delay matched ordered pending ok)
    matched ordered pending ok events replayed
    (epochBalanceReplay_eventsBounded matched indexable signers
      (fun pq => ⟨by omega, settled pq⟩) replayed)

/-- The stages after the effective-balance update keep the funding and the deposit carry. -/
private theorem funding_late_of {fork : Fork} {s t : BeaconState preset fork}
    (potential : BeaconState preset fork → Nat)
    (ordinary : ∀ {k a b}, EpochStage.Edge config checks k a b →
      k ≠ .rewards ∧ k ≠ .reserveRewards ∧ k ≠ .registry ∧ k ≠ .slashings ∧
        k ≠ .pendingDeposits ∧ k ≠ .pendingConsolidations ∧ k ≠ .effectiveBalances →
        k ≠ .seats → potential b = potential a)
    (trace : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesAfter .effectiveBalances) s t) :
    potential t + fundingCarry ⟨fork, t⟩ =
      potential s + fundingCarry ⟨fork, s⟩ := by
  let Same (a b : BeaconState preset fork) : Prop :=
    potential b = potential a ∧
      b.depositBalanceToConsume = a.depositBalanceToConsume
  have same : Same s t := by
    refine trace.transport Same (fun _ => ⟨rfl, rfl⟩)
      (fun one two => ⟨two.1.trans one.1, two.2.trans one.2⟩) ?_
    intro k member a b computed
    have edge := EpochStage.action_cases.mp computed
    have other := EpochStage.records_other_of_mem (by decide) member
    have seats : k ≠ .seats := by
      rintro rfl
      revert member
      decide
    exact ⟨ordinary edge other seats, (edge.records other seats).2.2.2.1⟩
  simp only [fundingCarry, same.1, same.2]

/-- Stage bounds on a potential give an epoch bound including carry and recorded credits. -/
theorem funding_epoch_of {fork : Fork} {s t middle : BeaconState preset fork}
    (potential : BeaconState preset fork → Nat) {cap : Nat}
    (ordinary : ∀ {k a b}, EpochStage.Edge config checks k a b →
      k ≠ .rewards ∧ k ≠ .reserveRewards ∧ k ≠ .registry ∧ k ≠ .slashings ∧
        k ≠ .pendingDeposits ∧ k ≠ .pendingConsolidations ∧ k ≠ .effectiveBalances →
        k ≠ .seats → potential b = potential a)
    (beforeBound : ∀ {b} events, epochBeforePayments config checks s = .ok b →
      epochBalanceReplay (config := config) (checks := checks) s = .ok (b, events) →
      potential b + fundingCarry ⟨fork, b⟩ ≤ potential s + fundingCarry ⟨fork, s⟩ +
        cap + (events.map fundingCredit).sum)
    (effectiveBound : ∀ {a b}, BalancesMatch a →
      processEffectiveBalanceUpdates a = .ok b → potential b ≤ potential a)
    (matched : BalancesMatch s)
    (ok : processEpoch config checks s = .ok t)
    (events : List (BalanceEvent preset))
    (replayed : epochBalanceReplay (config := config) (checks := checks) s = .ok (middle, events)) :
    potential t + fundingCarry ⟨fork, t⟩ ≤
      potential s + fundingCarry ⟨fork, s⟩ + cap + (events.map fundingCredit).sum := by
  obtain ⟨before, paid, prefixTrace, paidOk, rest⟩ := processEpoch_cut .payments ok
  rw [stagesBefore_payments] at prefixTrace
  obtain ⟨ready, updated, between, updatedOk, tail⟩ :=
    rest.cut_after (last := .effectiveBalances) (by decide)
  have paidEdge := EpochStage.action_cases.mp paidOk
  -- No stage runs between the payments and the update.
  have readyEq : ready = paid := by
    rw [show EpochStage.stagesBetween .payments .effectiveBalances = [] from rfl] at between
    cases between
    rfl
  rw [readyEq] at updatedOk
  have updatedEdge := EpochStage.action_cases.mp updatedOk
  -- The payments write only the queues of builders, so they keep the potential and the carry.
  have paidPotential : potential paid = potential before :=
    ordinary paidEdge ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩ nofun
  have paidCarry := paidEdge.depositCarry nofun
  have paidRecords := paidEdge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
  have beforeOk : epochBeforePayments config checks s = .ok before :=
    (epochBeforePayments_eq_run config checks s).trans (EpochTrace.run_ok_iff.mpr prefixTrace)
  -- The replay of the stages before the payments is unique, so it ends at `before`.
  obtain ⟨recorded, recordedOk⟩ := epochBalanceReplay_before beforeOk
  obtain rfl := (Prod.mk.inj (Except.ok.inj (recordedOk.symm.trans replayed))).1
  have bound := beforeBound events beforeOk replayed
  have late := funding_late_of potential ordinary tail
  have beforeMatch : BalancesMatch before :=
    prefixTrace.transport (fun a b => BalancesMatch a → BalancesMatch b)
      (fun _ => id) (fun one two => two ∘ one) (by
        intro k _ a b computed
        have edge := EpochStage.action_cases.mp computed
        by_cases justification : k = .justification
        · subst k
          obtain ⟨validators, balances, _⟩ :=
            edge.records ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩
          simpa only [BalancesMatch, validators, balances] using (id : BalancesMatch a → _)
        · exact edge.balancesMatch_of_not_justification justification) matched
  have paidMatch : BalancesMatch paid := by
    simpa only [BalancesMatch, paidRecords.1, paidRecords.2.1] using beforeMatch
  have effective := effectiveBound paidMatch updatedEdge
  have carry := updatedEdge.depositCarry nofun
  simp only [fundingCarry, carry, paidCarry] at late bound ⊢
  omega

/-- The epoch passes conserve funding apart from churn and the recorded external credits.

The epoch is cut after the stages before the payments, whose replay is unique.

The payments write only the queues of builders.

The churn is at most the deposit cap, whose flag must be set from Gloas on.

From PQ the signers of each flag of the previous epoch must hold at most the active balance.

That bounds the reserve rewards by their issuance.

From PQ no active, unslashed validator may withdraw in the next epoch.

That bounds the pending consolidations by the sources they consume. -/
theorem funding_epoch {fork : Fork} {s t middle : BeaconState preset fork}
    (gloas : Bool) (flag : gloas = false → fork < .glamsterdam)
    (indexable : s.RegistryIndexable)
    (delay : 2 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (matched : BalancesMatch s) (ordered : ExitsOrdered s)
    (pending : PendingConsolidationInvariant config s)
    (signers : .pq ≤ fork → SignersWithinActive s)
    (settled : .pq ≤ fork → ActiveNotWithdrawable s)
    (ok : processEpoch config checks s = .ok t)
    (events : List (BalanceEvent preset))
    (replayed : epochBalanceReplay (config := config) (checks := checks) s = .ok (middle, events)) :
    fundedStake ⟨fork, t⟩ + fundingCarry ⟨fork, t⟩ ≤
      fundedStake ⟨fork, s⟩ + fundingCarry ⟨fork, s⟩ + Apriori.depositCapFor config gloas +
        (events.map fundingCredit).sum := by
  apply funding_epoch_of (fun a => fundedStake ⟨fork, a⟩) funding_stage
    (fun events ok replayed => funding_before gloas flag indexable delay matched ordered
      pending signers settled ok events replayed)
    (fun {a b} _ updatedEdge => ?_) matched ok events replayed
  have sources : fundingSources b = fundingSources a := by
    unfold fundingSources
    rw [show b.pendingConsolidations = a.pendingConsolidations from
      (show EpochStage.Edge config checks .effectiveBalances a b from updatedEdge).samePendingQueue
          nofun]
  rw [← fundingPotential_eq, ← fundingPotential_eq, sources]
  exact funding_effective_updates (fundingSources a) updatedEdge

end

end EthLib.Consensus.DirectSafety
