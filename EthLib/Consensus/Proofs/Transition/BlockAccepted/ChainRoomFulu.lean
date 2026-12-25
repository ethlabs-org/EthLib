module

public import EthLib.Consensus.Proofs.Transition.BlockAccepted.BuilderEther
public import EthLib.Consensus.Proofs.Transition.BlockAccepted.ChainRoomRun
-- The proofs use the private balances of the builders across an upgrade.
import all EthLib.Consensus.Proofs.Transition.BlockAccepted.BuilderEther
-- The proofs use the private queues and weights across a slot and an upgrade.
import all EthLib.Consensus.Proofs.Transition.BlockAccepted.ChainRoomQueues
import all EthLib.Consensus.Proofs.Transition.BlockAccepted.ChainRoomWeights
-- The proofs use the private number of builders across the upgrades of a slot.
import all EthLib.Consensus.Proofs.Transition.PaymentFactsRun
-- The proofs use the private facts of a chain after a slot, before its upgrades.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainHolds
-- The proofs use the private facts of a mainnet schedule and of a chain of blocks.
import all EthLib.Consensus.Proofs.Transition.Totality.ChainRun
-- The proofs use the private bound on the load of a run.
import all EthLib.Consensus.Proofs.Transition.Totality.RunStep

/-!
# Proofs: the upgrade to Gloas gives a chain the room that a block needs

A Fulu state has no builder and no builder payment.

The upgrade of [EIP-7732] makes builders from the pending deposits, with no payment open.

So the bounds of the chain on the pending deposits bound the builders and their balances.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}
  {budget builders index : Nat}

/-- What a Fulu state needs so that the upgrade to Gloas gives `PendingRoom`. -/
structure FuluRoom (index : Nat) (forked : ForkedBeaconState preset) : Prop where
  /-- The state is at Fulu. -/
  fulu : forked.fork = .fusaka
  /-- The queued partial withdrawals of each validator fit with the least balance to activate. -/
  sums : PartialSumsFit forked.state
  /-- The next withdrawal index is at most the bound. -/
  indexed : ∀ capella : .shapella ≤ forked.fork,
    (forked.state.nextWithdrawalIndex capella).toNat ≤ index
  /-- The keys of the sync committees are in the registry. -/
  keys : SyncKeysInside forked.state
  /-- The votes on the deposit contract are at most one for each slot of the period. -/
  votes : Eth1VotesWithin forked.state

/-- The room of a state after some slots that start at Fulu.

After the upgrade to Gloas, the builders hold at most what the pending deposits held. -/
def RoomFromFulu (builders index budget : Nat) (forked : ForkedBeaconState preset) : Prop :=
  FuluRoom index forked ∨ PendingRoom builders index budget forked ∧
    ∀ gloas : .glamsterdam ≤ forked.fork, builderBalanceSum forked.state gloas ≤ budget

/-- **One slot from Fulu keeps the room, and the upgrade to Gloas gives that of a Gloas state.** -/
theorem FuluRoom.advanceSlotAcross (positive : preset.PaymentQuorumPositive)
    {forked next : ForkedBeaconState preset} (holds : FuluRoom index forked)
    -- Before the upgrade, the pending deposits are within the bounds in number and in amount.
    (queued : ∀ advanced, advanceSlot config checks forked.state = .ok advanced →
      (∀ electra, (advanced.pendingDeposits electra).data.size ≤ builders) ∧
        pendingDepositSum advanced ≤ budget)
    -- The effective balances of `next` are within the budget.
    (summed : effectiveBalanceSum next.state ≤ budget)
    -- The slot and its upgrades take `forked` to `next`.
    (computed : advanceSlotAcross config checks forked = .ok next) :
    -- Then `next` keeps the Fulu room, or has the Gloas room with builders within the budget.
    RoomFromFulu builders index budget next := by
  have keys := holds.keys.advanceSlotAcross computed
  have votes := holds.votes.advanceSlotAcross computed
  obtain ⟨fork, state⟩ := forked
  obtain ⟨fulu, sums, indexed, -, -⟩ := holds
  dsimp only at fulu
  subst fulu
  have facts := ForkedPaymentFacts.advanceSlotAcross positive
    (fun gloas => absurd gloas (by dsimp only; decide)) computed
  have committees : next.fork < .izar → PtcMembersInside next.state := fun early =>
    PtcMembersInside.advanceSlotAcross (fun gloas => absurd gloas (by dsimp only; decide)) early
      computed
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  have kept := QueuesKept.advanceSlot (show Fork.altair ≤ .fusaka by decide) advancedOk
  have advancedSums : PartialSumsFit advanced := PartialSumsFit.of_eq sums kept.partials
  have advancedIndex : (advanced.nextWithdrawalIndex
      (show Fork.shapella ≤ .fusaka by decide)).toNat ≤ index := by
    rw [kept.index]
    exact indexed (show Fork.shapella ≤ .fusaka by decide)
  obtain ⟨counted, amount⟩ := queued advanced advancedOk
  rw [processUpgrades] at upgraded
  split at upgraded
  swap
  · -- With no upgrade due, the state is still at Fulu.
    cases upgraded
    exact .inl ⟨rfl, advancedSums, fun _ => advancedIndex, keys, votes⟩
  obtain ⟨post, postOk, rest⟩ := bind_ok_iff.mp upgraded
  simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at postOk
  obtain ⟨first, firstOk, rfl⟩ := postOk
  have start : Fork.glamsterdam ≤ .glamsterdam := by decide
  have late : .glamsterdam ≤ next.fork := processUpgrades_fork_le rest
  have few := (upgradeToGloas_builders_size_le firstOk).trans
    (counted (show Fork.pectra ≤ .fusaka by decide))
  have ether := (upgradeToGloas_builderBalanceSum_le firstOk).trans amount
  obtain ⟨payments, -, -⟩ := upgradeToGloas_builderFields firstOk
  have empty := paymentAt_of_replicate (gloas := start) payments
  -- The upgrade carries the queue of partial withdrawals and the withdrawal index.
  have queues : QueuesWithin index (⟨.glamsterdam, first⟩ : ForkedBeaconState preset) := by
    unfold upgradeToGloas at firstOk
    obtain ⟨root, -, windowed⟩ := bind_ok_iff.mp firstOk
    obtain ⟨window, -, onboarded⟩ := bind_ok_iff.mp windowed
    obtain ⟨⟨_, _, rfl⟩, -⟩ := onboardBuildersFromPendingDeposits_spec onboarded
    exact ⟨start, fun _ owner => advancedSums (show Fork.pectra ≤ .fusaka by decide) owner,
      advancedIndex⟩
  have shifted : Shifted budget (⟨.glamsterdam, first⟩ : ForkedBeaconState preset) :=
    ⟨start, fun position _ => by rw [empty]; exact Nat.zero_le _,
      fun position _ => by rw [empty]; rfl⟩
  refine .inr ⟨⟨⟨late, facts late, ?_⟩,
    processUpgrades_induction (fun held ok => held.upgradeNext ok) queues rest,
    (processUpgrades_induction (property := Shifted budget) (fun held ok => held.upgradeNext ok)
      shifted rest).within summed, committees, keys, votes⟩, fun gloas => ?_⟩
  · rw [processUpgrades_builders_size rest start late]
    exact few
  · obtain ⟨_, same⟩ := processUpgrades_induction
      (property := fun upgraded : ForkedBeaconState preset =>
        ∃ since : .glamsterdam ≤ upgraded.fork,
          builderBalanceSum upgraded.state since = builderBalanceSum first start)
      (fun {_ post} ⟨since, same⟩ stepOk => ⟨Nat.le_trans since (Nat.le_of_lt post.property),
        (builderBalanceSum_upgradeNext stepOk since _).trans same⟩) ⟨start, rfl⟩ rest
    rw [same]
    exact ether

/-- A run of slots from Fulu keeps the room, with its upgrades. -/
theorem FuluRoom.advanceSlotsAcross (positive : preset.PaymentQuorumPositive) :
    -- A run of `count` slots from a state with the Fulu room keeps the room, as below.
    ∀ (count : Nat) {forked next : ForkedBeaconState preset}, FuluRoom index forked →
      -- After each slot of the run and before its upgrades, the pending deposits are bounded.
      (∀ steps < count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        ∀ advanced, advanceSlot config checks reached.state = .ok advanced →
          (∀ electra, (advanced.pendingDeposits electra).data.size ≤ builders) ∧
            pendingDepositSum advanced ≤ budget) →
      -- The effective balances after each slot of the run are within the budget.
      (∀ steps ≤ count, ∀ reached, advanceSlotsAcross config checks steps forked = .ok reached →
        effectiveBalanceSum reached.state ≤ budget) →
      advanceSlotsAcross config checks count forked = .ok next →
        RoomFromFulu builders index budget next
  | 0, forked, next, holds, _, _, computed => by
    simp only [Consensus.advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    exact computed ▸ .inl holds
  | count + 1, forked, next, holds, queued, summed, computed => by
    obtain ⟨reached, reachedOk, rest⟩ := bind_ok_iff.mp computed
    -- The rest of the run starts one slot later.
    have shifted : ∀ {steps last}, Consensus.advanceSlotsAcross config checks steps reached =
        .ok last → Consensus.advanceSlotsAcross config checks (steps + 1) forked = .ok last :=
      fun lastOk => by
        simp only [Consensus.advanceSlotsAcross, reachedOk, bind, Except.bind]
        exact lastOk
    have later : ∀ steps ≤ count, ∀ last,
        Consensus.advanceSlotsAcross config checks steps reached = .ok last →
          effectiveBalanceSum last.state ≤ budget := fun steps le last lastOk =>
      summed (steps + 1) (by omega) last (shifted lastOk)
    rcases holds.advanceSlotAcross positive (queued 0 (Nat.succ_pos _) forked rfl)
      (later 0 (Nat.zero_le _) reached rfl) reachedOk with still | ⟨room, ether⟩
    · exact FuluRoom.advanceSlotsAcross positive count still
        (fun steps lt last lastOk => queued (steps + 1) (by omega) last (shifted lastOk)) later rest
    · have whole := room.advanceSlotsAcross positive count later rest
      refine .inr ⟨whole, fun gloas => ?_⟩
      rw [builderBalanceSum_advanceSlotsAcross count room.payments.gloas gloas rest]
      exact ether _

section Chain

variable {start : RunStart} {step : BlockStep} {limits : BlockLimits} {spent : ChainSpend}
  {epochs startEpoch blocks count least scale : Nat}

/-- **On a chain, slots from Fulu keep the room, and Gloas starts with that of its first block.** -/
theorem ChainHolds.fuluRoom_advanceSlotsAcross {last : Fork}
    {forked next : ForkedBeaconState Preset.mainnet}
    (scheduled : config.RescheduledFrom Config.mainnet)
    (numbers : ScenarioNumbers start step limits budget epochs startEpoch least scale last)
    -- The chain spent no more than its allowance.
    (spentLe : spent ≤ step.allowance)
    (holds : ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch blocks
      forked.state)
    -- The bound on the builders covers every validator and pending deposit of the chain.
    (load : start.load + 2 * step.allowance.load ≤ builders)
    -- The slots end within the epochs of the chain.
    (within : (forked.state.slot.toNat + count) / Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤
      startEpoch + epochs)
    -- The epoch ends on the way meet the floors and the limits of the chain.
    (ends : ScenarioEndsAboveFloor config least checks forked count)
    (room : FuluRoom index forked)
    -- The slots, with the upgrades on the way, take `forked` to `next`.
    (computed : advanceSlotsAcross config checks count forked = .ok next) :
    -- Then `next` keeps the Fulu room, or has the Gloas room with builders within the budget.
    RoomFromFulu builders index budget next := by
  have member : MainnetMember config := scheduled
  have conditions := (numbers.conditionsAt member).spend spentLe
  have opened := ends.epochsOpen member numbers spentLe holds within
  have signers : SignersOrStakeAtEnds config checks budget
      (Preset.mainnet.epochIssuanceBeforeAltair budget + (step.spend spent).epochOrbit) forked
      count := by
    have raised := ends.signers numbers
    exact raised
  have stepWithin : ∀ steps ≤ count, (forked.state.slot.toNat + steps) /
      Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs := fun steps le =>
    (Nat.div_le_div_right (by omega)).trans within
  have along : ∀ steps ≤ count, ∀ reached,
      advanceSlotsAcross config checks steps forked = .ok reached →
        ChainHolds config (start.spend spent) (step.spend spent) budget startEpoch blocks
          reached.state := fun steps le reached reachedOk =>
    ChainHolds.of_advanceSlotsAcross_stake conditions (Nat.le_refl _) steps holds
      (stepWithin steps le) (fun i lt => signers i (by omega))
      (fun i lt s so b c rd pq => (opened i (by omega) s so b c rd pq).supplyOpen)
      (fun _ => member.delays) (by intro _; decide) (fun _ _ => by decide) reachedOk
  refine room.advanceSlotsAcross paymentQuorumPositive_presets.1 count
    (fun steps lt reached reachedOk advanced advancedOk => ?_)
    (fun steps le reached reachedOk => ?_) computed
  · have slot := advanceSlotsAcross_slot steps reachedOk
    have nextWithin : (reached.state.slot.toNat + 1) /
        Preset.mainnet.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs := by
      rw [slot, Nat.add_assoc]
      exact stepWithin (steps + 1) lt
    -- The facts of the chain hold after the slot, before the upgrades that are due.
    have advancedHolds := (ChainHolds.of_advanceSlot conditions (Nat.le_refl _)
      (along steps (Nat.le_of_lt lt) reached reachedOk) nextWithin
      (signers steps lt reached reachedOk)
      (fun boundary cached cachedOk pq =>
        .inr ((opened steps lt reached reachedOk boundary cached cachedOk pq).supplyOpen))
      (fun _ _ => by decide) advancedOk).1
    have time : (getCurrentEpoch advanced).toNat ≤ startEpoch + epochs := by
      rwa [getCurrentEpoch_toNat, advanceSlot_slot advancedOk]
    have run := advancedHolds.run conditions time
    refine ⟨fun electra => ?_, ?_⟩
    · have loaded := advancedHolds.bounded.registryLoad_le
      unfold registryLoad at loaded
      rw [dite_eq_left electra] at loaded
      change _ ≤ start.load + 2 * _ at loaded
      have := spentLe.2
      omega
    · have supply := advancedHolds.bounded.supply
      have funded := run.supply_le_budget
      have paid := Nat.mul_le_mul_right (Preset.mainnet.epochIssuanceBeforeAltair budget)
        (show (getCurrentEpoch advanced).toNat - startEpoch ≤ epochs by omega)
      omega
  · have reachedHolds := along steps le reached reachedOk
    have time : (getCurrentEpoch reached.state).toNat ≤ startEpoch + epochs := by
      rw [getCurrentEpoch_toNat, advanceSlotsAcross_slot steps reachedOk]
      exact stepWithin steps le
    exact reachedHolds.bounded.effective_le (reachedHolds.run conditions time) (by omega)

end Chain

end EthLib.Consensus
