module

public import EthLib.Consensus.Proofs.Transition.EffectiveRise
public import EthLib.Consensus.Proofs.Transition.IneligibleRewardsPq
public import EthLib.Consensus.Proofs.Transition.RegistryKept
public import EthLib.Consensus.Proofs.Transition.BalanceNotRaised
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinDriftBound.Band
public import EthLib.Consensus.Proofs.Transition.SetsKeptEpoch
public import EthLib.Consensus.Proofs.Transition.BlockCreditBound
public import EthLib.Consensus.Proofs.Transition.LookaheadActive
public import EthLib.Consensus.Proofs.Transition.PayloadInputs
import EthLib.Consensus.Proofs.Transition.Totality.EffectiveBalances

/-!
# A queued consolidation source gains only what other sources move into it

From PQ a validator that has exited, is not eligible and is not yet withdrawable earns nothing.

Its deposits wait, and its rewards are zero, so an epoch credits it only consolidation transfers.

It does not propose, so a block credits it nothing.

`pinConsolidationInflow` (pq-orbit-swarm task 349) charges what such sources can move.

This file proves the credit facts that its conservation over the due sources reads.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- The balance at a position, read with `0` for a missing one, is not raised. -/
private theorem actual_le_of_notRaised {s t : BeaconState preset fork} {i : ℕ}
    (kept : BalanceNotRaised i s t) :
    actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i := by
  unfold actualBalanceAt
  cases read : t.balances.data[i]? with
  | none => simp
  | some later =>
    obtain ⟨earlier, found, le⟩ := kept later read
    simp only [found, Option.map_some, Option.getD_some]
    exact UInt64.le_iff_toNat_le.mp le

/-- From PQ, an epoch credits an exited, ineligible validator only consolidation transfers.

The validator is not yet withdrawable, so its pending deposits wait.

It is not eligible, so the rewards leave its balance alone.

Each transfer into it is at most the effective balance of a due, unslashed source.

That is read at the state `d` that the consolidations pass reads.

It has the epoch input's slot and queue, and it keeps the input's registry facts. -/
theorem processEpoch_exitedBalance_le (pq : .pq ≤ fork) {c t : BeaconState preset fork}
    (ok : processEpoch config checks c = .ok t) (indexable : c.RegistryIndexable)
    {i : ℕ} {v : Validator} (found : c.validators.data[i]? = some v)
    (ineligible : eligibleAtPosition c v i = false)
    (exited : v.exitEpoch ≠ FAR_FUTURE_EPOCH)
    (held : (getCurrentEpoch c).toNat < v.withdrawableEpoch.toNat) :
    ∃ d : BeaconState preset fork, d.slot = c.slot ∧
      d.pendingConsolidations = c.pendingConsolidations ∧ RegistryKept c d ∧
      actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, c⟩ i +
        (((c.pendingConsolidations (Nat.le_trans (by decide) pq)).data.toList).map fun cons =>
          if cons.targetIndex.toNat = i then consolidationGain d (getCurrentEpoch c + 1) cons
          else 0).sum := by
  have electra : .pectra ≤ fork := Nat.le_trans (by decide) pq
  -- Justification and the inactivity scores keep the registry, the balances and the slot.
  obtain ⟨a, b, head, rewOk, tail⟩ := processEpoch_cut .rewards ok
  have headKept : a.validators = c.validators ∧ a.balances = c.balances ∧ a.slot = c.slot ∧
      SetsKept c a := by
    refine head.transport
      (R := fun x y : BeaconState preset fork =>
        y.validators = x.validators ∧ y.balances = x.balances ∧ y.slot = x.slot ∧ SetsKept x y)
      (fun x => ⟨rfl, rfl, rfl, .refl x⟩)
      (fun one two => ⟨two.1.trans one.1, two.2.1.trans one.2.1, two.2.2.1.trans one.2.2.1,
        one.2.2.2.trans two.2.2.2⟩) ?_
    intro k member x y step
    have edge := EpochStage.action_cases.mp step
    have records := edge.records (by revert member; cases k <;> decide)
    exact ⟨records.1, records.2.1, records.2.2.2.2,
      setsKept_epochStage (by revert member; cases k <;> decide) step⟩
  -- The rewards leave the ineligible balance alone.
  have rewEdge : processRewardsAndPenalties config a = .ok b := by
    simpa [EpochStage.action] using rewOk
  have inside : i < a.validators.data.size := by
    rw [headKept.1]; exact (Array.getElem?_eq_some_iff.mp found).1
  have aAt : a.validators.data[i] = v := by
    have := (Array.getElem?_eq_some_iff.mp found).2
    simp only [headKept.1]; exact this
  have rewardsKept : ∀ bal, a.balances.data[i]? = some bal → b.balances.data[i]? = some bal := by
    intro bal read
    refine processRewardsAndPenalties_balance_of_ineligible_pq pq
      (by unfold BeaconState.RegistryIndexable; rw [headKept.1]; exact indexable) rewEdge inside
      ?_ read
    rw [aAt]
    have prev : getPreviousEpoch a = getPreviousEpoch c := by
      simp only [getPreviousEpoch, getCurrentEpoch, headKept.2.2]
    have sets : ∀ e, getAttestingSet a pq e = getAttestingSet c pq e :=
      fun e => headKept.2.2.2.getAttestingSet_eq pq e
    simpa only [eligibleAtPosition, getActiveValidatorIndices, headKept.1, prev, sets]
      using ineligible
  have bFrame := processRewardsAndPenalties_frame rewEdge
  have bValidators : b.validators = a.validators := by rw [bFrame]
  have bSlot : b.slot = a.slot := by rw [bFrame]
  have bQueue : SamePendingQueue a b := (EpochStage.action_cases.mp rewOk).samePendingQueue nofun
  have bKept : RegistryKept c b :=
    (RegistryKept.of_data (congrArg (·.data) headKept.1)).trans
      (EpochStage.action_cases.mp rewOk).registryKept
  -- The registry updates, the slashings and the eth1 reset raise no balance.
  obtain ⟨r, d, between, depOk, tail2⟩ :=
    EpochTrace.cut_after (first := .rewards) (last := .pendingDeposits) (by decide) tail
  have rKept : BalanceNotRaised i b r ∧ RegistryKept b r ∧ r.slot = b.slot ∧
      SamePendingQueue b r := by
    refine between.transport
      (R := fun x y : BeaconState preset fork =>
        BalanceNotRaised i x y ∧ RegistryKept x y ∧ y.slot = x.slot ∧ SamePendingQueue x y)
      (fun x => ⟨.refl i x, .of_data rfl, rfl, rfl⟩)
      (fun one two => ⟨one.1.trans two.1, one.2.1.trans two.2.1, two.2.2.1.trans one.2.2.1,
        (two.2.2.2 : _ = _).trans one.2.2.2⟩) ?_
    intro k member x y step
    have edge := EpochStage.action_cases.mp step
    refine ⟨?_, edge.registryKept, edge.slot_eq,
      edge.samePendingQueue (by revert member; cases k <;> decide)⟩
    cases k
    case registry =>
      exact .of_balances (processRegistryUpdates_balances (by simpa [EpochStage.Edge] using edge)) i
    case slashings =>
      exact balanceNotRaised_processSlashings (by simpa [EpochStage.Edge] using edge) i
    case eth1Reset =>
      exact .of_balances (edge.balances_eq ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩) i
    all_goals exact absurd member (by decide)
  have rEpoch : getCurrentEpoch r = getCurrentEpoch c := by
    simp only [getCurrentEpoch, rKept.2.2.1, bSlot, headKept.2.2.1]
  -- The pending deposits wait for the exited validator.
  have depEdge : processPendingDeposits config checks r electra = .ok d := by
    simpa [EpochStage.action, electra, processPendingDepositsAtFork] using depOk
  have crKept := bKept.trans rKept.2.1
  obtain ⟨w, wFound, life⟩ := crKept.life.validators i v found
  have wExit : w.exitEpoch = v.exitEpoch := life.exitEpoch exited
  have wHeld := (crKept.withdrawable i v w found wFound exited).1
  have dBalance : d.balances.data[i]? = r.balances.data[i]? :=
    PinDrift.Internal.processPendingDeposits_exited_balance depEdge wFound
      (by
        rw [wExit]
        have : v.exitEpoch.toNat ≠ 2 ^ 64 - 1 := fun h => exited (UInt64.toNat_inj.mp h)
        have := v.exitEpoch.toNat_lt
        omega)
      (by rw [rEpoch]; exact Nat.lt_of_lt_of_le held (UInt64.le_iff_toNat_le.mp wHeld))
  have depEdge' := EpochStage.action_cases.mp depOk
  have dKept : RegistryKept c d := crKept.trans depEdge'.registryKept
  have dSlot : d.slot = c.slot := by rw [depEdge'.slot_eq, rKept.2.2.1, bSlot, headKept.2.2.1]
  have dQueue : d.pendingConsolidations = c.pendingConsolidations := by
    have q1 : SamePendingQueue r d := depEdge'.samePendingQueue nofun
    have q2 : SamePendingQueue c a := by
      unfold SamePendingQueue
      exact head.transport (R := SamePendingQueue) (fun _ => rfl)
        (fun one two => (two : _ = _).trans one) (fun k member _ _ step =>
          (EpochStage.action_cases.mp step).samePendingQueue (by revert member; cases k <;> decide))
    exact (q1 : _ = _).trans ((rKept.2.2.2 : _ = _).trans ((bQueue : _ = _).trans q2))
  -- The consolidations credit at most the due sources' effective balances.
  obtain ⟨d', n, between2, consOk, tail3⟩ :=
    EpochTrace.cut_after (first := .pendingDeposits) (last := .pendingConsolidations) (by decide)
      tail2
  have dd : d' = d := by
    have empty : EpochStage.stagesBetween .pendingDeposits .pendingConsolidations = [] := by decide
    rw [empty] at between2
    cases between2; rfl
  subst dd
  have consEdge : processPendingConsolidations d' electra = .ok n := by
    simpa [EpochStage.action, electra] using consOk
  obtain ⟨result, passed, nBalances, -⟩ := processPendingConsolidations_pass consEdge
  have gain := (passConsolidations_gain passed).2 i
  -- The later stages keep the balances.
  have tBalances : t.balances = n.balances := by
    refine tail3.transport (R := fun x y : BeaconState preset fork => y.balances = x.balances)
      (fun _ => rfl) (fun one two => two.trans one) ?_
    intro k member x y step
    have edge := EpochStage.action_cases.mp step
    cases k
    case effectiveBalances =>
      exact processEffectiveBalanceUpdates_balances (by simpa [EpochStage.Edge] using edge)
    all_goals first
      | exact absurd member (by decide)
      | exact edge.balances_eq ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩
  refine ⟨d', dSlot, dQueue, dKept, ?_⟩
  have dEpoch : getCurrentEpoch d' = getCurrentEpoch c := by simp only [getCurrentEpoch, dSlot]
  have tn : actualBalanceAt ⟨fork, t⟩ i = actualBalanceAt ⟨fork, result.1⟩ i := by
    simp only [actualBalanceAt, tBalances, nBalances]
  have dr : actualBalanceAt ⟨fork, d'⟩ i = actualBalanceAt ⟨fork, r⟩ i := by
    simp only [actualBalanceAt, dBalance]
  have rb := actual_le_of_notRaised rKept.1
  have ba : actualBalanceAt ⟨fork, b⟩ i = actualBalanceAt ⟨fork, a⟩ i := by
    unfold actualBalanceAt
    cases read : a.balances.data[i]? with
    | none =>
      have none : b.balances.data[i]? = none := by
        by_cases genesis : getCurrentEpoch a = GENESIS_EPOCH
        · obtain rfl := Except.ok.inj
            ((processRewardsAndPenalties_genesis config genesis).symm.trans rewEdge)
          exact read
        · obtain ⟨_, _, _, _, _, _, _, applied⟩ :=
            processRewardsAndPenalties_balances_of_altair (Nat.le_trans (by decide) pq) genesis
              rewEdge
          rw [(applied i).1 inside, read]; rfl
      simp [none]
    | some bal => simp [rewardsKept bal read]
  have ac : actualBalanceAt ⟨fork, a⟩ i = actualBalanceAt ⟨fork, c⟩ i := by
    simp only [actualBalanceAt, headKept.2.1]
  rw [tn]
  refine gain.trans ?_
  rw [dr, dEpoch, dQueue]
  omega

/-! ## Blocks -/

/-- A block's header names the proposer that its input state reads, from Gloas on. -/
private theorem processBlock_proposer (gloas : .glamsterdam ≤ fork)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork} (ok : processBlock config checks engine s block = .ok t) :
    getBeaconProposerIndex s = .ok block.proposerIndex := by
  obtain ⟨parented, headed, -, -, -, parentOk, headedOk, -⟩ := processBlock_steps gloas ok
  have kept := payloadInputs_processParentExecutionPayload parentOk
  have read : getBeaconProposerIndex parented = .ok block.proposerIndex := by
    simp only [processBlockHeader, bind_ok_iff, ensure_ok_iff, liftAccessor_ok] at headedOk
    obtain ⟨_, _, _, _, proposer, proposerOk, _, same, -⟩ := headedOk
    rw [proposerOk, same]
  have fulu : .fusaka ≤ fork := Nat.le_trans (by decide) gloas
  have slotEq : parented.slot = s.slot := kept.slot
  have lookEq : parented.proposerLookahead = s.proposerLookahead := kept.proposerLookahead
  rw [← read]
  unfold getBeaconProposerIndex
  simp only [fulu, ↓reduceDIte, slotEq, lookEq]

/-- From PQ, a block raises no balance of a validator that is not active in the block's epoch.

A block raises a balance only at its proposer (`processBlock_balance_rise_le`).

Its proposer is the one the input state reads, and that one is active (`proposer_active`). -/
theorem processBlock_inactive_balance (pq : .pq ≤ fork)
    (apart : preset.MIN_SEED_LOOKAHEAD.toNat + 2 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (lookahead : preset.MIN_SEED_LOOKAHEAD.toNat + 1 ≤ preset.MAX_SEED_LOOKAHEAD.toNat)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork} (sets : AttestingSetsWellFormed s) (matched : BalancesMatch s)
    (active : LookaheadActive s) (ok : processBlock config checks engine s block = .ok t)
    {i : ℕ} (inactive : isActiveAt s (getCurrentEpoch s) i = false) :
    actualBalanceAt ⟨fork, t⟩ i ≤ actualBalanceAt ⟨fork, s⟩ i := by
  obtain ⟨credit, -, rise⟩ := processBlock_balance_rise_le pq apart lookahead sets matched ok
  have bound := rise i
  have proposerActive := active.proposer_active
    (processBlock_proposer (Nat.le_trans (by decide) pq) ok)
  have other : i ≠ block.proposerIndex.toNat := by
    intro same
    rw [← same, inactive] at proposerActive
    exact Bool.false_ne_true proposerActive
  simpa [other] using bound

end EthLib.Consensus.Models.Network
