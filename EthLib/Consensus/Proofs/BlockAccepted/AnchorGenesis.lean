module

public import EthLib.Consensus.Proofs.BlockAccepted.ChainBlocks
-- The proofs use the private steps of the queue of partial withdrawals.
import all EthLib.Consensus.Proofs.Transition.BlockAccepted.ChainRoomQueues
-- The proofs use the private frames of that queue across operations.
import all EthLib.Consensus.Proofs.Transition.EffectiveFall
-- The proofs use the private queue of the upgrade to Electra.
import all EthLib.Consensus.Proofs.Transition.PartialsActivated
import EthLib.Consensus.Proofs.Transition.BlockStep
import EthLib.Consensus.Proofs.Transition.PaymentFactsRun
import EthLib.Consensus.Proofs.Transition.ValidatorCaps

/-!
# Proofs: a history from genesis gives the room at the start of a chain

A chain of blocks needs room for the payments, the builders and the queued withdrawals.

Every state that a run from genesis reaches at Fulu or later has the structural part of it.

Only the bounds on its numbers remain as conditions.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork}

/-! ## The queued partial withdrawals along a run -/

/-- A step after which the partial withdrawals that each validator has queued still fit. -/
private def SumsKept (state after : BeaconState preset fork) : Prop :=
  PartialSumsFit state → PartialSumsFit after

/-- A step that keeps the queue of partial withdrawals keeps its sums. -/
private theorem SumsKept.of_same (same : PartialsSame state after) : SumsKept state after :=
  fun held electra index => by
    unfold queuedPartialSum
    rw [same electra]
    exact held electra index

/-- A queue that is a part of an earlier queue, which may be of an earlier fork, still fits. -/
private theorem PartialSumsFit.of_sublist {pre post : Fork} {state : BeaconState preset pre}
    {after : BeaconState preset post} (held : PartialSumsFit state)
    (part : ∀ late : .pectra ≤ post, (after.pendingPartialWithdrawals late).data = #[] ∨
      ∃ electra : .pectra ≤ pre, (after.pendingPartialWithdrawals late).data.toList.Sublist
        (state.pendingPartialWithdrawals electra).data.toList) : PartialSumsFit after := by
  intro late index
  rcases part late with empty | ⟨electra, sub⟩
  · simp only [queuedPartialSum, empty]
    exact preset.MIN_ACTIVATION_BALANCE.toNat_lt
  · exact Nat.lt_of_le_of_lt
      (Nat.add_le_add_left (UpgradeIndicesInside.sum_le_of_sublist (sub.map _)) _)
      (held electra index)

/-- The withdrawals of a block drop the start of the queue. -/
private theorem sumsKept_processBlockExecution {engine : ExecutionEngine preset fork}
    {body : BeaconBlockBody preset fork} {bellatrix : .bellatrix ≤ fork}
    (ok : processBlockExecution config checks engine state body bellatrix = .ok after) :
    SumsKept state after := fun held => held.of_sublist fun electra => .inr ⟨electra, by
  rcases blockExecution_departureQueues electra ok with ⟨-, expected, -, frame⟩ | ⟨-, -, frame⟩
  · have queue := congrArg (·.2.2.2.2.toList) frame
    simp only [departureQueues] at queue
    rw [queue, updatePendingPartialWithdrawals_toList]
    exact List.drop_sublist _ _
  · have queue := congrArg (·.2.2.2.2.toList) frame
    simp only [departureQueues] at queue
    rw [queue]⟩

/-- From Electra to Fulu, the requests of a block keep the sums of the queue. -/
private theorem sumsKept_processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : processExecutionRequests config state body electra = .ok after) :
    SumsKept state after := by
  simp only [processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨deposited, deposits, withdrawn, withdrawals, consolidations⟩ := ok
  intro held
  have first := SumsKept.of_same (PartialsSame.foldlM (fun _ _ _ called =>
    .of_frame fun e => depositRequest_departureQueues e called) deposits) held
  have second := foldlM_ok_invariant PartialSumsFit
    (fun _ _ _ kept called => kept.processWithdrawalRequest called) first withdrawals
  exact SumsKept.of_same (PartialsSame.foldlM
    (fun _ _ _ called => consolidationRequest_partialsSame called) consolidations) second

/-- Each operation of a block keeps the sums of the queue. -/
private theorem sumsKeptLaws : BlockOperationLaws config checks (@SumsKept preset fork) where
  refl _ := id
  trans one two := two ∘ one
  proposerSlashing ok := .of_same (proposerSlashing_partialsSame ok)
  attesterSlashing ok := .of_same (attesterSlashing_partialsSame ok)
  attestation ok := .of_same (.of_frame fun e => attestation_departureQueues e ok)
  deposit ok := .of_same (.of_frame fun e => deposit_departureQueues e ok)
  initiateValidatorExit ok := .of_same (partialsSame_initiateValidatorExit ok)
  setValidatorAt _ set _ _ := .of_same (by
    obtain ⟨_, rfl⟩ := setValidatorAt_ok set
    exact fun _ => rfl)
  executionRequests := sumsKept_processExecutionRequests

/-- A block of any fork keeps the sums of the queue. -/
private theorem sumsKept_processBlock {engine : ExecutionEngine preset fork}
    {block : BeaconBlock preset fork}
    (ok : processBlock config checks engine state block = .ok after) : SumsKept state after :=
  sumsKeptLaws.processBlock
    (fun started => BlockInputLaws.walk
      { refl := fun _ => id
        trans := fun one two => two ∘ one
        parentPayload := fun ok held => held.processParentExecutionPayload ok
        header := fun ok => .of_same (by
          obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
          exact fun _ => rfl)
        execution := sumsKept_processBlockExecution
        randao := fun ok => .of_same (by
          obtain ⟨_, rfl⟩ := processRandao_eq ok
          exact fun _ => rfl)
        eth1 := fun ok => .of_same (by
          obtain ⟨-, -, rest⟩ := processEth1Data_eq ok
          exact fun _ => by rw [← rest]) }
      started)
    (fun ok => .of_same (by
      obtain ⟨_, rfl⟩ := processSyncAggregate_eq ok
      exact fun _ => rfl)) ok

/-- Each upgrade keeps the sums of the queue.

The upgrade to Electra starts an empty queue, and that to Izar can remove entries. -/
private theorem partialSumsFit_upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (ok : upgradeNext config checks pre = .ok post) (held : PartialSumsFit pre.state) :
    PartialSumsFit post.val.state := by
  refine held.of_sublist ?_
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, -, rfl⟩ := ok
    exact fun late => ((by decide : ¬ Fork.pectra ≤ .altair) late).elim
  · subst ok
    exact fun late => ((by decide : ¬ Fork.pectra ≤ .bellatrix) late).elim
  · subst ok
    exact fun late => ((by decide : ¬ Fork.pectra ≤ .shapella) late).elim
  · subst ok
    exact fun late => ((by decide : ¬ Fork.pectra ≤ .dencun) late).elim
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact fun _ => .inl (PartialLedger.upgradeToElectra_partials upgraded)
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨lookahead, -, final⟩ := bind_ok_iff.mp upgraded
    cases final
    exact fun _ => .inr ⟨(by decide : Fork.pectra ≤ .pectra), by simp [carryFields, carryList]⟩
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain ⟨root, _, _, _, rfl, -⟩ := upgradeToGloas_steps upgraded
    have carried := (upgradeGloasFields_lists (config := config) state root).2.2.2.1
    exact fun _ => .inr ⟨(by decide : Fork.pectra ≤ .fusaka), by simp [carried]⟩
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    have carried := (upgradeHezeFields_lists (config := config) state).2.2.2.2.2.2.1
    exact fun _ => .inr ⟨(by decide : Fork.pectra ≤ .glamsterdam), by simp [carried]⟩
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact fun _ => .inr ⟨(by decide : Fork.pectra ≤ .hegota), (upgradeToIzar1880_queues upgraded).1⟩

/-- **In every state that a run from genesis reaches, the queued partial withdrawals fit.**

Genesis has no queue, and a request queues at most the balance above the least one to activate. -/
theorem Run.partialSumsFit {g x : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (run : Run config checks g x) : PartialSumsFit x.state := by
  induction run with
  | nil =>
    intro electra
    rw [genesis.phase0] at electra
    exact absurd electra (by decide)
  | @snoc middle _ _ step ih =>
    cases step with
    | slot ok =>
      obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
      refine processUpgrades_induction (property := fun s => PartialSumsFit s.state)
        (fun held ok => partialSumsFit_upgradeNext ok held) ?_ upgrades
      by_cases altair : .altair ≤ middle.fork
      · exact SumsKept.of_same (partialsSame_advanceSlot altair slotOk) ih
      · exact fun electra => absurd (Nat.le_trans (by decide) electra) altair
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact sumsKept_processBlock blockRun.processedOk ih

/-! ## The start of a chain -/

/-- **A state that a run from genesis reaches at Fulu or later can start a chain of blocks.**

The history gives every structural fact, and the conditions bound numbers only. -/
theorem AnchorRoom.of_genesis {builders index ether budget : Nat}
    {g forked : ForkedBeaconState Preset.mainnet}
    -- The state `g` is a genesis state.
    (genesis : Genesis config checks g)
    -- A run of steps leads from `g` to the state `forked`.
    (run : Run config checks g forked)
    -- The state `forked` is from Fulu on.
    (fulu : .fusaka ≤ forked.fork)
    -- Each registry holds at most `2^40` entries.
    (validatorsFit : forked.state.validators.data.size ≤ 2 ^ 40) (buildersFit : builders ≤ 2 ^ 40)
    -- The builders are at most `builders`, and hold at most `ether` Gwei.
    (counted : ∀ gloas : .glamsterdam ≤ forked.fork,
      (forked.state.builders gloas).data.size ≤ builders)
    -- From Gloas the builder balances sum to at most `ether`.
    (held : ∀ gloas : .glamsterdam ≤ forked.fork, builderBalanceSum forked.state gloas ≤ ether)
    -- The next withdrawal index is at most `index`.
    (indexed : ∀ capella : .shapella ≤ forked.fork,
      (forked.state.nextWithdrawalIndex capella).toNat ≤ index)
    -- The budget bounds the weight that each pending payment can reach.
    (weights : .glamsterdam ≤ forked.fork → WeightsWithin budget forked) :
    -- The state has room to start a chain of blocks within these bounds.
    AnchorRoom builders index ether budget forked where
  pending := by
    have sums := run.partialSumsFit genesis
    have keys := run.syncKeysInside fun during =>
      absurd during.1 (by rw [genesis.phase0]; decide)
    have votes := run.eth1VotesWithin genesis
    by_cases gloas : .glamsterdam ≤ forked.fork
    · exact .inr
        { payments :=
            { gloas
              facts := run.paymentFacts paymentQuorumPositive_presets.1 (by decide) genesis
                (fun _ => validatorsFit) (fun gloas => (counted gloas).trans buildersFit) gloas
              builders := counted gloas }
          queues := { gloas, sums, index := indexed _ }
          weights := weights gloas
          committees := fun _ => run.ptcMembersInside fun during =>
            absurd during (by rw [genesis.phase0]; decide)
          keys, votes }
    · -- A run from genesis is only at consensus forks, and Fulu is the last one before Gloas.
      have consensus := run.consensus (by rw [genesis.phase0]; rfl)
      have only : forked.fork = .fusaka := by
        revert fulu gloas consensus
        generalize forked.fork = fork
        cases fork <;> decide
      exact .inl { fulu := only, sums, indexed, keys, votes }
  ether := held
  stored := run.effectiveBalance_le_maxEffectiveBalance genesis .mainnet

end EthLib.Consensus
