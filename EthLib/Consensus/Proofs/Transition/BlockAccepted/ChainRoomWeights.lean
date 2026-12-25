module

public import EthLib.Consensus.Proofs.Transition.AttestationAccepted
public import EthLib.Consensus.Proofs.Transition.BuilderDebtBlock
-- The proofs use the private reads of the pending payments across a block and an upgrade.
import all EthLib.Consensus.Proofs.Transition.PaymentReleaseInvariants
-- The proofs use the private frame of the registry and the flags up to the attestations.
import all EthLib.Consensus.Proofs.Transition.Totality.SupplyBlock
import EthLib.Consensus.Proofs.Transition.RunAttestingSets
import EthLib.Consensus.Proofs.Transition.SetsKeptBlock

/-!
# Proofs: the weight of the builder payments along a chain

From Gloas, an attestation adds the balance of its new voters to the weight of a payment.

Within an epoch, that weight and the balances of the validators with no flag never sum higher.

The end of an epoch moves the payments of its slots to the previous epoch, and resets the flags.

So a budget on the effective balances bounds the weight of every payment along a chain.

[EIP-7732] adds the payments and their weight.

[EIP-7732]: https://github.com/ethereum/EIPs/blob/edba685d7f9a99910c0b5bb5d8c99ffd58e9f56d/EIPS/eip-7732.md#beacon-chain-changes
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}
  {state after : BeaconState preset fork} {budget : Nat}

/-- The most weight that a payment can reach in the epoch of the state.

It is the weight now, plus the effective balances of the validators that may still weigh it. -/
def paymentReach (state : BeaconState preset fork) (gloas : .glamsterdam ≤ fork)
    (position : Nat) : Nat :=
  (paymentAt state gloas position).weight.toNat +
    unflaggedBalance state (recentParticipation state (Nat.le_trans (by decide) gloas)
      (decide (preset.SLOTS_PER_EPOCH.toNat ≤ position)))

/-! ## A block -/

/-- A step that raises the reach of no payment. -/
private def ReachFalls (state after : BeaconState preset fork) : Prop :=
  ∀ (gloas : .glamsterdam ≤ fork) (position : Nat), position < 2 * preset.SLOTS_PER_EPOCH.toNat →
    paymentReach after gloas position ≤ paymentReach state gloas position

private theorem ReachFalls.refl (state : BeaconState preset fork) : ReachFalls state state :=
  fun _ _ _ => Nat.le_refl _

private theorem ReachFalls.trans {first second third : BeaconState preset fork}
    (one : ReachFalls first second) (two : ReachFalls second third) : ReachFalls first third :=
  fun gloas position inside =>
    (two gloas position inside).trans (one gloas position inside)

/-- A step that keeps the registry and the flags, and adds no weight, raises no reach. -/
private theorem ReachFalls.of_weight
    (steady : EffectiveKept state after ∧
      after.validators.data.size = state.validators.data.size)
    (flags : ParticipationKept state after)
    (falls : ∀ (gloas : .glamsterdam ≤ fork) position,
      (paymentAt after gloas position).weight.toNat ≤
        (paymentAt state gloas position).weight.toNat) : ReachFalls state after := by
  intro gloas position _
  have recent : ∀ current, recentParticipation after (Nat.le_trans (by decide) gloas) current =
      recentParticipation state (Nat.le_trans (by decide) gloas) current := fun current => by
    cases current <;> simp only [recentParticipation, flags.1, flags.2]
  have unflagged : ∀ participation, unflaggedBalance after participation =
      unflaggedBalance state participation := fun participation => by
    unfold unflaggedBalance
    rw [steady.2]
    refine congrArg List.sum (List.map_congr_left fun j member => ?_)
    have kept := steady.1 j (List.mem_range.mp member)
    simp only [effectiveAt] at kept
    rw [kept]
  unfold paymentReach
  rw [recent, unflagged]
  exact Nat.add_le_add_right (falls gloas position) _

/-- **From Gloas, a block raises the reach of no payment.**

The parent payload and the slashings can empty a payment, and the bid records one of no weight.

An attestation moves the balances of its new voters from the unflagged balances to the weight. -/
theorem processBlock_paymentReach_le (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Twice the slots of an epoch fit in 64 bits.
    (fits : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    -- The members of each attesting set are in the registry.
    (inRange : AttestingSetsInRange state)
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after)
    -- The fork is Gloas or later, and `position` is a payment.
    (gloas : .glamsterdam ≤ fork) {position : Nat}
    -- The position is within the two epochs of payments.
    (inside : position < 2 * preset.SLOTS_PER_EPOCH.toNat) :
    -- The reach of that payment after the block is at most its reach before.
    paymentReach after gloas position ≤ paymentReach state gloas position := by
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput computed
  unfold processOperations at operated
  rw [dite_eq_left gloas] at operated
  obtain ⟨run, rfl⟩ := processOperationsGloas_steps operated
  rw [run.result_eq_changed] at synced
  -- The weight of each payment falls up to the attestations.
  let Falls (s t : BeaconState preset fork) : Prop :=
    ∀ (gloas : .glamsterdam ≤ fork) (position : Nat),
      (paymentAt t gloas position).weight.toNat ≤ (paymentAt s gloas position).weight.toNat
  have refl : ∀ s, Falls s s := fun _ _ _ => Nat.le_refl _
  have trans : ∀ {s t u}, Falls s t → Falls t u → Falls s u :=
    fun one two gloas position => (two gloas position).trans (one gloas position)
  have same : ∀ {s t : BeaconState preset fork},
      t.builderPendingPayments = s.builderPendingPayments → Falls s t :=
    fun kept _ _ => Nat.le_of_eq (by simp only [paymentAt, kept])
  have emptied : ∀ {before now : BuilderPendingPayment}, now = before ∨ now = .empty →
      now.weight.toNat ≤ before.weight.toNat := by
    rintro _ _ (rfl | rfl)
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  have headFalls : Falls state input := started.step_of Falls refl trans
    (fun _ paid _ position => emptied (paymentAt_processParentExecutionPayload paid position))
    (fun headed => by
      obtain ⟨_, _, rfl⟩ := processBlockHeader_eq headed
      exact refl _)
    (fun _ executed => by
      simp only [processBlockExecution, gloas, ↓reduceDIte] at executed
      obtain ⟨withdrawn, withdrawnOk, biddedOk⟩ := bind_ok_iff.mp executed
      refine trans (same (processWithdrawals_payments gloas withdrawnOk)) fun _ position => ?_
      rcases paymentAt_processExecutionPayloadBid biddedOk position with same | ⟨-, zero⟩
      · exact Nat.le_of_eq (by rw [same])
      · rw [zero]
        exact Nat.zero_le _)
    (fun revealed => by
      obtain ⟨_, rfl⟩ := processRandao_eq revealed
      exact refl _)
    (fun _ voted => by
      obtain ⟨_, _, kept⟩ := processEth1Data_eq voted
      exact same (congrArg (·.builderPendingPayments) kept))
  have slash : ∀ {s t : BeaconState preset fork} {index}
      (_ : slashValidator config s index = .ok t), Falls s t :=
    fun ok _ position => emptied (paymentAt_slashValidator ok position)
  have proposed : Falls input run.proposerSlashed := foldlM_ok_rel Falls refl trans
    (fun _ _ _ ok => slash (slashValidator_of_processProposerSlashing ok)) run.proposerSlashedOk
  have slashed : Falls run.proposerSlashed run.attesterSlashed := foldlM_ok_rel Falls refl trans
    (fun _ _ _ ok => foldlM_slashIfSlashable_rel Falls refl trans (fun _ _ ok => slash ok)
      (foldlM_slashIfSlashable_of_processAttesterSlashing ok)) run.attesterSlashedOk
  obtain ⟨steady, flags, -, sets, -⟩ :=
    attestationsStart_same started run.proposerSlashedOk run.attesterSlashedOk
  have head : ReachFalls state run.attesterSlashed :=
    .of_weight steady flags (trans headFalls (trans proposed slashed))
  -- Each attestation raises no reach, and keeps the attesting sets that the next one reads.
  have attested : ReachFalls run.attesterSlashed run.attested :=
    (foldlM_ok_invariant (fun s => ReachFalls run.attesterSlashed s ∧ AttestingSetsInRange s)
      (fun s _ t ⟨held, ranged⟩ ok => ⟨held.trans fun gloas position inside => by
          have step := processAttestation_paymentWeight_add_unflagged_le positive fits ok ranged
            gloas position inside
          unfold paymentReach
          rwa [paymentAt_of_lt inside, paymentAt_of_lt inside],
        ranged.of_kept (setsKept_processAttestation ok)
          (Nat.le_of_eq (by rw [(processAttestation_registry ok).1]))⟩)
      ⟨.refl _, inRange.of_kept sets (Nat.le_of_eq steady.2.symm)⟩ run.attestedOk).1
  -- The exits and the changes of credentials keep the balances, the flags and the payments.
  have exited : ReachFalls run.attested run.exited := foldlM_ok_rel ReachFalls .refl .trans
    (fun _ _ _ ok => .of_weight
      ⟨effectiveKept_voluntaryExit ok, (sameSizes_processVoluntaryExit ok).1⟩
      (fixed_voluntaryExit ok).flags
      (same (builderFrame_initiateValidatorExit
        (processVoluntaryExit_initiates ok)).payments)) run.exitedOk
  have changed : ReachFalls run.exited run.changed := foldlM_ok_rel ReachFalls .refl .trans
    (fun _ _ _ ok => .of_weight
      ⟨effectiveKept_blsChange ok, (sameSizes_processBlsToExecutionChange ok).1⟩
      (fixed_blsChange ok).flags
      (same (by
        obtain ⟨changing, rfl⟩ := processBlsToExecutionChange_ok ok
        obtain ⟨_, written⟩ := setValidator_ok changing.nextOk
        exact congrArg (·.builderPendingPayments) written))) run.changedOk
  have final : ReachFalls run.changed after := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact .of_weight ⟨effectiveKept_data rfl, rfl⟩ ⟨rfl, rfl⟩ (same rfl)
    · cases synced
      exact .refl _
  exact ((((head.trans attested).trans exited).trans changed).trans final) gloas position inside

/-! ## The chain -/

/-- From Gloas, a budget bounds the reach of each payment, and twice the budget in the past half.

A payment of the previous epoch had a reach of one budget when that epoch ended.

The validators that voted for it late add at most one more budget. -/
structure WeightsWithin (budget : Nat) (forked : ForkedBeaconState preset) : Prop where
  /-- The state is at Gloas or later. -/
  gloas : .glamsterdam ≤ forked.fork
  /-- The reach of a payment of the previous epoch is at most twice the budget. -/
  previous : ∀ position < preset.SLOTS_PER_EPOCH.toNat,
    paymentReach forked.state gloas position ≤ 2 * budget
  /-- The reach of a payment of the current epoch is at most the budget. -/
  current : ∀ position, preset.SLOTS_PER_EPOCH.toNat ≤ position →
    position < 2 * preset.SLOTS_PER_EPOCH.toNat →
    paymentReach forked.state gloas position ≤ budget

/-- With twice the budget below `2^64`, the bounds on the reach give the room of each payment. -/
theorem WeightsWithin.paymentRoom {forked : ForkedBeaconState preset}
    (holds : WeightsWithin budget forked) (small : 2 * budget < 2 ^ 64) :
    PaymentRoom forked.state := by
  intro gloas position inside
  rw [← paymentAt_of_lt inside]
  by_cases early : position < preset.SLOTS_PER_EPOCH.toNat
  · exact Nat.lt_of_le_of_lt (holds.previous position early) small
  · exact Nat.lt_of_le_of_lt (holds.current position (Nat.le_of_not_lt early) inside) (by omega)

/-- The payments at the start of an epoch, before any vote of that epoch. -/
private structure Shifted (budget : Nat) (forked : ForkedBeaconState preset) : Prop where
  gloas : .glamsterdam ≤ forked.fork
  previous : ∀ position < preset.SLOTS_PER_EPOCH.toNat,
    (paymentAt forked.state gloas position).weight.toNat ≤ budget
  current : ∀ position, preset.SLOTS_PER_EPOCH.toNat ≤ position →
    (paymentAt forked.state gloas position).weight.toNat = 0

/-- An upgrade at the start of an epoch adds no weight to a payment. -/
private theorem Shifted.upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (holds : Shifted budget pre) (computed : upgradeNext config checks pre = .ok post) :
    Shifted budget post.val := by
  have early := fork_lt_pq_of_upgradeNext computed
  obtain ⟨fork, state⟩ := pre
  obtain ⟨gloas, previous, current⟩ := holds
  dsimp only at gloas previous current early
  cases fork
  case glamsterdam =>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact ⟨(by decide : Fork.glamsterdam ≤ .hegota), previous, current⟩
  case hegota =>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    refine ⟨(by decide : Fork.glamsterdam ≤ .pq), fun position inside => ?_,
      fun position late => ?_⟩
    · rcases paymentAt_upgradeToIzar1880 upgraded position with same | empty
      · exact (Nat.le_of_eq (by rw [same])).trans (previous position inside)
      · exact (Nat.le_of_eq (by rw [empty]; rfl)).trans (Nat.zero_le _)
    · rcases paymentAt_upgradeToIzar1880 upgraded position with same | empty
      · exact (by rw [same] : _ = _).trans (current position late)
      · rw [empty]
        rfl
  all_goals first
    | exact absurd gloas (by decide)
    | exact absurd early (by decide)
    | (exact absurd computed (by simp [Consensus.upgradeNext, throw, throwThe,
        MonadExceptOf.throw]))

/-- At the start of an epoch, a budget on the effective balances bounds the reach. -/
private theorem Shifted.within {forked : ForkedBeaconState preset} (holds : Shifted budget forked)
    (summed : effectiveBalanceSum forked.state ≤ budget) : WeightsWithin budget forked := by
  have unflagged (participation) :
      unflaggedBalance forked.state participation ≤ budget :=
    (unflaggedBalance_le participation).trans summed
  refine ⟨holds.gloas, fun position inside => ?_, fun position late _ => ?_⟩
  · have := holds.previous position inside
    have := unflagged (recentParticipation forked.state (Nat.le_trans (by decide) holds.gloas)
      (decide (preset.SLOTS_PER_EPOCH.toNat ≤ position)))
    unfold paymentReach
    omega
  · have := holds.current position late
    have := unflagged (recentParticipation forked.state (Nat.le_trans (by decide) holds.gloas)
      (decide (preset.SLOTS_PER_EPOCH.toNat ≤ position)))
    unfold paymentReach
    omega

/-- **From Gloas, a slot keeps the bounds on the weight of the payments, with its upgrades.** -/
theorem WeightsWithin.advanceSlotAcross {forked next : ForkedBeaconState preset}
    (holds : WeightsWithin budget forked)
    -- The effective balances after the slot are within the budget.
    (summed : effectiveBalanceSum next.state ≤ budget)
    (computed : advanceSlotAcross config checks forked = .ok next) :
    WeightsWithin budget next := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
  obtain ⟨slot, cached, -, cachedOk, cachedFrame, ⟨inside, advancedEq⟩ |
    ⟨-, pending, paid, -, before, paidOk, tail⟩⟩ :=
      advanceSlot_builderSplit (gloas := holds.gloas) advancedOk
  · -- Inside an epoch no upgrade is due, and the slot keeps the payments and the flags.
    have notDue :
        upgradeDue config (⟨forked.fork, advanced⟩ : ForkedBeaconState preset) = false := by
      simp only [upgradeDue, advancedEq, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
      exact .inl inside
    rw [processUpgrades, notDue] at upgraded
    obtain rfl : (⟨forked.fork, advanced⟩ : ForkedBeaconState preset) = next :=
      Except.ok.inj upgraded
    subst advancedEq
    obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
    exact ⟨holds.gloas, holds.previous, holds.current⟩
  · -- The end of an epoch moves the payments of its slots to the first half.
    obtain ⟨-, -, -, payments⟩ := processBuilderPendingPayments_spec paidOk
    have read (position : Nat) : paymentAt advanced holds.gloas position =
        paymentAt paid holds.gloas position := tail.paymentAt holds.gloas position
    have start : Shifted budget ⟨forked.fork, advanced⟩ := by
      refine ⟨holds.gloas, fun position early => ?_, fun position late => ?_⟩
      · rw [read, paymentAt_shiftPayments_early payments early, before.paymentAt holds.gloas,
          cachedFrame.paymentAt holds.gloas]
        have reached := holds.current (position + preset.SLOTS_PER_EPOCH.toNat) (by omega)
          (by omega)
        unfold paymentReach at reached
        omega
      · rw [read, paymentAt_shiftPayments_late payments late]
        rfl
    exact (processUpgrades_induction (property := Shifted budget) (fun held ok =>
      held.upgradeNext ok) start upgraded).within summed

/-- **From Gloas, a block keeps the bounds on the weight of the payments.** -/
theorem WeightsWithin.processBlock (positive : 0 < preset.SLOTS_PER_EPOCH.toNat)
    -- Twice the slots of an epoch fit in 64 bits.
    (fits : 2 * preset.SLOTS_PER_EPOCH.toNat ≤ 2 ^ 64)
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (holds : WeightsWithin budget ⟨fork, state⟩)
    -- The members of each attesting set are in the registry.
    (inRange : AttestingSetsInRange state)
    -- The block takes `state` to `after`.
    (computed : processBlock config checks engine state block = .ok after) :
    -- The weights of the payments after the block are within the bounds.
    WeightsWithin budget ⟨fork, after⟩ :=
  ⟨holds.gloas,
    fun position early => (processBlock_paymentReach_le positive fits inRange computed holds.gloas
      (by omega)).trans (holds.previous position early),
    fun position late inside => (processBlock_paymentReach_le positive fits inRange computed
      holds.gloas inside).trans (holds.current position late inside)⟩

end EthLib.Consensus
