module

public import EthLib.Consensus.Proofs.Transition.ForkBoundary
public import EthLib.Consensus.Proofs.Transition.Invariants
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
import EthLib.Consensus.Proofs.Transition.UpgradePq

/-!
# Slots keep the withdrawal cursor, from Gloas

The cursor is `nextWithdrawalIndex` with the data of `payloadExpectedWithdrawals`.

Only `process_withdrawals`, a step of a block, writes them (gloas/beacon-chain.md:2120–2122).

The upgrades to Heze and PQ copy both (heze/fork.md:85, 105; pq/fork.md:558, 581).

See these lines at d6491af02.

So a slot keeps the cursor, with its epoch transition and every upgrade due at the slot it reaches.
-/

@[expose] public section

namespace EthLib.Consensus.MassConsolidation.Ranked

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Steps of one fork -/

section Fork

variable {fork : Fork} {s t : BeaconState preset fork}

/-- A step that keeps the index of the next withdrawal and the withdrawals the payload expects. -/
def CursorKept (state after : BeaconState preset fork) : Prop :=
  after.nextWithdrawalIndex = state.nextWithdrawalIndex ∧
    after.payloadExpectedWithdrawals = state.payloadExpectedWithdrawals

theorem CursorKept.refl (state : BeaconState preset fork) : CursorKept state state :=
  ⟨rfl, rfl⟩

theorem CursorKept.trans {u : BeaconState preset fork} (one : CursorKept s u)
    (two : CursorKept u t) : CursorKept s t :=
  ⟨two.1.trans one.1, two.2.trans one.2⟩

theorem cursorKept_setValidatorAt {position : Nat} {validator : Validator}
    (set : s.setValidatorAt position validator = .ok t) : CursorKept s t := by
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set
  exact ⟨rfl, rfl⟩

theorem cursorKept_setValidator {index : ValidatorIndex} {validator : Validator}
    (set : s.setValidator index validator = .ok t) : CursorKept s t :=
  cursorKept_setValidatorAt (by rwa [← setValidator_eq_setValidatorAt])

theorem cursorKept_setBalance {index : ValidatorIndex} {balance : Gwei}
    (set : s.setBalance index balance = .ok t) : CursorKept s t := by
  obtain ⟨_, rfl⟩ := setBalance_ok set
  exact ⟨rfl, rfl⟩

theorem cursorKept_increaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : increaseBalance s index delta = .ok t) : CursorKept s t :=
  let ⟨_, set⟩ := increaseBalance_ok computed
  cursorKept_setBalance set

theorem cursorKept_decreaseBalance {index : ValidatorIndex} {delta : Gwei}
    (computed : decreaseBalance s index delta = .ok t) : CursorKept s t :=
  let ⟨_, set⟩ := decreaseBalance_ok computed
  cursorKept_setBalance set

/-- The start of an exit removes a registration, books the exit queue and writes the validator. -/
theorem cursorKept_initiateValidatorExit {index : ValidatorIndex}
    (computed : initiateValidatorExit config s index = .ok t) : CursorKept s t := by
  obtain ⟨_, _, ⟨_, rfl⟩ | ⟨_, _, _, _, queue, _, set⟩⟩ := initiateValidatorExit_ok computed
  · exact CursorKept.refl _
  refine CursorKept.trans ?_ (cursorKept_setValidator set)
  unfold exitQueue at queue
  split at queue
  · -- The result is a pair, so the equation is taken apart by its components.
    obtain ⟨_, ⟨⟩⟩ := computeExitEpochAndUpdateChurn_steps queue
    exact ⟨rfl, rfl⟩
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at queue
    obtain ⟨_, _, rfl, _⟩ := queue
    exact ⟨rfl, rfl⟩

theorem cursorKept_addValidatorToRegistry {pubkey : Cryptography.Bls.BLSPubkey}
    {withdrawalCredentials : Bytes32} {amount : Gwei} {xmssPubkey vrfRoot : Vector UInt8 36}
    (computed : addValidatorToRegistry s pubkey withdrawalCredentials amount xmssPubkey vrfRoot =
      .ok t) :
    CursorKept s t := by
  unfold addValidatorToRegistry at computed
  split at computed
  · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := computed
    exact ⟨rfl, rfl⟩
  split at computed
  · cases computed
    exact ⟨rfl, rfl⟩
  · cases computed

/-- Every step of an epoch that the frame laws name keeps the cursor. -/
theorem cursorKeptLaws : EpochFrameLaws (@CursorKept preset fork) where
  refl := CursorKept.refl
  trans := CursorKept.trans
  setValidatorAt set _ _ _ _ _ := cursorKept_setValidatorAt set
  increaseBalance := cursorKept_increaseBalance
  decreaseBalance := cursorKept_decreaseBalance
  initiateValidatorExit := cursorKept_initiateValidatorExit
  addValidatorToRegistry added _ := cursorKept_addValidatorToRegistry added
  eth1DataVotes _ _ := ⟨rfl, rfl⟩
  inactivityScores _ _ := ⟨rfl, rfl⟩
  slashings _ _ := ⟨rfl, rfl⟩
  randaoMixes _ _ := ⟨rfl, rfl⟩
  historicalRoots _ _ := ⟨rfl, rfl⟩
  historicalSummaries _ _ := ⟨rfl, rfl⟩
  participationRecords _ := ⟨rfl, rfl⟩
  pendingDeposits _ _ _ := ⟨rfl, rfl⟩
  pendingConsolidations _ _ := ⟨rfl, rfl⟩
  syncCommittees _ _ _ := ⟨rfl, rfl⟩
  proposerLookahead _ _ := ⟨rfl, rfl⟩
  ptcWindow _ _ := ⟨rfl, rfl⟩
  bookConsolidation _ _ _ _ _ _ _ _ _ := ⟨rfl, rfl⟩
  -- From PQ, the attesting set update writes only the core entry balance and the attesting sets.
  coreEntryBalance _ _ := ⟨rfl, rfl⟩
  attestingSets _ _ := ⟨rfl, rfl⟩
  preregistrationExpiry _ _ := ⟨rfl, rfl⟩

/-- Justification and finalization write only the checkpoints and the justification bits. -/
theorem cursorKept_processJustificationAndFinalization
    (computed : processJustificationAndFinalization s = .ok t) : CursorKept s t := by
  obtain rfl | ⟨_, _, _, weighed⟩ := processJustificationAndFinalization_ok computed
  · exact CursorKept.refl _
  · obtain ⟨_, _, _, rest⟩ := weighJustificationAndFinalization_checkpoints weighed
    exact ⟨by rw [← rest], by rw [← rest]⟩

/-- The epoch transition keeps the cursor, at every fork. -/
theorem cursorKept_processEpoch (computed : processEpoch config checks s = .ok t) :
    CursorKept s t := by
  by_cases altair : .altair ≤ fork
  · rw [processEpoch_of_altair altair] at computed
    -- The builder payments write only the builder withdrawals and the pending payments.
    obtain ⟨justified, rooted, justifiedOk, head, tail⟩ :=
      cursorKeptLaws.processEpochAltair_rotationSplit
        (fun _ ok => by rw [processBuilderPendingPayments_eq ok]; exact ⟨rfl, rfl⟩) computed
    exact (cursorKept_processJustificationAndFinalization justifiedOk).trans <| head.trans <|
      (show CursorKept rooted (processParticipationFlagUpdates rooted altair) from
        ⟨rfl, rfl⟩).trans tail
  · obtain ⟨_, justifiedOk, rest⟩ :=
      cursorKeptLaws.processEpoch_split_of_lt_altair (Nat.lt_of_not_le altair) computed
    exact (cursorKept_processJustificationAndFinalization justifiedOk).trans rest

/-- The caching of a slot writes only the roots, the latest header and the payload availability. -/
theorem cursorKept_processSlot (computed : processSlot s = .ok t) : CursorKept s t := by
  obtain ⟨_, rfl⟩ := processSlot_ok computed
  exact ⟨rfl, rfl⟩

/-- One slot keeps the cursor: it caches roots, and at the end of an epoch runs the transition. -/
theorem cursorKept_advanceSlot (computed : advanceSlot config checks s = .ok t) :
    CursorKept s t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cached := cursorKept_processSlot run.cachedOk
  obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
  · exact (cached.trans (cursorKept_processEpoch epochedOk)).trans ⟨rfl, rfl⟩
  · rw [AdvanceSlotRun.result, same]
    exact cached.trans ⟨rfl, rfl⟩

end Fork

/-! ## Upgrades -/

/-- The cursor of a state from Gloas: the index of the next withdrawal and the expected data. -/
def cursorAt (forked : ForkedBeaconState preset) (gloas : .glamsterdam ≤ forked.fork) :
    WithdrawalIndex × Array Withdrawal :=
  (forked.state.nextWithdrawalIndex (Nat.le_trans (by decide) gloas),
    (forked.state.payloadExpectedWithdrawals gloas).data)

/-- The upgrade to PQ copies the cursor of the Heze state.

The finality filter and the registration pass before it write neither field. -/
theorem upgradeToPq_cursor {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post) :
    post.nextWithdrawalIndex (by decide) = pre.nextWithdrawalIndex (by decide) ∧
      (post.payloadExpectedWithdrawals (by decide)).data =
        (pre.payloadExpectedWithdrawals (by decide)).data := by
  obtain ⟨merged, mid, mergedOk, upgraded, rfl⟩ := upgradeToPq_merged ok
  obtain ⟨_, _, _, _, _, rfl⟩ := mergeConsolidationRegistrations_shape mergedOk
  -- The redraw after the lookahead writes only the PTC window.
  unfold upgradeToPqMerged at upgraded
  simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at upgraded
  obtain ⟨look, midOk, _, -, rfl⟩ := upgraded
  unfold upgradeToPqMergedLookahead at midOk
  simp only [bind_ok_iff] at midOk
  obtain ⟨_, _, _, _, _, _, midOk⟩ := midOk
  split at midOk
  · simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq] at midOk
    obtain ⟨_, -, _, -, written, writtenOk, _, -, _, -, rfl⟩ := midOk
    rw [upgradeAttestingSets_frame (mapError_ok_iff.mp writtenOk)]
    exact ⟨rfl, rfl⟩
  · simp [liftSsz, Except.mapError, bind, Except.bind] at midOk

/-- Each upgrade from Gloas keeps the cursor, and its state is from Gloas too.

From Gloas only the upgrades to Heze and to PQ succeed. -/
theorem upgradeNext_cursorAt {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (gloas : .glamsterdam ≤ pre.fork) (computed : upgradeNext config checks pre = .ok post) :
    ∃ target : .glamsterdam ≤ post.val.fork, cursorAt post.val target = cursorAt pre gloas := by
  refine ⟨Nat.le_trans gloas (Nat.le_of_lt post.property), ?_⟩
  obtain ⟨fork, state⟩ := pre
  cases fork
  case glamsterdam =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    rw [upgradeToHeze_ok_iff] at upgraded
    subst upgraded
    rfl
  case hegota =>
    simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨_, upgraded, rfl⟩ := computed
    obtain ⟨index, expected⟩ := upgradeToPq_cursor upgraded
    exact Prod.ext index expected
  all_goals first
    | (dsimp only at gloas
       exact absurd gloas (by decide))
    | (simp only [upgradeNext] at computed
       cases computed)

/-- The upgrades due at a slot keep the cursor of a state from Gloas. -/
theorem processUpgrades_cursorAt {forked after : ForkedBeaconState preset}
    (gloas : .glamsterdam ≤ forked.fork)
    (computed : processUpgrades config checks forked = .ok after) :
    ∃ target : .glamsterdam ≤ after.fork, cursorAt after target = cursorAt forked gloas :=
  processUpgrades_induction
    (property := fun x => ∃ held : .glamsterdam ≤ x.fork, cursorAt x held = cursorAt forked gloas)
    (fun ⟨held, same⟩ stepOk =>
      let ⟨target, step⟩ := upgradeNext_cursorAt held stepOk
      ⟨target, step.trans same⟩)
    ⟨gloas, rfl⟩ computed

/-! ## Slots across forks -/

/-- One slot from Gloas, with its epoch transition and the upgrades due, keeps the cursor. -/
theorem advanceSlotAcross_cursorAt {u v : ForkedBeaconState preset}
    (gloas : .glamsterdam ≤ u.fork) (ok : advanceSlotAcross config checks u = .ok v) :
    ∃ target : .glamsterdam ≤ v.fork, cursorAt v target = cursorAt u gloas := by
  obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp ok
  obtain ⟨target, same⟩ :=
    processUpgrades_cursorAt (forked := ⟨u.fork, advanced⟩) gloas upgraded
  refine ⟨target, same.trans ?_⟩
  obtain ⟨index, expected⟩ := cursorKept_advanceSlot advancedOk
  unfold cursorAt
  rw [index, expected]

/-- A successful slot from a Gloas-or-later state keeps `nextWithdrawalIndex`.

It also keeps the data of `payloadExpectedWithdrawals`.

This holds within an epoch, across an epoch transition and across the upgrades to Heze and PQ.

`target` is the witness that the state after the slot is from Gloas. -/
theorem advanceSlotAcross_withdrawalCursor {u v : ForkedBeaconState preset}
    (gloas : .glamsterdam ≤ u.fork) (ok : advanceSlotAcross config checks u = .ok v) :
    ∃ target : .glamsterdam ≤ v.fork,
      v.state.nextWithdrawalIndex (Nat.le_trans (by decide) target) =
          u.state.nextWithdrawalIndex (Nat.le_trans (by decide) gloas) ∧
        (v.state.payloadExpectedWithdrawals target).data =
          (u.state.payloadExpectedWithdrawals gloas).data := by
  obtain ⟨target, same⟩ := advanceSlotAcross_cursorAt gloas ok
  exact ⟨target, congrArg Prod.fst same, congrArg Prod.snd same⟩

/-- A run of slots from Gloas, with the upgrades on the way, keeps the cursor. -/
theorem advanceSlotsAcross_cursorAt :
    ∀ {count : Nat} {u v : ForkedBeaconState preset} (gloas : .glamsterdam ≤ u.fork),
      advanceSlotsAcross config checks count u = .ok v →
      ∃ target : .glamsterdam ≤ v.fork, cursorAt v target = cursorAt u gloas
  | 0, u, v, gloas, computed => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at computed
    subst computed
    exact ⟨gloas, rfl⟩
  | count + 1, u, v, gloas, computed => by
    simp only [advanceSlotsAcross, bind_ok_iff] at computed
    obtain ⟨next, nextOk, rest⟩ := computed
    obtain ⟨middle, first⟩ := advanceSlotAcross_cursorAt gloas nextOk
    obtain ⟨target, second⟩ := advanceSlotsAcross_cursorAt middle rest
    exact ⟨target, second.trans first⟩

/-- Advancing to a later slot from Gloas, with the upgrades on the way, keeps the cursor. -/
theorem processSlotsAcross_cursorAt {u v : ForkedBeaconState preset} {slot : Slot}
    (gloas : .glamsterdam ≤ u.fork) (computed : processSlotsAcross config checks u slot = .ok v) :
    ∃ target : .glamsterdam ≤ v.fork, cursorAt v target = cursorAt u gloas := by
  simp only [processSlotsAcross, bind_ok_iff, ensure_ok_iff] at computed
  obtain ⟨_, _, advanced⟩ := computed
  exact advanceSlotsAcross_cursorAt gloas advanced

end EthLib.Consensus.MassConsolidation.Ranked
