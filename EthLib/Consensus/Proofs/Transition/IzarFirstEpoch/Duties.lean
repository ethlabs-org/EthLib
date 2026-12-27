module

public import EthLib.Consensus.Proofs.Transition.IzarFirstEpoch
public import EthLib.Consensus.Proofs.Transition.ProposerLookahead
import Batteries.Data.UInt
import EthLib.Base.Proofs.List
import EthLib.Base.Proofs.MapM
import EthLib.Consensus.Proofs.AttestingSetUpdate
import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.IzarConsolidations
import EthLib.Consensus.Proofs.Transition.IzarEffectiveBalance
import EthLib.Consensus.Proofs.Transition.PtcKept
import EthLib.Consensus.Proofs.Transition.RandaoRun
import EthLib.Consensus.Proofs.Transition.RunKept
import EthLib.Consensus.Proofs.Transition.SlashedPersistence
import EthLib.Consensus.Proofs.Transition.SyncCommitteeProvenance
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.UpgradeAttestingSets

/-!
# The duties of the first Izar epoch, before the upgrade

Izar `validator.md` computes the duties of the first Izar epoch from the upgraded state.

Write `E` for that epoch.

A node in the last Heze epoch runs its head state through empty slots, the upgrade included.

Then it reads the duties of `E` in the state that this gives.
-/

@[expose] public section

namespace EthLib.Consensus.IzarFirstEpoch

open Base Uint64

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Slots that end with the upgrade are Heze slots, then one upgrade.

No slot before the last one starts an epoch. -/
private theorem split_projection : ∀ (count : Nat) {head : BeaconState preset .hegota}
    {post : BeaconState preset .pq},
    (∀ k, 0 < k → k < count → (head.slot.toNat + k) % preset.SLOTS_PER_EPOCH.toNat ≠ 0) →
    advanceSlotsAcross config checks count ⟨.hegota, head⟩ = .ok ⟨.pq, post⟩ →
    ∃ pre, advanceSlots config checks count head = .ok pre ∧
      computeEpochAtSlot preset pre.slot = config.IZAR_FORK_EPOCH ∧
      upgradeToIzar1880 config pre = .ok post
  | 0, _, _, _, ok => by
    simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at ok
    exact absurd (congrArg (·.fork) ok) (show Fork.hegota ≠ Fork.pq by decide)
  | count + 1, head, post, inside, ok => by
    obtain ⟨middle, stepOk, rest⟩ := bind_ok_iff.mp ok
    obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp stepOk
    dsimp only at advanced advancedOk upgraded
    have slot := advanceSlot_slot advancedOk
    cases count with
    | zero =>
      -- The last slot: the upgrade is due, since the fork changes.
      simp only [advanceSlotsAcross, pure, Except.pure, Except.ok.injEq] at rest
      subst rest
      rw [processUpgrades] at upgraded
      split at upgraded
      · rename_i due
        refine ⟨advanced, ?_, ?_, ?_⟩
        · simp only [advanceSlots, advancedOk, bind, Except.bind, pure, Except.pure]
        · simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
            beq_iff_eq] at due
          exact due.2
        obtain ⟨next, nextOk, more⟩ := bind_ok_iff.mp upgraded
        simp only [upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at nextOk
        obtain ⟨reached, reachedOk, rfl⟩ := nextOk
        cases processUpgrades_eq_of_fork_le more (Nat.le_refl _)
        exact reachedOk
      · cases upgraded
    | succ count =>
      -- An earlier slot: no upgrade is due inside an epoch.
      have notDue : upgradeDue config (⟨.hegota, advanced⟩ : ForkedBeaconState preset) = false := by
        refine upgradeDue_of_not_first fun zero => ?_
        have := congrArg UInt64.toNat zero
        rw [UInt64.toNat_mod] at this
        exact inside 1 (by omega) (by omega) (by rw [← slot]; exact this)
      rw [processUpgrades_of_not_due notDue] at upgraded
      cases upgraded
      obtain ⟨pre, preOk, forkEpoch, upgradeOk⟩ := split_projection (count + 1) (head := advanced)
        (fun k low high => by
          rw [slot, Nat.add_assoc]
          exact inside (1 + k) (by omega) (by omega)) rest
      refine ⟨pre, ?_, forkEpoch, upgradeOk⟩
      rw [advanceSlots, advancedOk]
      exact preOk

/-- Slots and blocks inside one epoch keep the proposers and the payload timeliness committees. -/
private theorem draws_kept {post : BeaconState preset .pq} {y : ForkedBeaconState preset}
    (run : Run config checks ⟨.pq, post⟩ y)
    (same : getCurrentEpoch y.state = getCurrentEpoch post) :
    ∃ after : BeaconState preset .pq, y = ⟨.pq, after⟩ ∧
      after.proposerLookahead = post.proposerLookahead ∧ after.ptcWindow = post.ptcWindow :=
  Run.induction_of_same_epoch
    (fun z _ => ∃ t : BeaconState preset .pq, z = ⟨.pq, t⟩ ∧
      t.proposerLookahead = post.proposerLookahead ∧ t.ptcWindow = post.ptcWindow)
    ⟨post, rfl, rfl, rfl⟩
    (fun _ _ _ ok _ prior => by
      obtain ⟨m, eq, look, window⟩ := prior
      cases eq
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact ⟨_, rfl, (processBlock_proposerLookahead blockRun.processedOk).trans look,
        (processBlock_ptcWindow blockRun.processedOk).trans window⟩)
    (fun _ _ last cachedOk _ prior => by
      obtain ⟨m, rfl, look, window⟩ := prior
      subst last
      obtain ⟨_, rfl⟩ := processSlot_ok cachedOk
      exact ⟨_, rfl, look, window⟩)
    run same

/-- No member of the first attesting set after the upgrade is slashed. -/
private theorem member_unslashed {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToIzar1880 config pre = .ok post) (three : preset.ATTESTING_SET_EPOCHS = 3)
    {i : ValidatorIndex} (member : i ∈ getActiveValidatorIndices post (getCurrentEpoch pre))
    {w : Validator} (found : post.validators.data[i.toNat]? = some w) : w.slashed = false := by
  obtain ⟨slot, -, -, each⟩ := registry ok
  have epoch : getCurrentEpoch post = getCurrentEpoch pre := by simp only [getCurrentEpoch, slot]
  obtain ⟨read, readOk, inside⟩ := (mem_getActiveValidatorIndices_pq (by decide)).mp member
  obtain ⟨set, setOk, held⟩ := attestingSet_eq ok three (.inl rfl)
  cases readOk.symm.trans held
  -- The set takes its members from the unslashed active records of `pre`.
  have source : ∃ (p : Nat) (v : Validator), pre.validators.data[p]? = some v ∧
      isActive pre (getCurrentEpoch pre) p v = true ∧ v.slashed = false ∧ p.toUInt64 = i := by
    have ofIndices : ∀ test : Nat → Validator → Bool, i ∈ indicesOf pre test →
        ∃ (p : Nat) (v : Validator), pre.validators.data[p]? = some v ∧ test p v = true ∧
          p.toUInt64 = i := by
      intro test listed
      obtain ⟨⟨v, p⟩, place, hit⟩ := List.mem_filterMap.mp listed
      dsimp only at hit
      split at hit
      · rename_i holds
        exact ⟨p, v, by simpa using List.mem_zipIdx_iff_getElem?.mp place, holds,
          Option.some.inj hit⟩
      · cases hit
    obtain ⟨best, bestOk, computed⟩ := bind_ok_iff.mp setOk
    rcases (computeAttestingSet_spec computed).2.1 i inside with fromCore | fromAll
    · obtain ⟨ranked, rankedOk, bestEq⟩ := bind_ok_iff.mp bestOk
      cases bestEq
      obtain ⟨rank, rankIn, rfl⟩ := List.mem_map.mp (List.mem_of_mem_take fromCore)
      obtain ⟨j, listed, rankOk⟩ := mapM_ok_mem rankedOk rank
        (by rw [Base.mergeSort_eq] at rankIn; exact (List.mergeSort_perm _ _).mem_iff.mp rankIn)
      have named : rank.2.2 = j := by
        simp only [coreRank, bind_ok_iff, pure, Except.pure, Except.ok.injEq] at rankOk
        obtain ⟨_, -, _, -, rfl⟩ := rankOk
        rfl
      rw [named] at ofIndices ⊢
      obtain ⟨p, v, place, holds, same⟩ := ofIndices _ listed
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at holds
      exact ⟨p, v, place, holds.1.1, holds.1.2, same⟩
    · obtain ⟨p, v, place, holds, same⟩ := ofIndices _ fromAll
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at holds
      exact ⟨p, v, place, holds.1, holds.2, same⟩
  obtain ⟨p, v, place, active, unslashed, rfl⟩ := source
  obtain ⟨u, _, uFound, -, -, -, start, flag, exit, -⟩ := each p v place
  -- The draw of the proposers read each such position, so it fits in 64 bits.
  have fits : p < 2 ^ 64 := by
    obtain ⟨epochs, drawn, -⟩ := initializeProposerLookahead_eq_ok_iff.mp (proposerLookahead_eq ok)
    obtain ⟨first, firstNat, proposersOk⟩ := drawn 0 (Nat.succ_pos _)
    have firstEq : first = getCurrentEpoch pre :=
      UInt64.toNat_inj.mp (by rw [firstNat, epoch, Nat.add_zero])
    subst firstEq
    unfold getBeaconProposerIndices at proposersOk
    rw [dite_eq_left (by decide)] at proposersOk
    obtain ⟨candidates, candidatesOk, -⟩ := bind_ok_iff.mp proposersOk
    simp only [pqProposerCandidates, bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at candidatesOk
    obtain ⟨_, converted, -⟩ := candidatesOk
    refine (mapM_ofNatChecked_eq_ok_iff.mp converted).1 p
      (List.mem_filterMap.mpr
        ⟨(u, p), List.mem_zipIdx_iff_getElem?.mpr (by simpa using uFound), ?_⟩)
    dsimp only
    rw [ite_eq_left]
    simpa [isActiveValidator, isActive, start, flag, exit, unslashed] using active
  rw [toNat_toUInt64 fits, uFound] at found
  cases found
  exact flag.trans unslashed

/-- A fold gives the image of its result from the image of its start, when each step does. -/
private theorem foldlM_image {α β ε : Type} {f : β → α → Except ε β} (g : β → β)
    (step : ∀ s x t, f s x = .ok t → f (g s) x = .ok (g t)) :
    ∀ (xs : List α) {s t : β}, xs.foldlM f s = .ok t → xs.foldlM f (g s) = .ok (g t)
  | [], s, t, ok => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at ok ⊢
    rw [ok]
  | x :: xs, s, t, ok => by
    rw [List.foldlM_cons] at ok ⊢
    obtain ⟨m, stepOk, rest⟩ := bind_ok_iff.mp ok
    exact bind_ok_iff.mpr ⟨g m, step s x m stepOk, foldlM_image g step xs rest⟩

/-- A state with other payload timeliness committees. -/
private def reseat (window : PayloadTimelinessCommitteeWindow preset .pq)
    (s : BeaconState preset .pq) : BeaconState preset .pq :=
  { s with ptcWindow := fun _ => window }

/-- The consolidations of the upgrade carry the payload timeliness committees along. -/
private theorem consolidations_reseat {pre : BeaconState preset .hegota} {epoch : Epoch}
    {party : BeaconState preset .pq → ValidatorIndex → Except AccessorError ConsolidationParty}
    {maxEffective : BeaconState preset .pq → ValidatorIndex → Except AccessorError Gwei}
    -- Any other committees.
    (window : PayloadTimelinessCommitteeWindow preset .pq)
    -- A party of a consolidation does not depend on the committees.
    (sameParty : ∀ s i, party (reseat window s) i = party s i)
    -- Nor does the maximum effective balance.
    (sameMax : ∀ s i, maxEffective (reseat window s) i = maxEffective s i)
    {first moved : BeaconState preset .pq}
    -- The consolidations take `first` to `moved`.
    (ok : processConsolidations pre epoch party maxEffective first = .ok moved) :
    -- With the other committees, they take the one to the other too.
    processConsolidations pre epoch party maxEffective (reseat window first) =
      .ok (reseat window moved) := by
  simp only [processConsolidations, processConsolidationsWith, bind_ok_iff] at ok ⊢
  obtain ⟨pairs, pairsOk, folded⟩ := ok
  refine ⟨pairs, pairsOk, foldlM_image (reseat window) ?_ pairs folded⟩
  rintro s ⟨source, target⟩ t step
  simp only [bind_ok_iff, sameParty] at step ⊢
  obtain ⟨one, oneOk, two, twoOk, step⟩ := step
  refine ⟨one, oneOk, two, twoOk, ?_⟩
  split at step
  · rename_i valid
    rw [ite_eq_left valid]
    simp only [EthLib.Consensus.applyConsolidation, bind_ok_iff, sameMax] at step ⊢
    obtain ⟨cap, capOk, b, bOk, c, cOk, d, dOk, low, lowered, raised⟩ := step
    refine ⟨cap, capOk, b, bOk, c, cOk, d, dOk, reseat window low, ?_, ?_⟩
    · obtain ⟨inside, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      exact decreaseBalance_eq_ok_iff.mpr ⟨inside, rfl⟩
    · obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      exact increaseBalance_eq_ok_iff.mpr ⟨inside, fits, rfl⟩
  · rename_i invalid
    cases step
    rw [ite_eq_right invalid]
    rfl

/-- **The upgrade gives one result whatever the Heze state holds for the upgrade epoch and later.**

That is, for its stored proposers, and for its stored payload timeliness committees. -/
private theorem upgrade_of_other_draws {pre : BeaconState preset .hegota}
    -- The upgrade takes `pre` to `post`.
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post)
    -- Any other proposers.
    (held : Vector ValidatorIndex
      ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat))
    -- Any other committees, except for the epoch before the upgrade.
    (window : PayloadTimelinessCommitteeWindow preset .hegota)
    -- The committees of that epoch are those of `pre`.
    (previous : ∀ position < preset.SLOTS_PER_EPOCH.toNat,
      window.elements[position]? = (pre.ptcWindow (by decide)).elements[position]?) :
    -- The upgrade gives the same state.
    upgradeToIzar1880 config
      { pre with proposerLookahead := fun _ => held, ptcWindow := fun _ => window } = .ok post := by
  simp only [upgradeToIzar1880, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok ⊢
  obtain ⟨epoch, epochOk, vs, vsOk, ⟨builders, payments, withdrawals⟩, buildersOk, first, firstOk,
    moved, movedOk, pending, pendingOk, partials, partialsOk, exited, exitedOk, updated, updatedOk,
    sets, setsOk, proposers, proposersOk, drawn, drawnOk, rfl⟩ := ok
  -- The first state differs only in its window, which agrees on the epoch before the upgrade.
  obtain ⟨seats, agree, firstOk'⟩ : ∃ seats : PayloadTimelinessCommitteeWindow preset .pq,
      (∀ position < preset.SLOTS_PER_EPOCH.toNat,
        seats.elements[position]? = (first.ptcWindow (by decide)).elements[position]?) ∧
      IzarUpgrade.initial config
        { pre with proposerLookahead := fun _ => held, ptcWindow := fun _ => window }
        (vs.map IzarUpgrade.record) builders = .ok (reseat seats first) := by
    unfold IzarUpgrade.initial at firstOk ⊢
    dsimp only at firstOk ⊢
    split at firstOk
    · rename_i fits
      cases firstOk
      refine ⟨.ofVector (window.elements.map fun c =>
        (c.take preset.PTC_SIZE_PQ.toNat).cast (Nat.min_eq_left fits)),
        fun position early => ?_, ?_⟩
      · simp only [Serialization.Ssz.RootedVector.elements_ofVector, Vector.getElem?_map,
          previous position early]
      · rw [dite_eq_left fits]
        rfl
    · cases firstOk
  have movedOk' := consolidations_reseat seats (fun _ _ => rfl) (fun _ _ => rfl) movedOk
  have updatedOk' := foldlM_image (reseat seats) (f := updateEffectiveBalance) (by
    intro s i t step
    unfold updateEffectiveBalance at step ⊢
    obtain ⟨v, vOk, step⟩ := bind_ok_iff.mp step
    obtain ⟨b, bOk, step⟩ := bind_ok_iff.mp step
    obtain ⟨e, eOk, step⟩ := bind_ok_iff.mp step
    refine bind_ok_iff.mpr ⟨v, vOk, bind_ok_iff.mpr ⟨b, bOk, bind_ok_iff.mpr ⟨e, eOk, ?_⟩⟩⟩
    rw [liftAccessor_ok] at step ⊢
    unfold BeaconState.setValidatorAt at step ⊢
    split at step
    · rename_i inside
      cases step
      exact dite_eq_left (c := i < s.validators.data.size) inside
    · simp [bind_ok_iff, throw, throwThe, MonadExceptOf.throw] at step) _ updatedOk
  have setsOk' : upgradeAttestingSets config (reseat seats { updated with
      builderPendingPayments := fun _ => payments
      builderPendingWithdrawals := fun _ => withdrawals }) = .ok (reseat seats sets) := by
    unfold upgradeAttestingSets at setsOk ⊢
    obtain ⟨middle, middleOk, setsOk⟩ := bind_ok_iff.mp setsOk
    obtain ⟨best, bestOk, setsOk⟩ := bind_ok_iff.mp setsOk
    obtain ⟨next, nextOk, folded⟩ := bind_ok_iff.mp setsOk
    refine bind_ok_iff.mpr ⟨reseat seats middle, ?_, bind_ok_iff.mpr ⟨best, bestOk,
      bind_ok_iff.mpr ⟨next, nextOk, foldlM_image (reseat seats) ?_ _ folded⟩⟩⟩
    · unfold writeUpgradePreviousSet at middleOk ⊢
      dsimp only at middleOk ⊢
      split at middleOk
      · rename_i late
        rw [ite_eq_left (by exact late)]
        obtain ⟨ring, ringOk, middleOk⟩ := bind_ok_iff.mp middleOk
        cases middleOk
        exact bind_ok_iff.mpr ⟨ring, ringOk, rfl⟩
      · rename_i early
        rw [ite_eq_right (by exact early)]
        cases middleOk
        rfl
    · intro s e t step
      unfold writeUpgradeAttestingSetWith at step ⊢
      obtain ⟨set, setOk, step⟩ := bind_ok_iff.mp step
      obtain ⟨ring, ringOk, step⟩ := bind_ok_iff.mp step
      cases step
      exact bind_ok_iff.mpr ⟨set, setOk, bind_ok_iff.mpr ⟨ring, ringOk, rfl⟩⟩
  have setsWindow : sets.ptcWindow = first.ptcWindow := by
    rw [upgradeAttestingSets_frame setsOk]
    change updated.ptcWindow = _
    rw [processEffectiveBalanceUpdates_frame updatedOk]
    change moved.ptcWindow = _
    simp only [processConsolidations, processConsolidationsWith, bind_ok_iff] at movedOk
    obtain ⟨_, -, folded⟩ := movedOk
    refine foldlM_ok_invariant (fun s => s.ptcWindow = first.ptcWindow) ?_ rfl folded
    rintro s ⟨source, target⟩ t held step
    simp only [bind_ok_iff] at step
    obtain ⟨_, -, _, -, step⟩ := step
    split at step
    · simp only [EthLib.Consensus.applyConsolidation, bind_ok_iff] at step
      obtain ⟨_, -, _, -, _, -, _, -, _, lowered, raised⟩ := step
      obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
      obtain ⟨_, -, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
      exact held
    · cases step
      exact held
  refine ⟨epoch, epochOk, vs, vsOk, (builders, payments, withdrawals), buildersOk,
    reseat seats first, firstOk', reseat seats moved, movedOk', pending, pendingOk, partials,
    partialsOk, exited, exitedOk, reseat seats updated, updatedOk', reseat seats sets, setsOk',
    proposers, proposersOk, drawn, ?_, rfl⟩
  -- The redraw keeps only the epoch before the upgrade, where the two windows agree.
  unfold redrawUpgradePtcWindow at drawnOk ⊢
  obtain ⟨fresh, freshOk, eq⟩ := bind_ok_iff.mp drawnOk
  refine bind_ok_iff.mpr ⟨fresh, freshOk, ?_⟩
  rw [← eq]
  refine congrArg (fun w => Except.ok (Serialization.Ssz.RootedVector.ofVector w)) ?_
  refine Vector.ext fun position inside => ?_
  simp only [Vector.getElem_ofFn]
  split
  · rename_i early
    have same := agree position early
    rw [Vector.getElem?_eq_getElem inside, Vector.getElem?_eq_getElem inside] at same
    change seats.elements[position] = (sets.ptcWindow _).elements[position]
    rw [setsWindow]
    exact Option.some.inj same
  · rfl

/-- **The duties of the first Izar epoch `E` can be computed from the head state before it.**

They are those of the projection: the head state, run through empty slots to the start of `E`.

They hold on each branch that adds no other Heze block to the head.

Such a block gives a new head, whose projection can give other duties from the same seeds.

The proposers and the committees that the Heze state holds for `E` play no part. -/
theorem duties_from_projection
    -- The state holds the sets of three epochs, as in the mainnet and the minimal preset.
    (three : preset.ATTESTING_SET_EPOCHS = 3)
    -- The seed of an epoch reads the mix two epochs back, as in every preset.
    (lookahead : preset.MIN_SEED_LOOKAHEAD = 1)
    -- The history of mixes is longer than three epochs, as in every preset.
    (history : 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    -- The slots of three epochs fit in 64 bits.
    (windowFits : 3 * preset.SLOTS_PER_EPOCH.toNat < 2 ^ 64)
    -- Slots and blocks lead from `early` to the head state `head`.
    {early head : BeaconState preset .hegota}
    (heze : Run config checks ⟨.hegota, early⟩ ⟨.hegota, head⟩)
    -- Both are in the last Heze epoch.
    (sameEpoch : getCurrentEpoch head = getCurrentEpoch early)
    -- `E` is the next epoch.
    {E : Epoch} (next : E.toNat = (getCurrentEpoch early).toNat + 1)
    -- `start` is its first slot.
    {start : Slot} (startOk : computeStartSlotAtEpoch preset E = .ok start)
    -- Gloas is active in `E`, so `E` has payload timeliness committees.
    (gloas : config.GLOAS_FORK_EPOCH ≤ E)
    {post : BeaconState preset .pq}
    -- The projection of `head`: empty slots to `start`, where the upgrade gives `post`.
    (projected : processSlotsAcross config checks ⟨.hegota, head⟩ start = .ok ⟨.pq, post⟩)
    -- No other Heze block comes: slots and blocks of `E` lead from `post` to `after`.
    {after : BeaconState preset .pq} (izar : Run config checks ⟨.pq, post⟩ ⟨.pq, after⟩)
    -- The state `after` is still in `E`.
    (first : getCurrentEpoch after = E) :
    -- `E` is the Izar fork epoch.
    E = config.IZAR_FORK_EPOCH ∧
    -- Known in the whole last Heze epoch: the seeds of `E`, for every kind of duty.
    (∀ domain, ∃ seed, getSeed early E domain = .ok seed ∧ getSeed after E domain = .ok seed) ∧
    -- `pre` is the Heze state just before the upgrade, `head` run through empty slots.
    ∃ pre : BeaconState preset .hegota,
      advanceSlots config checks (start.toNat - head.slot.toNat) head = .ok pre ∧
      -- Attesters: each state of `E` has the committees that the reference computes from `pre`.
      (∃ count, getCommitteeCountPerSlotChecked post E = .ok count ∧
        getCommitteeCountPerSlotChecked after E = .ok count ∧
        ∀ slot index, computeEpochAtSlot preset slot = E → index < count → ∃ members,
          committee config pre slot index = .ok members ∧
          getBeaconCommittee post slot index = .ok members ∧
          getBeaconCommittee after slot index = .ok members) ∧
      -- Proposers: it has those that `post` draws, for `E` and for the epoch after it.
      initializeProposerLookahead post = .ok (after.proposerLookahead (by decide)) ∧
      post.proposerLookahead (by decide) = after.proposerLookahead (by decide) ∧
      -- Payload timeliness committees: it has those that `post` draws.
      (∀ slot, computeEpochAtSlot preset slot = E → ∃ members,
        computePtc post slot = .ok members ∧
        getPtc config post (by decide) slot = .ok members ∧
        getPtc config after (by decide) slot = .ok members) ∧
      -- Not those of Heze: other stored draws for `E` and later give the same upgraded state.
      (∀ (proposers : Vector ValidatorIndex
            ((preset.MIN_SEED_LOOKAHEAD.toNat + 1) * preset.SLOTS_PER_EPOCH.toNat))
          (window : PayloadTimelinessCommitteeWindow preset .hegota),
        (∀ position < preset.SLOTS_PER_EPOCH.toNat,
          window.elements[position]? = (pre.ptcWindow (by decide)).elements[position]?) →
        upgradeToIzar1880 config
          { pre with proposerLookahead := fun _ => proposers, ptcWindow := fun _ => window } =
            .ok post) ∧
      -- A validator slashed at `head` has no duty in `E`.
      --
      -- So a duty that the projection of an earlier head gave it is gone.
      ∀ (i : ValidatorIndex) (v : Validator), head.validators.data[i.toNat]? = some v →
        v.slashed = true →
        (∀ slot index members, computeEpochAtSlot preset slot = E →
          getBeaconCommittee after slot index = .ok members → i ∉ members) ∧
        i ∉ after.proposerLookahead (by decide) ∧
        ∀ slot members, computeEpochAtSlot preset slot = E →
          getPtc config after (by decide) slot = .ok members → i ∉ members := by
  have startNat := (computeStartSlotAtEpoch_ok_iff.mp startOk).2
  obtain ⟨before, across⟩ := processSlotsAcross_ok_iff.mp projected
  have beforeNat := UInt64.lt_iff_toNat_lt.mp before
  dsimp only at beforeNat across
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    rcases Nat.eq_zero_or_pos preset.SLOTS_PER_EPOCH.toNat with zero | positive
    · rw [startNat, zero, Nat.mul_zero] at beforeNat
      omega
    · exact positive
  -- The head is in the epoch before `E`, so only `start` begins an epoch on the way.
  have headEpoch : head.slot.toNat / preset.SLOTS_PER_EPOCH.toNat + 1 = E.toNat := by
    rw [next, ← sameEpoch, getCurrentEpoch_toNat]
  obtain ⟨pre, preOk, forkEpoch, upgraded⟩ := split_projection _ (fun k low high zero => by
    have whole := Nat.div_add_mod (head.slot.toNat + k) preset.SLOTS_PER_EPOCH.toNat
    rw [zero, Nat.add_zero, Nat.mul_comm] at whole
    have above : head.slot.toNat / preset.SLOTS_PER_EPOCH.toNat <
        (head.slot.toNat + k) / preset.SLOTS_PER_EPOCH.toNat := by
      refine (Nat.div_lt_iff_lt_mul positive).mpr ?_
      omega
    have := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat
      (show E.toNat ≤ (head.slot.toNat + k) / preset.SLOTS_PER_EPOCH.toNat by omega)
    omega) across
  have preSlot : pre.slot = start := by
    apply UInt64.toNat_inj.mp
    rw [advanceSlots_slot _ preOk]
    omega
  have preEpoch : getCurrentEpoch pre = E := by
    apply UInt64.toNat_inj.mp
    rw [getCurrentEpoch_toNat, preSlot, startNat, Nat.mul_div_cancel _ positive]
  have postEpoch : getCurrentEpoch post = E := by
    rw [← preEpoch]
    simp only [getCurrentEpoch, (upgradeFrame_upgradeToIzar1880 upgraded).slot]
  obtain ⟨_, eq, look, window⟩ := draws_kept izar (first.trans postEpoch.symm)
  cases eq
  have lookaheadNat : preset.MIN_SEED_LOOKAHEAD.toNat = 1 := by rw [lookahead]; rfl
  obtain ⟨empty⟩ := run_of_advanceSlotsAcross _ across
  have drawn := proposerLookahead_eq upgraded
  -- The epoch after `E` fits in 64 bits, since the upgrade draws its proposers.
  have room : E.toNat + preset.MIN_SEED_LOOKAHEAD.toNat < 2 ^ 64 := by
    obtain ⟨_, each, -⟩ := initializeProposerLookahead_eq_ok_iff.mp drawn
    obtain ⟨later, laterNat, -⟩ := each preset.MIN_SEED_LOOKAHEAD.toNat (Nat.lt_succ_self _)
    rw [← postEpoch, ← laterNat]
    exact later.toNat_lt
  have committees : ∀ slot index, computeEpochAtSlot preset slot = E →
      getBeaconCommittee after slot index = getBeaconCommittee post slot index :=
    fun slot index here => (kept_in_epoch upgraded lookahead history izar
      (first.trans preEpoch.symm)).2.1 slot index (by rw [here, preEpoch]; omega)
        (by rw [here, preEpoch]; omega)
  have ptcs : ∀ slot, computeEpochAtSlot preset slot = E → ∃ committee,
      getPtc config post (by decide) slot = .ok committee ∧
      getPtc config after (by decide) slot = .ok committee := by
    intro slot here
    obtain ⟨committee, read⟩ := getPtc_exists (config := config) (state := post) (by decide)
      (slot := slot) positive (by rw [postEpoch]; exact room)
      (by rw [lookaheadNat]; exact windowFits)
      (by rw [here]; exact gloas) (by rw [here, postEpoch]; omega) (by rw [here, postEpoch]; omega)
    exact ⟨committee, read, getPtc_ok_of_window (postEpoch.trans first.symm)
      (congrFun window.symm _) read⟩
  have ptcDrawn : ∀ slot, computeEpochAtSlot preset slot = E →
      computePtc post slot = getPtc config post (by decide) slot := by
    intro slot here
    obtain ⟨committee, read, -⟩ := ptcs slot here
    obtain ⟨position, positionOk, inside, held⟩ := getPtc_ok read
    have place : position.toNat = preset.SLOTS_PER_EPOCH.toNat +
        slot.toNat % preset.SLOTS_PER_EPOCH.toNat := by
      rcases (ptcWindowPosition_sound positionOk).2 with ⟨past, -⟩ | ⟨-, -, -, place⟩
      · rw [here, postEpoch] at past
        omega
      · rw [here, postEpoch, Nat.sub_self, Nat.zero_add, Nat.one_mul] at place
        exact place
    obtain ⟨drawnSlot, slotOk, computed⟩ := (ptcWindow_eq upgraded inside).2 (by omega)
    have rest := Nat.mod_lt slot.toNat positive
    have sameSlot : drawnSlot = slot := by
      rw [place, Nat.add_sub_cancel_left, preEpoch] at slotOk
      simp only [ptcWindowSlot, liftArith, mapError_ok_iff, bind_ok_iff, addChecked_ok_iff,
        computeStartSlotAtEpoch, mulChecked_ok_iff, Nat.mod_mod, Nat.div_eq_of_lt rest] at slotOk
      obtain ⟨epoch, ⟨-, epochNat⟩, base, ⟨-, baseNat⟩, -, slotNat⟩ := slotOk
      apply UInt64.toNat_inj.mp
      have epochEq : epoch.toNat = E.toNat := by simpa using epochNat
      have slotEpoch := congrArg UInt64.toNat here
      rw [computeEpochAtSlot, UInt64.toNat_div] at slotEpoch
      have whole := Nat.div_add_mod slot.toNat preset.SLOTS_PER_EPOCH.toNat
      rw [toNat_toUInt64 (Nat.lt_trans rest preset.SLOTS_PER_EPOCH.toNat_lt), baseNat, epochEq,
        ← slotEpoch, Nat.mul_comm] at slotNat
      omega
    rw [read, ← held, ← sameSlot]
    exact computed
  have seeds : ∀ domain, getSeed after E domain = getSeed early E domain := by
    -- The seed reads the mix of the epoch before `early`, which no later step here writes.
    intro domain
    have whole := (heze.append empty).append izar
    refine getSeed_eq_of_mixes_apart (state := early) (first := getCurrentEpoch early) (last := E)
      (fun read apart => whole.readCircular_randaoMixes read fun written low high =>
        apart written low (by rw [← first]; exact high)) ?_ ?_ domain
    · omega
    · omega
  have seedRead : ∀ domain, ∃ seed, getSeed after E domain = .ok seed := by
    -- The upgrade read a seed of `E` for its proposers, and every domain reads the same mix.
    obtain ⟨_, each, -⟩ := initializeProposerLookahead_eq_ok_iff.mp drawn
    obtain ⟨now, nowNat, proposersOk⟩ := each 0 (Nat.succ_pos _)
    have nowEq : now = E := UInt64.toNat_inj.mp (by rw [nowNat, postEpoch, Nat.add_zero])
    subst nowEq
    unfold getBeaconProposerIndices at proposersOk
    rw [dite_eq_left (by decide)] at proposersOk
    obtain ⟨_, -, rest⟩ := bind_ok_iff.mp proposersOk
    obtain ⟨seed, seedOk, -⟩ := bind_ok_iff.mp rest
    have postSeeds : ∀ domain, ∃ seed, getSeed post now domain = .ok seed := by
      intro domain
      unfold getSeed at seedOk ⊢
      obtain ⟨shifted, shiftedOk, more⟩ := bind_ok_iff.mp seedOk
      obtain ⟨mix, mixOk, -⟩ := bind_ok_iff.mp more
      exact ⟨_, bind_ok_iff.mpr ⟨shifted, shiftedOk, bind_ok_iff.mpr ⟨mix, mixOk, rfl⟩⟩⟩
    intro domain
    rw [getSeed_eq_of_mixes_apart (state := post) (first := now) (last := now)
      (fun read apart => izar.readCircular_randaoMixes read fun written low high =>
        apart written (by rw [← postEpoch]; exact low) (by rw [← first]; exact high))
      (by omega) (by omega) domain]
    exact postSeeds domain
  have counts : getCommitteeCountPerSlotChecked after E =
      getCommitteeCountPerSlotChecked post E := by
    unfold getCommitteeCountPerSlotChecked getActiveValidatorIndicesChecked
    rw [dite_eq_left (by decide), dite_eq_left (by decide),
      (kept_in_epoch upgraded lookahead history izar (first.trans preEpoch.symm)).1]
  have startEpoch : computeEpochAtSlot preset start = E := by
    rw [← preSlot]
    exact preEpoch
  obtain ⟨count, countOk, -⟩ := committee_ok upgraded (slot := start)
    (by rw [startEpoch, preEpoch]; exact UInt64.le_refl _) (by rw [startEpoch, preEpoch]; omega)
  rw [startEpoch] at countOk
  have members : ∀ slot index, computeEpochAtSlot preset slot = E → index < count → ∃ members,
      getBeaconCommittee post slot index = .ok members := by
    intro slot index here below
    obtain ⟨other, otherOk, reads⟩ := committee_ok upgraded (slot := slot)
      (by rw [here, preEpoch]; exact UInt64.le_refl _) (by rw [here, preEpoch]; omega)
    rw [here, countOk] at otherOk
    cases otherOk
    exact reads index below
  refine ⟨preEpoch.symm.trans forkEpoch, fun domain => ?_, pre, preOk,
    ⟨count, countOk, counts.trans countOk, fun slot index here below => ?_⟩,
    by rw [congrFun look _]; exact drawn, (congrFun look _).symm, fun slot here => ?_,
    fun held stored agree => upgrade_of_other_draws upgraded held stored agree,
    fun i v found flag => ?_⟩
  · obtain ⟨seed, read⟩ := seedRead domain
    exact ⟨seed, (seeds domain).symm.trans read, read⟩
  · obtain ⟨members, read⟩ := members slot index here below
    exact ⟨members, (committee_eq upgraded three index (.inl (here.trans preEpoch.symm))).symm.trans
      read, read, (committees slot index here).trans read⟩
  · obtain ⟨members, postRead, afterRead⟩ := ptcs slot here
    exact ⟨members, (ptcDrawn slot here).trans postRead, postRead, afterRead⟩
  · -- A slashed validator stays slashed, and each draw leaves it out.
    obtain ⟨w, wFound, wFlag⟩ := empty.slashedPersistence i.toNat v found flag
    have out : i ∉ getActiveValidatorIndices post E := fun member => by
      rw [← preEpoch] at member
      rw [member_unslashed upgraded three member wFound] at wFlag
      cases wFlag
    refine ⟨fun slot index members here read listed => ?_, fun listed => ?_,
      fun slot members here read listed => ?_⟩
    · rw [committees slot index here] at read
      exact out (here ▸ mem_getActiveValidatorIndices_of_getBeaconCommittee read listed)
    · rw [congrFun look _] at listed
      obtain ⟨k, inside, named⟩ := Vector.mem_iff_getElem.mp listed
      obtain ⟨epoch, proposers, -, drawnOk, member⟩ :=
        initializeProposerLookahead_drawn drawn k inside
      rw [named] at member
      obtain ⟨-, u, uFound, uFlag⟩ := getBeaconProposerIndices_spec (by decide) drawnOk i member
      cases uFound.symm.trans wFound
      rw [uFlag] at wFlag
      cases wFlag
    · obtain ⟨committee, postRead, afterRead⟩ := ptcs slot here
      cases read.symm.trans afterRead
      obtain ⟨pool, poolOk, drawnFrom⟩ := mem_of_computePtc ((ptcDrawn slot here).trans postRead)
      obtain ⟨_, -, _, committeeOk, seated⟩ :=
        (mem_slotCommitteeMembers poolOk).mp (drawnFrom i (Vector.mem_toList_iff.mpr listed))
      exact out (here ▸ mem_getActiveValidatorIndices_of_getBeaconCommittee committeeOk seated)

end EthLib.Consensus.IzarFirstEpoch
