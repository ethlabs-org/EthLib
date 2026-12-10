module

public import EthLib.Consensus.Proofs.Transition.Totality.RunStep
public import EthLib.Consensus.Proofs.Transition.Totality.RunUpgrades
import EthLib.Consensus.Proofs.Transition.UpgradePq
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts
import EthLib.Consensus.Proofs.Transition.Totality.UpgradeNext
import Std.Data.TreeSet.Lemmas

/-!
# Proofs: the upgrade to PQ succeeds on a run

`upgradeToPq_exists_ok_of_run_draws` proves the upgrade to PQ from the facts that a run already has.

- The merge succeeds and keeps the registry, so the premises of `upgradeToPq_exists_ok_of_capped`
  read on the run: the room of the epochs, the size of the registry and the balances.
- Each effective balance of a shaped Heze state is at most the cap of a compounding validator,
  so it is at most `MAX_EFFECTIVE_BALANCE_PQ`, and the restart of the exit queue succeeds.

The draw of the proposers on the upgraded registry leaves two obligations that no run fact gives.

A candidate: a validator registered on the merged state, unslashed and active.

Without one the upgrade fails (`upgradeToPq_ne_ok_of_no_candidate`), which shows only that a candidate is necessary.

PQ fork.md at spec c3bc14806 says so: "The upgrade needs at least one registered validator".

Termination: given a candidate, the draws of the upgrade epoch and its lookahead end.

Registration is voluntary, and the draw is a search that no run fact bounds.

So `PqUpgradeDrawsEnd` is a named premise, and it states both.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The premise that stays open -/

/-- The draws of the upgrade to PQ, on the merged state.

For each epoch that the upgrade draws proposers for, a validator registered on the merged state,
unslashed, is active as the upgrade leaves it (`PqUpgradeReady`).

Given one, and the size and cap of the upgraded registry, the draws of that epoch end.

The upgrade draws on the merged state, so the witness is read there.

A validator whose only registration is a consolidation entry counts in `pqRegisteredIndices pre`.

The merge drops that entry, so the upgrade exits it. -/
def PqUpgradeDrawsEnd (pre : BeaconState preset .hegota) : Prop :=
  ∀ m, mergeConsolidationRegistrations pre = .ok m →
    PqUpgradeReady m ∧
    ∀ delay out, computeValidators delay m = .ok out →
      ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
        -- A registered, unslashed validator is active in the epoch, as the upgrade leaves it.
        (∃ (i : Nat) (v : Validator), m.validators.data[i]? = some v ∧
          (pqRegisteredIndices m).contains i = true ∧ v.slashed = false ∧
          isActiveValidator (computeRegisteredValidator m v)
            (getCurrentEpoch m + offset.toUInt64) = true) →
        -- No effective balance is above the cap of the draw.
        --
        -- The registry holds at most `2^40` validators.
        (∀ validator ∈ out, validator.effectiveBalance.toNat ≤ drawCap preset .pq) →
        out.size ≤ 2 ^ 40 →
        ∀ post : BeaconState preset .pq, post.validators.data = out →
          post.randaoMixes.elements = m.randaoMixes.elements →
          (post.validatorPqRegistrations (by decide)).data =
            (m.validatorPqRegistrations (by decide)).data →
          ProposersDrawEnd post (getCurrentEpoch m + offset.toUInt64)

/-- The facts of the preset that the upgrade to PQ reads on a run.

- The largest stored effective balance, in increments, fits a `Uint16`.
- The attester records, at most `MAX_ACTIVE_VALIDATORS` of the cap, total below `2^64`.

Each is proved for mainnet and minimal. -/
structure PqUpgradePreset (preset : Preset) (config : Config) : Prop where
  stored : preset.MAX_EFFECTIVE_BALANCE_PQ / preset.EFFECTIVE_BALANCE_INCREMENT < 2 ^ 16
  total : config.MAX_ACTIVE_VALIDATORS.toNat * preset.MAX_EFFECTIVE_BALANCE_PQ.toNat < 2 ^ 64

/-- The mainnet preset and configuration meet the facts of the upgrade to PQ. -/
theorem PqUpgradePreset.mainnet : PqUpgradePreset Preset.mainnet Config.mainnet :=
  ⟨by decide, by decide⟩

/-- The minimal preset and configuration meet the facts of the upgrade to PQ. -/
theorem PqUpgradePreset.minimal : PqUpgradePreset Preset.minimal Config.minimal :=
  ⟨by decide, by decide⟩

/-- The index of each registration is a registered index. -/
theorem pqRegisteredIndices_contains {pre : BeaconState preset .hegota}
    {r : ValidatorPQRegistration}
    (member : r ∈ (pre.validatorPqRegistrations (by decide)).data) :
    (pqRegisteredIndices pre).contains r.validatorIndex.toNat = true := by
  -- A fold of insertions holds its start and the key of each item.
  have grows : ∀ (items : List ValidatorPQRegistration) (start : Std.TreeSet Nat),
      (r.validatorIndex.toNat ∈ start ∨ r ∈ items) →
        r.validatorIndex.toNat ∈
          items.foldl (fun (keys : Std.TreeSet Nat) x => keys.insert x.validatorIndex.toNat)
            start := by
    intro items
    induction items with
    | nil =>
      intro start held
      simpa using held
    | cons x rest ih =>
      intro start held
      apply ih
      rcases held with old | listed
      · exact .inl (Std.TreeSet.mem_insert.mpr (.inr old))
      · rcases List.mem_cons.mp listed with rfl | later
        · exact .inl Std.TreeSet.mem_insert_self
        · exact .inr later
  unfold pqRegisteredIndices
  rw [← Array.foldl_toList]
  exact Std.TreeSet.contains_iff_mem.mpr (grows _ ∅ (.inr (Array.mem_toList_iff.mpr member)))

/-- A sufficient condition on the Heze state for the witness of `PqUpgradeDrawsEnd`.

For each epoch that the upgrade draws for, some validator is active and unslashed, holds a key
entry, and no consolidation entry names it.

The merge keeps its key entry, its activation, its slashing and its exit. -/
theorem PqUpgradeReady.of_keyOnly {pre m : BeaconState preset .hegota}
    (merge : mergeConsolidationRegistrations pre = .ok m)
    (witness : ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat, ∃ (i : Nat) (v : Validator),
      pre.validators.data[i]? = some v ∧
      (∃ r ∈ (pre.validatorPqRegistrations (by decide)).data,
        r.validatorIndex.toNat = i ∧ isPqConsolidation r.pqData = false) ∧
      (∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
        r.validatorIndex.toNat = i → isPqConsolidation r.pqData = false) ∧
      v.slashed = false ∧ isActiveValidator v (getCurrentEpoch pre + offset.toUInt64) = true) :
    PqUpgradeReady m := by
  intro offset within
  obtain ⟨i, v, found, ⟨r, member, named, key⟩, keyOnly, unslashed, active⟩ :=
    witness offset within
  obtain ⟨w, wFound, keep⟩ := (mergeConsolidationRegistrations_positions merge).2.2 i v found
  obtain ⟨w', wFound', exit⟩ :=
    mergeConsolidationRegistrations_exit_of_keyOnly merge keyOnly v found
  obtain rfl := Option.some.inj (wFound.symm.trans wFound')
  refine ⟨i, w, wFound, ?_, keep.2.1.trans unslashed, ?_⟩
  · -- The merge keeps the key entry.
    have kept : r ∈ (m.validatorPqRegistrations (by decide)).data := by
      rw [(mergeConsolidationRegistrations_keeps merge).2.1]
      exact Array.mem_filter.mpr ⟨member, by simp [key]⟩
    exact named ▸ pqRegisteredIndices_contains kept
  · rw [mergeConsolidationRegistrations_epoch merge]
    have act : isActiveValidator w (getCurrentEpoch pre + offset.toUInt64) = true := by
      simp only [isActiveValidator, keep.2.2.1, exit] at active ⊢
      exact active
    -- The upgrade only lowers the activation epoch of a registered validator.
    unfold computeRegisteredValidator
    split
    · simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at act ⊢
      refine ⟨UInt64.le_trans ?_ act.1, act.2⟩
      rw [UInt64.min_def]
      split
      · exact UInt64.le_refl _
      · rename_i h
        exact UInt64.le_of_lt (UInt64.not_le.mp h)
    · exact act

/-! ## Without a registered candidate the upgrade fails -/

/-- A successful upgrade of a merged state is its fields with a lookahead drawn on them.

The fields carry the slot and the validators of `computeValidators`. -/
theorem upgradeToPqMerged_draw {config : Config} {m : BeaconState preset .hegota}
    {mid : BeaconState preset .pq} (ok : upgradeToPqMerged config m = .ok mid) :
    ∃ post : BeaconState preset .pq, ∃ look,
      mid = { post with proposerLookahead := fun _ => look } ∧
      computeValidators config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY m =
        .ok post.validators.data ∧
      post.slot = m.slot ∧
      (post.validatorPqRegistrations (by decide)).data =
        (m.validatorPqRegistrations (by decide)).data ∧
      initializeProposerLookahead post = .ok look := by
  unfold upgradeToPqMerged at ok
  obtain ⟨_, computed, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨_, -, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, -, look, drawn, rfl⟩ := ok
    exact ⟨_, look, rfl, computed, rfl, rfl, drawn⟩
  · simp [liftSsz, Except.mapError, bind, Except.bind] at ok

/-- From PQ, each proposer of an epoch is active, unslashed and registered. -/
theorem getBeaconProposerIndices_registered {post : BeaconState preset .pq} {epoch : Epoch}
    {proposers : Vector ValidatorIndex preset.SLOTS_PER_EPOCH.toNat}
    (computed : getBeaconProposerIndices post epoch = .ok proposers) :
    ∀ proposer ∈ proposers.toList, ∃ validator,
      post.validators.data[proposer.toNat]? = some validator ∧
        isActiveValidator validator epoch = true ∧ validator.slashed = false ∧
        ∃ r ∈ (post.validatorPqRegistrations (by decide)).data,
          r.validatorIndex.toNat = proposer.toNat := by
  unfold getBeaconProposerIndices at computed
  split at computed
  · rename_i pq
    obtain ⟨candidates, candidatesOk, computed⟩ := bind_ok_iff.mp computed
    obtain ⟨seed, -, drawn⟩ := bind_ok_iff.mp computed
    intro proposer member
    exact pqProposerCandidates_spec pq candidatesOk
      (mem_of_computeProposerIndices drawn proposer member)
  · rename_i notPq
    exact absurd (by decide) notPq

/-- A successful upgrade of a merged Heze state draws a proposer of its epoch.

That proposer is a registered, unslashed validator of the merged state, active at the epoch as the
upgrade leaves it.

So with no registered, unslashed validator that is active then, the upgrade fails: the draw has no
candidate and `computeBalanceWeightedSelection` throws `noCandidates`. -/
theorem upgradeToPqMerged_registered_candidate {m : BeaconState preset .hegota}
    {mid : BeaconState preset .pq} (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (ok : upgradeToPqMerged config m = .ok mid) :
    ∃ (i : Nat) (v : Validator), m.validators.data[i]? = some v ∧
      (pqRegisteredIndices m).contains i = true ∧ v.slashed = false ∧
      isActiveValidator (computeRegisteredValidator m v) (getCurrentEpoch m) = true := by
  obtain ⟨post, look, rfl, computed, slot, registrations, drawn⟩ := upgradeToPqMerged_draw ok
  have positive : 0 < preset.SLOTS_PER_EPOCH.toNat := by
    have := UInt64.toNat_inj.not.mpr slots
    simp only [UInt64.toNat_zero] at this
    omega
  -- The first entry of the lookahead is a proposer of the upgrade epoch.
  obtain ⟨epoch, proposers, epochIs, proposersOk, member⟩ :=
    initializeProposerLookahead_drawn drawn 0 (Nat.mul_pos (Nat.succ_pos _) positive)
  have sameEpoch : epoch = getCurrentEpoch m := by
    apply UInt64.toNat_inj.mp
    rw [epochIs, Nat.zero_div, Nat.add_zero]
    simp only [getCurrentEpoch, slot]
  subst sameEpoch
  obtain ⟨w, found, active, unslashed, r, listed, named⟩ :=
    getBeaconProposerIndices_registered proposersOk _ member
  -- The proposer's validator on the upgraded registry comes from one of the merged state.
  obtain ⟨size, each⟩ := computeValidators_spec computed
  obtain ⟨ho, rfl⟩ := Array.getElem?_eq_some_iff.mp found
  have hi : _ < m.validators.data.size := size ▸ ho
  have registered : (pqRegisteredIndices m).contains _ = true :=
    named ▸ pqRegisteredIndices_contains (registrations ▸ listed)
  have same := computeValidators_registered computed (Array.getElem?_eq_getElem hi) registered
  rw [Array.getElem?_eq_getElem ho, Option.some.injEq] at same
  rw [same] at active unslashed
  refine ⟨_, _, Array.getElem?_eq_getElem hi, registered, ?_, active⟩
  -- The upgrade keeps the slashing flag.
  unfold computeRegisteredValidator at unslashed
  split at unslashed <;> exact unslashed

/-- The upgrade to PQ fails when, after the merge, no registered, unslashed validator is active at
the upgrade epoch, as the upgrade leaves it.

The proposer draw of that epoch then has no candidate. -/
theorem upgradeToPq_ne_ok_of_no_candidate {pre : BeaconState preset .hegota}
    (slots : preset.SLOTS_PER_EPOCH ≠ 0)
    (none : ∀ m, mergeConsolidationRegistrations pre = .ok m →
      ∀ (i : Nat) (v : Validator), m.validators.data[i]? = some v →
        (pqRegisteredIndices m).contains i = true → v.slashed = false →
        isActiveValidator (computeRegisteredValidator m v) (getCurrentEpoch m) = false)
    (post : BeaconState preset .pq) : upgradeToPq config pre ≠ .ok post := by
  intro ok
  obtain ⟨m, mid, merge, upgraded, -⟩ := upgradeToPq_merged ok
  obtain ⟨i, v, found, registered, unslashed, active⟩ :=
    upgradeToPqMerged_registered_candidate slots upgraded
  have inactive := none m merge i v found registered unslashed
  exact Bool.false_ne_true (inactive.symm.trans active)

variable {start : RunStart} {budget epochs lastEpoch elapsed : Nat}

/-! ## The draws on the upgraded registry -/

/-- On a run, the proposers of the upgrade epoch and its lookahead are drawable on the registry that
the upgrade gives the merged state, under `PqUpgradeDrawsEnd`.

The merge and the upgrade keep the size of the registry, at most `2^40` on a run.

Before the upgrade each effective balance is at most `MAX_EFFECTIVE_BALANCE_ELECTRA`.

The merge sets a target's at most `MAX_EFFECTIVE_BALANCE_PQ`, the cap of the PQ draw. -/
theorem mergedDraws {pre m : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (shaped : Shaped pre)
    (draws : PqUpgradeDrawsEnd pre) (merge : mergeConsolidationRegistrations pre = .ok m) :
    ∀ delay out, computeValidators delay m = .ok out →
      ∀ post : BeaconState preset .pq, post.validators.data = out →
        post.randaoMixes.elements = m.randaoMixes.elements →
        (post.validatorPqRegistrations (by decide)).data =
          (m.validatorPqRegistrations (by decide)).data →
        ∀ offset ≤ preset.MIN_SEED_LOOKAHEAD.toNat,
          ProposersDrawable post (getCurrentEpoch pre + offset.toUInt64) := by
  intro delay out outOk post validators mixes registrations offset within
  have epoch := mergeConsolidationRegistrations_epoch merge
  obtain ⟨live, drawn⟩ := draws m merge
  obtain ⟨mergedSize, -, mergedCapped⟩ := mergeConsolidationRegistrations_keeps merge
  have size := (computeValidators_spec outOk).1
  have few : out.size ≤ 2 ^ 40 := by
    rw [size, mergedSize]
    exact holds.size_le.trans conditions.load.2.2
  -- Each effective balance of the Heze state is at most the cap of a compounding validator.
  have cap : ∀ v ∈ pre.validators.data,
      v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
    intro v member
    have bounded := shaped.le_drawCap_of_electra (by decide) (by decide)
      conditions.caps.compounding v member
    have notPq : ¬Fork.pq ≤ Fork.hegota := by decide
    simp only [drawCap, (by decide : Fork.pectra ≤ Fork.hegota), ↓reduceIte, drawMax, notPq]
      at bounded
    exact UInt64.le_iff_toNat_le.mpr (bounded.trans (UInt64.le_iff_toNat_le.mp conditions.caps.pq))
  -- The upgrade keeps each effective balance, so the cap of the PQ draw holds.
  have capped : ∀ validator ∈ out, validator.effectiveBalance.toNat ≤ drawCap preset .pq := by
    intro validator member
    obtain ⟨i, ho, rfl⟩ := Array.getElem_of_mem member
    have hi : i < m.validators.data.size := size ▸ ho
    rw [(computeValidators_kept outOk i hi ho).2.2.1]
    have := UInt64.le_iff_toNat_le.mp (mergedCapped cap _ (Array.getElem_mem hi))
    simp only [drawCap, (by decide : Fork.pectra ≤ Fork.pq), ↓reduceIte, drawMax,
      (by decide : Fork.pq ≤ Fork.pq)]
    exact this
  have ends := drawn delay out outOk offset within (live offset within) capped few post
    validators mixes registrations
  rw [epoch] at ends
  exact ⟨validators ▸ few, ends⟩


/-! ## The upgrade on a run -/

/-- On a run, the upgrade to PQ succeeds at a due Heze state.

Each fact it reads is a fact of the run or of the preset.

The draws of the upgrade are the one premise, `PqUpgradeDrawsEnd`: registration is voluntary, and
without a registered candidate the upgrade fails (`upgradeToPq_ne_ok_of_no_candidate`). -/
theorem upgradeToPq_exists_ok_of_run_draws {pre : BeaconState preset .hegota}
    (conditions : RunConditions preset config start budget epochs lastEpoch)
    (holds : RunBounded config start budget elapsed pre) (shaped : Shaped pre)
    (counted : elapsed ≤ epochs) (ended : (getCurrentEpoch pre).toNat ≤ lastEpoch)
    (registered : RegisteredValidatorsEligible pre (by decide))
    (facts : PqUpgradePreset preset config) (draws : PqUpgradeDrawsEnd pre) :
    ∃ post, upgradeToPq config pre = .ok post := by
  have sizeLe := holds.size_le
  have load := conditions.load
  have supplyLe := holds.supply.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ counted) _)
  have supplyRoom := conditions.supplyRoom
  have epochRoomC := conditions.epochRoom
  have slotRoomC := conditions.slotRoom
  have delayRoom := conditions.pqDelayRoom
  have slots : preset.SLOTS_PER_EPOCH ≠ 0 := fun zero => by
    have := conditions.slots
    simp [zero] at this
  -- The slots of the epochs to draw for fit 64 bits.
  have slotMul : ((getCurrentEpoch pre).toNat + preset.MIN_SEED_LOOKAHEAD.toNat + 1) *
      preset.SLOTS_PER_EPOCH.toNat ≤
      (lastEpoch + preset.MIN_SEED_LOOKAHEAD.toNat + 2) * preset.SLOTS_PER_EPOCH.toNat :=
    Nat.mul_le_mul_right _ (by omega)
  -- The exit ceiling at the last epoch is past the last epoch and the longest lookahead.
  have room : (getCurrentEpoch pre).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat < 2 ^ 64 := by
    have first := conditions.firstStart
    have exitRoom := conditions.exitRoom
    have step : 1 ≤ start.exitStep preset budget := Nat.le_add_left _ _
    have grown : start.ceiling + epochs ≤ start.ceilingAt preset budget epochs := by
      unfold RunStart.ceilingAt
      have := Nat.le_mul_of_pos_right epochs step
      omega
    omega
  -- Each effective balance of the Heze state is at most the cap of a compounding validator.
  have cap : ∀ v ∈ pre.validators.data, v.effectiveBalance ≤ preset.MAX_EFFECTIVE_BALANCE_PQ := by
    intro v member
    have bounded := shaped.le_drawCap_of_electra (by decide) (by decide)
      conditions.caps.compounding v member
    have notPq : ¬Fork.pq ≤ Fork.hegota := by decide
    simp only [drawCap, (by decide : Fork.pectra ≤ Fork.hegota), ↓reduceIte, drawMax, notPq]
      at bounded
    exact UInt64.le_iff_toNat_le.mpr (bounded.trans (UInt64.le_iff_toNat_le.mp conditions.caps.pq))
  refine upgradeToPq_exists_ok_of_capped slots conditions.positive.increment facts.stored
    shaped.balancesMatch (by omega)
    (fun r member => by
      obtain ⟨v, found, -⟩ := registered r member
      exact (Array.getElem?_eq_some_iff.mp found).1)
    (by omega) (by omega) conditions.ptcPq (by omega) conditions.lookahead (by omega)
    (fun m merge => mergedDraws conditions holds shaped draws merge) cap facts.total room
    conditions.configPositive.churnGloas

/-! ## The context of a run at a due Heze state -/

/-- The facts that a run has at a Heze state where the upgrade to PQ is due.

Some conditions of a run hold, and the state keeps the bounds of a run within them.

The state keeps its shape, and each registered validator is eligible.

They do not name the start of the run, so a run of any start reads the same context. -/
def PqUpgradeContext (config : Config) (pre : BeaconState preset .hegota) : Prop :=
  ∃ (start : RunStart) (budget epochs lastEpoch elapsed : Nat),
    RunConditions preset config start budget epochs lastEpoch ∧
    RunBounded config start budget elapsed pre ∧ elapsed ≤ epochs ∧
    (getCurrentEpoch pre).toNat ≤ lastEpoch ∧ Shaped pre ∧
    RegisteredValidatorsEligible pre (by decide)

/-- In the context of a run, the upgrade to PQ succeeds when its draws end. -/
theorem upgradeToPq_exists_ok_of_context {pre : BeaconState preset .hegota}
    (pq : PqUpgradePreset preset config) (context : PqUpgradeContext config pre)
    (draws : PqUpgradeDrawsEnd pre) : ∃ post, upgradeToPq config pre = .ok post := by
  obtain ⟨_, _, _, _, _, conditions, holds, counted, ended, shaped, registered⟩ := context
  exact upgradeToPq_exists_ok_of_run_draws conditions holds shaped counted ended registered pq
    draws

end EthLib.Consensus
