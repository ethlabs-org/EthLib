module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.RegisteredEligible
import EthLib.Consensus.Proofs.Transition.PendingDepositActivity
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts

/-!
# Proofs: next-epoch activity and the registry, across and after the upgrade to Izar

Along a run, activity up to its start's fixed epoch is kept, or ended by an exit at the Izar epoch.

A run that does not cross the upgrade keeps activity up to the fixed epoch.

It also preserves the assigned activation and exit epochs at existing indices.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}

/-! ## Activity kept, or ended by an exit that fell -/

/-- Activity in each epoch up to `bound`, kept, or ended by an exit that fell to `fall`.

A position active in such an epoch may become inactive there only by an exit at `fall`.

Then `fall` is at or before that epoch, and the validator at the position later exits at `fall`. -/
def ActiveKeptTo {post : Base.Fork} (fall bound : Epoch) (state : BeaconState preset fork)
    (after : BeaconState preset post) : Prop :=
  ∀ epoch ≤ bound, ∀ position,
    isActiveAt after epoch position = isActiveAt state epoch position ∨
      (fall ≤ epoch ∧ isActiveAt state epoch position = true ∧
        ∃ later, after.validators.data[position]? = some later ∧ later.exitEpoch = fall)

/-- Activity kept exactly is kept up to a fall. -/
theorem ActiveKept.activeKeptTo {post : Base.Fork} {bound : Epoch}
    {state : BeaconState preset fork} {after : BeaconState preset post}
    (kept : ActiveKept bound state after) (fall : Epoch) : ActiveKeptTo fall bound state after :=
  fun epoch le position => .inl (kept epoch le position)

theorem ActiveKeptTo.mono {post : Base.Fork} {fall bound lower : Epoch}
    {state : BeaconState preset fork} {after : BeaconState preset post}
    (kept : ActiveKeptTo fall bound state after) (le : lower ≤ bound) :
    ActiveKeptTo fall lower state after :=
  fun epoch below position => kept epoch (UInt64.le_trans below le) position

/-- A validator that exits at an epoch is inactive in every later epoch. -/
private theorem isActiveAt_false_of_exit {post : Base.Fork} {after : BeaconState preset post}
    {position : Nat} {later : Validator} {fall epoch : Epoch}
    (found : after.validators.data[position]? = some later) (exit : later.exitEpoch = fall)
    (late : fall ≤ epoch) : isActiveAt after epoch position = false := by
  simp only [isActiveAt, found, Option.map_some, Option.getD_some, isActiveValidator, exit,
    Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt64.not_lt]
  exact .inr late

/-- No position becomes active in an epoch up to the bound. -/
theorem ActiveKeptTo.active_of_active {post : Base.Fork} {fall bound epoch : Epoch}
    {state : BeaconState preset fork} {after : BeaconState preset post}
    (kept : ActiveKeptTo fall bound state after) (le : epoch ≤ bound) (position : Nat)
    (active : isActiveAt after epoch position = true) : isActiveAt state epoch position = true := by
  rcases kept epoch le position with same | ⟨-, before, -⟩
  · exact same ▸ active
  · exact before

/-- In an epoch before the fall, activity up to the bound is kept exactly. -/
theorem ActiveKeptTo.eq_of_lt {post : Base.Fork} {fall bound epoch : Epoch}
    {state : BeaconState preset fork} {after : BeaconState preset post}
    (kept : ActiveKeptTo fall bound state after) (le : epoch ≤ bound) (early : epoch < fall)
    (position : Nat) : isActiveAt after epoch position = isActiveAt state epoch position :=
  (kept epoch le position).resolve_right fun ⟨late, _⟩ => UInt64.not_le.mpr early late

/-- An exact step, then a step up to a fall, is a step up to the fall. -/
theorem ActiveKept.trans_activeKeptTo {middle post : Base.Fork} {fall bound : Epoch}
    {first : BeaconState preset fork} {second : BeaconState preset middle}
    {third : BeaconState preset post} (one : ActiveKept bound first second)
    (two : ActiveKeptTo fall bound second third) : ActiveKeptTo fall bound first third := by
  intro epoch le position
  rw [← one epoch le position]
  exact two epoch le position

/-- Two steps up to a fall are one, when the second keeps or lowers each assigned exit to the fall.

A validator whose exit fell in the first step keeps that exit in the second. -/
theorem ActiveKeptTo.trans {middle post : Base.Fork} {fall bound : Epoch}
    {first : BeaconState preset fork} {second : BeaconState preset middle}
    {third : BeaconState preset post} (one : ActiveKeptTo fall bound first second)
    (two : ActiveKeptTo fall bound second third) (life : RegistryLifecycleTo fall second third) :
    ActiveKeptTo fall bound first third := by
  intro epoch le position
  rcases one epoch le position with same | ⟨late, active, w, found, exit⟩
  · rw [← same]
    exact two epoch le position
  · -- The exit fell in the first step, so the validator is inactive after it.
    have inactive := isActiveAt_false_of_exit found exit late
    -- An active validator's exit is after the epoch, so the fall is not the far future.
    have notFar : w.exitEpoch ≠ FAR_FUTURE_EPOCH := by
      obtain ⟨v, vFound, vActive⟩ := isActiveAt_eq_true_iff.mp active
      simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at vActive
      have bounded := UInt64.lt_iff_toNat_lt.mp (UInt64.lt_of_le_of_lt late vActive.2)
      have small := v.exitEpoch.toNat_lt
      intro far
      rw [exit] at far
      rw [far] at bounded
      change (2 ^ 64 - 1 : Nat) < v.exitEpoch.toNat at bounded
      omega
    obtain ⟨u, uFound, step⟩ := life.validators position w found
    -- The second step keeps that exit.
    have kept : u.exitEpoch = fall := by
      rcases step.exitEpoch notFar with same | ⟨again, -⟩
      · exact same.trans exit
      · exact absurd (exit ▸ again) (UInt64.lt_irrefl _)
    exact .inr ⟨late, active, u, uFound, kept⟩

/-! ## The upgrade to Izar -/

/-- The earlier of an epoch and a bound is the epoch, or the bound from after it. -/
private theorem min_lowered_epoch (a bound : Epoch) :
    min a bound = a ∨ (bound < a ∧ min a bound = bound) := by
  rw [UInt64.min_def]
  split
  · exact .inl rfl
  · rename_i high
    exact .inr ⟨UInt64.not_le.mp high, rfl⟩

/-- The upgrade from Heze to Izar keeps each validator's activation epoch.

It keeps its exit epoch, or sets it to the upgrade epoch at or before it. -/
theorem upgradeNext_epochs_of_pq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (pq : .pq ≤ post.val.fork) {i : Nat}
    {v w : Validator} (before : pre.state.validators.data[i]? = some v)
    (later : post.val.state.validators.data[i]? = some w) :
    w.activationEpoch = v.activationEpoch ∧
      (w.exitEpoch = v.exitEpoch ∨
        (w.exitEpoch = getCurrentEpoch pre.state ∧ getCurrentEpoch pre.state ≤ v.exitEpoch)) := by
  obtain ⟨state, rfl, -, -, dates⟩ := upgradeNext_validators_of_pq computed pq
  obtain ⟨-, -, activation, exit, -⟩ := dates i v w before later
  refine ⟨activation, ?_⟩
  rw [exit]
  by_cases legacy : IzarUpgrade.legacy v w = true
  · simp only [legacy, ↓reduceIte]
    unfold legacyValidatorExit
    by_cases slashed : v.slashed = true
    · simp [slashed]
    by_cases withdrawn : v.withdrawableEpoch < getCurrentEpoch state
    · simp [slashed, withdrawn]
    by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
    · -- With no exit, the validator exits at the upgrade epoch.
      have reached : getCurrentEpoch state ≤ FAR_FUTURE_EPOCH := by
        rw [UInt64.le_iff_toNat_le]
        have := (getCurrentEpoch state).toNat_lt
        change _ ≤ 2 ^ 64 - 1
        omega
      simp [slashed, withdrawn, far, reached]
    · -- An assigned exit stays, or comes forward to the upgrade epoch.
      simp only [slashed, withdrawn, far, Bool.false_eq_true, ↓reduceIte]
      rcases min_lowered_epoch v.exitEpoch (getCurrentEpoch state) with same | ⟨late, lowered⟩
      · exact .inl same
      · exact .inr ⟨lowered, UInt64.le_of_lt late⟩
  · simp [legacy]

/-- The upgrade from Heze to Izar keeps activity in each epoch.

Or it ends it by an exit at the upgrade epoch. -/
theorem activeKeptTo_upgradeNext_pq {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (pq : .pq ≤ post.val.fork)
    (bound : Epoch) :
    ActiveKeptTo (getCurrentEpoch pre.state) bound pre.state post.val.state := by
  have epochs := fun {i v w} (before : pre.state.validators.data[i]? = some v)
    (later : post.val.state.validators.data[i]? = some w) =>
    upgradeNext_epochs_of_pq computed pq before later
  have fresh := fun {i w} (new : pre.state.validators.data.size ≤ i)
    (later : post.val.state.validators.data[i]? = some w) =>
    upgradeNext_new_of_pq computed pq new later
  obtain ⟨state, rfl, -, size, -⟩ := upgradeNext_validators_of_pq computed pq
  intro epoch _ position
  cases found : state.validators.data[position]? with
  | none =>
    -- A validator that the upgrade adds there never activates.
    refine .inl ?_
    cases later : post.val.state.validators.data[position]? with
    | none => simp only [isActiveAt, found, later, Option.map_none, Option.getD_none]
    | some w =>
      have far := (fresh (Array.getElem?_eq_none_iff.mp found) later).2.2.1
      simp only [isActiveAt, found, later, Option.map_none, Option.getD_none, Option.map_some,
        Option.getD_some]
      exact active_false_of_far (fork := .pq) far
  | some v =>
    have inside : position < post.val.state.validators.data.size :=
      Nat.lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp found).1 size.1
    have later := Array.getElem?_eq_getElem inside
    obtain ⟨activation, exit⟩ := epochs found later
    simp only [isActiveAt, found, later, Option.map_some, Option.getD_some, isActiveValidator,
      activation]
    rcases exit with same | ⟨fell, low⟩
    · exact .inl (by rw [same])
    · by_cases late : getCurrentEpoch state ≤ epoch
      · -- From the upgrade epoch on, the validator is inactive after the upgrade.
        by_cases active : (v.activationEpoch ≤ epoch && epoch < v.exitEpoch) = true
        · exact .inr ⟨late, active, _, rfl, fell⟩
        · refine .inl ?_
          simp only [Bool.not_eq_true] at active
          rw [active, fell]
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt64.not_lt]
          exact .inr late
      · -- Before the upgrade epoch, both exits are after the epoch.
        have early := UInt64.not_le.mp late
        refine .inl ?_
        rw [fell]
        simp only [early, UInt64.lt_of_lt_of_le early low, decide_true]

/-! ## Chains across the upgrade

Each step keeps activity up to its fixed epoch, the current epoch plus `MAX_SEED_LOOKAHEAD`.

The upgrade to Izar is the exception: it keeps every activation, but may lower an exit to its epoch.
-/

/-- One step of a chain keeps activity up to the fixed epoch of its start.

Or it ends that activity by an exit that falls to the Izar fork epoch.

Only the upgrade to Izar lowers an exit, and it is due at the Izar fork epoch. -/
theorem ChainStep.activeKeptTo {first last : ForkedBeaconState preset}
    (step : ChainStep config checks first last) :
    ActiveKeptTo config.IZAR_FORK_EPOCH (activityFixedEpoch first.state) first.state
      last.state := by
  by_cases pq : .izar ≤ first.fork
  · exact (step.activeKept_of_pq pq).activeKeptTo _
  by_cases early : last.fork < .izar
  · exact (step.activeKept_of_beforePq early).activeKeptTo _
  -- The step crosses into Izar, so it is a slot step whose upgrades reach Izar.
  cases step with
  | block => exact absurd (Nat.lt_of_not_le pq) early
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have rest := processUpgrades_induction_due (forked := ⟨first.fork, advanced⟩)
      (property := fun post =>
        (post.fork < .izar → ActiveKept (activityFixedEpoch advanced) advanced post.state) ∧
        ActiveKeptTo config.IZAR_FORK_EPOCH (activityFixedEpoch advanced) advanced post.state ∧
        post.state.slot = advanced.slot)
      (fun {pre post} due ⟨exact, upTo', sameSlot⟩ stepOk => by
        have epoch : activityFixedEpoch pre.state = activityFixedEpoch advanced :=
          activityFixedEpoch_eq_of_slot sameSlot
        have frame := upgradeFrame_upgradeNext stepOk
        by_cases started : .izar ≤ pre.fork
        · -- From Izar the upgrade to PQ carries the registry.
          have same := ActiveKept.of_validators (upgradeNext_validators_of_izar_le stepOk started)
            (activityFixedEpoch advanced)
          exact ⟨fun beforeIzar => absurd (Nat.lt_trans post.2 beforeIzar)
              (Nat.not_lt_of_le started), upTo'.trans (same.activeKeptTo _)
              ((RegistryLifecycle.of_data
                (upgradeNext_validators_of_izar_le stepOk started)).lifecycleTo _),
            frame.slot.trans sameSlot⟩
        -- Before Izar, activity up to the upgrade is kept exactly.
        have upTo := exact (Nat.lt_of_not_le started)
        refine ⟨fun beforeIzar => upTo.trans (epoch ▸ activeKept_upgradeNext stepOk beforeIzar), ?_,
          frame.slot.trans sameSlot⟩
        by_cases late : .izar ≤ post.val.fork
        · -- The upgrade from Heze goes straight to PQ, at the Izar fork epoch.
          have pq := upgradeNext_pq_of_izar_le stepOk late
          obtain ⟨heze, -, rfl, -, -⟩ := upgradeNext_toPq stepOk pq
          have epochIzar := upgradeDue_izar_epoch due
          exact upTo.trans_activeKeptTo (epochIzar ▸ activeKeptTo_upgradeNext_pq stepOk pq _)
        · exact (upTo.trans (epoch ▸ activeKept_upgradeNext stepOk
            (Nat.lt_of_not_le late))).activeKeptTo _)
      ⟨fun _ => ActiveKept.refl _ _, (ActiveKept.refl _ _).activeKeptTo _, rfl⟩ upgrades
    -- The slot moves on by one, so the fixed epoch of the slot step is at least that of its start.
    have fixed : activityFixedEpoch first.state ≤ activityFixedEpoch advanced := by
      have sum := advanceSlot_slot slotOk
      apply activityFixedEpoch_mono
      apply UInt64.le_iff_toNat_le.mpr
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, sum]
      exact Nat.div_le_div_right (Nat.le_succ _)
    exact (activeKept_advanceSlot slotOk).trans_activeKeptTo (rest.2.1.mono fixed)

/-- A run of steps of a chain keeps activity up to the fixed epoch of its start, at every fork.

Or it ends that activity by an exit that falls to the Izar fork epoch.

So no validator becomes active in an epoch up to that bound.

Activity in an epoch before the Izar fork epoch is kept exactly. -/
theorem activeKept_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last) :
    ActiveKeptTo config.IZAR_FORK_EPOCH (activityFixedEpoch first.state) first.state
      last.state := by
  suffices both : ActiveKeptTo config.IZAR_FORK_EPOCH (activityFixedEpoch first.state) first.state
      last.state ∧ RegistryLifecycleTo config.IZAR_FORK_EPOCH first.state last.state from both.1
  induction steps using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨(ActiveKept.refl _ _).activeKeptTo _, (RegistryLifecycle.refl _).lifecycleTo _⟩
  | head step rest more =>
    obtain ⟨active, life⟩ := more
    exact ⟨step.activeKeptTo.trans
        (active.mono (activityFixedEpoch_mono step.currentEpoch_le)) life,
      (RegistryLifecycleTo.chainStep step).trans life⟩

/-- A run of steps of a chain inside one fork keeps activity up to the fixed epoch of its start.

It meets no upgrade to Izar, so no fork guard is needed. -/
theorem activeKept_of_chainSteps_of_fork_eq {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (same : first.fork = last.fork) :
    ActiveKept (activityFixedEpoch first.state) first.state last.state := by
  by_cases pq : .izar ≤ first.fork
  · exact activeKept_of_chainSteps_of_pq steps pq
  · exact activeKept_of_chainSteps_of_beforePq steps (same ▸ Nat.lt_of_not_le pq)

/-- A run keeps activity up to the fixed epoch of its start.

Or it ends that activity by an exit that falls to the Izar fork epoch. -/
theorem Run.activeKeptTo {first last : ForkedBeaconState preset}
    (run : Run config checks first last) :
    ActiveKeptTo config.IZAR_FORK_EPOCH (activityFixedEpoch first.state) first.state last.state :=
  activeKept_of_chainSteps run.chainSteps

/-! ## The registry across and after the upgrade -/

/-- A run inside one fork keeps the assigned epochs of every existing registry entry.

It meets no upgrade to Izar, so no fork guard is needed. -/
theorem Run.registryLifecycle_of_fork_eq {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (same : first.fork = last.fork) :
    RegistryLifecycle first.state last.state := by
  by_cases pq : .izar ≤ first.fork
  · exact run.registryLifecycle_of_pq pq
  · exact run.registryLifecycle (same ▸ Nat.lt_of_not_le pq)

/-- A run keeps each assigned epoch, or lowers it to the Izar fork epoch from after it.

It lowers one only when it crosses the upgrade to Izar.

A run that ends before Izar, or starts at PQ, keeps each assigned epoch exactly. -/
theorem Run.registryLifecycle_cases {first last : ForkedBeaconState preset}
    (run : Run config checks first last) :
    RegistryLifecycleTo config.IZAR_FORK_EPOCH first.state last.state ∧
      (last.fork < .izar ∨ .izar ≤ first.fork → RegistryLifecycle first.state last.state) :=
  ⟨run.registryLifecycleTo, fun
    | .inl early => run.registryLifecycle early
    | .inr pq => run.registryLifecycle_of_pq pq⟩

end EthLib.Consensus
