module

public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
public import EthLib.Consensus.Proofs.Transition.RegisteredEligible
import EthLib.Consensus.Proofs.Transition.UpgradeMergeFacts

/-!
# Proofs: next-epoch activity and the registry, across and after the upgrade to PQ

Along a run, activity up to its start's fixed epoch is kept, or ended by an exit at the PQ epoch.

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

/-! ## The upgrade to PQ -/

/-- The upgrade to PQ keeps each validator's activation epoch.

It keeps its exit epoch, or sets it to the upgrade epoch at or before it.

Each registered validator must have no exit. -/
theorem upgradeToPq_epochs {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (ok : upgradeToPq config pre = .ok post)
    (registered : RegisteredValidatorsEligible.Eligible pre (by decide)) {i : Nat}
    {v w : Validator} (before : pre.validators.data[i]? = some v)
    (later : post.validators.data[i]? = some w) :
    w.activationEpoch = v.activationEpoch ∧
      (w.exitEpoch = v.exitEpoch ∨
        (w.exitEpoch = getCurrentEpoch pre ∧ getCurrentEpoch pre ≤ v.exitEpoch)) := by
  constructor
  · -- The merge, the roles and the keys each keep the activation epoch.
    obtain ⟨merged, -, merge, -, -⟩ := upgradeToPq_merged ok
    obtain ⟨-, roles⟩ := computeValidators_spec (upgradeToPq_validators ok merge)
    obtain ⟨x, xFound, keep⟩ := (mergeConsolidationRegistrations_positions merge).2.2 i v before
    obtain ⟨inMerged, rfl⟩ := Array.getElem?_eq_some_iff.mp xFound
    obtain ⟨inPost, rfl⟩ := Array.getElem?_eq_some_iff.mp later
    obtain ⟨u, role, eq⟩ := roles i inMerged inPost
    rw [eq, upgradeSweepThreshold_activationEpoch,
      upgradePqKeys_activationEpoch, upgradePqValidator_activationEpoch role]
    exact keep.2.2.1
  · by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
    · -- With no exit, the validator gets none, or exits at the upgrade epoch.
      rcases upgradeToPq_exit_of_far ok before later far with none | fell
      · exact .inl (none.trans far.symm)
      · refine .inr ⟨fell, ?_⟩
        rw [far, UInt64.le_iff_toNat_le]
        have := (getCurrentEpoch pre).toNat_lt
        change _ ≤ 2 ^ 64 - 1
        omega
    · -- An assigned exit is kept, or lowered to the upgrade epoch from after it.
      obtain ⟨u, uFound, life⟩ := (registryLifecycleTo_upgradeToPq ok registered).validators i v
        before
      obtain rfl := Option.some.inj (uFound.symm.trans later)
      rcases life.exitEpoch far with same | ⟨late, lowered⟩
      · exact .inl same
      · exact .inr ⟨lowered, UInt64.le_of_lt late⟩

/-- The upgrade to PQ keeps activity in every epoch, or ends it by an exit at the upgrade epoch. -/
theorem activeKeptTo_upgradeToPq {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToPq config pre = .ok post)
    (registered : RegisteredValidatorsEligible.Eligible pre (by decide)) (bound : Epoch) :
    ActiveKeptTo (getCurrentEpoch pre) bound pre post := by
  intro epoch _ position
  have size := upgradeToPq_validators_size ok
  cases found : pre.validators.data[position]? with
  | none =>
    -- The registry keeps its size, so the position holds no validator after it either.
    have none : post.validators.data[position]? = none := by
      rw [Array.getElem?_eq_none_iff] at found ⊢
      omega
    exact .inl (by simp only [isActiveAt, found, none, Option.map_none, Option.getD_none])
  | some v =>
    have inside : position < post.validators.data.size :=
      size ▸ (Array.getElem?_eq_some_iff.mp found).1
    have later := Array.getElem?_eq_getElem inside
    obtain ⟨activation, exit⟩ := upgradeToPq_epochs ok registered found later
    simp only [isActiveAt, found, later, Option.map_some, Option.getD_some, isActiveValidator,
      activation]
    rcases exit with same | ⟨fell, low⟩
    · exact .inl (by rw [same])
    · by_cases late : getCurrentEpoch pre ≤ epoch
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

The upgrade to PQ is the exception: it keeps every activation, but may lower an exit to its epoch.
-/

/-- One step of a chain keeps activity up to the fixed epoch of its start.

Or it ends that activity by an exit that falls to the PQ fork epoch.

Only the upgrade to PQ lowers an exit, and it is due at the PQ fork epoch. -/
theorem ChainStep.activeKeptTo {first last : ForkedBeaconState preset}
    (step : ChainStep config checks first last)
    -- At Heze, each registered validator has no exit, so a consolidation source had none.
    (registered : ∀ (heze : .hegota ≤ first.fork) (before : first.fork < .pq),
      RegisteredValidatorsEligible first.state ⟨heze, before⟩) :
    ActiveKeptTo config.PQ_FORK_EPOCH (activityFixedEpoch first.state) first.state last.state := by
  by_cases pq : .pq ≤ first.fork
  · exact (step.activeKept_of_pq pq).activeKeptTo _
  by_cases early : last.fork < .pq
  · exact (step.activeKept_of_beforePq early).activeKeptTo _
  -- The step crosses into PQ, so it is a slot step whose upgrades reach PQ.
  cases step with
  | block => exact absurd (Nat.lt_of_not_le pq) early
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    have rest := processUpgrades_induction_due (forked := ⟨first.fork, advanced⟩)
      (property := fun post =>
        (post.fork < .pq → ActiveKept (activityFixedEpoch advanced) advanced post.state) ∧
        ActiveKeptTo config.PQ_FORK_EPOCH (activityFixedEpoch advanced) advanced post.state ∧
        (∀ (heze : .hegota ≤ post.fork) (before : post.fork < .pq),
          RegisteredValidatorsEligible post.state ⟨heze, before⟩) ∧
        post.state.slot = advanced.slot)
      (fun {pre post} due ⟨exact, _, held, sameSlot⟩ stepOk => by
        -- No upgrade starts at PQ, so activity up to the upgrade is kept exactly.
        have upTo := exact (fork_lt_pq_of_upgradeNext stepOk)
        have epoch : activityFixedEpoch pre.state = activityFixedEpoch advanced :=
          activityFixedEpoch_eq_of_slot sameSlot
        have frame := upgradeFrame_upgradeNext stepOk
        refine ⟨fun beforePq => upTo.trans (epoch ▸ activeKept_upgradeNext stepOk beforePq), ?_,
          fun heze before => upgradeNext_registeredEligible stepOk heze before,
          frame.slot.trans sameSlot⟩
        by_cases late : .pq ≤ post.val.fork
        · obtain ⟨heze, upgraded, rfl, reached, upgradeOk⟩ := upgradeNext_toPq stepOk late
          have epochPq := upgradeDue_pq_epoch due
          rw [reached]
          exact upTo.trans_activeKeptTo (epochPq ▸ activeKeptTo_upgradeToPq upgradeOk
            (held (Nat.le_refl _) (show Fork.hegota < .pq by decide)).eligible _)
        · exact (upTo.trans (epoch ▸ activeKept_upgradeNext stepOk
            (Nat.lt_of_not_le late))).activeKeptTo _)
      ⟨fun _ => ActiveKept.refl _ _, (ActiveKept.refl _ _).activeKeptTo _,
        fun heze before => advanceSlot_registeredEligible slotOk (registered heze before),
        rfl⟩ upgrades
    -- The slot moves on by one, so the fixed epoch of the slot step is at least that of its start.
    have fixed : activityFixedEpoch first.state ≤ activityFixedEpoch advanced := by
      have sum := advanceSlot_slot slotOk
      apply activityFixedEpoch_mono
      apply UInt64.le_iff_toNat_le.mpr
      rw [getCurrentEpoch_toNat, getCurrentEpoch_toNat, sum]
      exact Nat.div_le_div_right (Nat.le_succ _)
    exact (activeKept_advanceSlot slotOk).trans_activeKeptTo (rest.2.1.mono fixed)

/-- A run of steps of a chain keeps activity up to the fixed epoch of its start, at every fork.

Or it ends that activity by an exit that falls to the PQ fork epoch.

So no validator becomes active in an epoch up to that bound.

Activity in an epoch before the PQ fork epoch is kept exactly. -/
theorem activeKept_of_chainSteps {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    -- At Heze, each registered validator has no exit, so a consolidation source had none.
    (registered : ∀ (heze : .hegota ≤ first.fork) (before : first.fork < .pq),
      RegisteredValidatorsEligible first.state ⟨heze, before⟩) :
    ActiveKeptTo config.PQ_FORK_EPOCH (activityFixedEpoch first.state) first.state last.state := by
  suffices both : ActiveKeptTo config.PQ_FORK_EPOCH (activityFixedEpoch first.state) first.state
      last.state ∧ RegistryLifecycleTo config.PQ_FORK_EPOCH first.state last.state from both.1
  induction steps using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨(ActiveKept.refl _ _).activeKeptTo _, (RegistryLifecycle.refl _).lifecycleTo _⟩
  | head step rest more =>
    obtain ⟨active, life⟩ := more (step.registeredEligible registered)
    exact ⟨(step.activeKeptTo registered).trans
        (active.mono (activityFixedEpoch_mono step.currentEpoch_le)) life,
      (RegistryLifecycleTo.chainStep step registered).trans life⟩

/-- A run of steps of a chain inside one fork keeps activity up to the fixed epoch of its start.

It meets no upgrade to PQ, so no fork guard is needed. -/
theorem activeKept_of_chainSteps_of_fork_eq {first last : ForkedBeaconState preset}
    (steps : Relation.ReflTransGen (ChainStep config checks) first last)
    (same : first.fork = last.fork) :
    ActiveKept (activityFixedEpoch first.state) first.state last.state := by
  by_cases pq : .pq ≤ first.fork
  · exact activeKept_of_chainSteps_of_pq steps pq
  · exact activeKept_of_chainSteps_of_beforePq steps (same ▸ Nat.lt_of_not_le pq)

/-- A run from where a run from genesis ends keeps activity up to the fixed epoch of its start.

Or it ends that activity by an exit that falls to the PQ fork epoch.

`Run.registeredEligible` gives the eligibility of the registered validators at Heze. -/
theorem Run.activeKeptTo_of_genesis {g first last : ForkedBeaconState preset}
    (run : Run config checks first last) (shared : Run config checks g first)
    (genesis : Genesis config checks g) :
    ActiveKeptTo config.PQ_FORK_EPOCH (activityFixedEpoch first.state) first.state last.state :=
  activeKept_of_chainSteps run.chainSteps (shared.registeredEligible genesis)

/-! ## The registry across and after the upgrade -/

/-- A run inside one fork keeps the assigned epochs of every existing registry entry.

It meets no upgrade to PQ, so no fork guard is needed. -/
theorem Run.registryLifecycle_of_fork_eq {first last : ForkedBeaconState preset}
    (run : Run config checks first last) (same : first.fork = last.fork) :
    RegistryLifecycle first.state last.state := by
  by_cases pq : .pq ≤ first.fork
  · exact run.registryLifecycle_of_pq pq
  · exact run.registryLifecycle (same ▸ Nat.lt_of_not_le pq)

/-- A run from where a run from genesis ends keeps each assigned epoch.

Or it lowers the epoch to the PQ fork epoch from after it.

It lowers one only when it crosses the upgrade to PQ.

A run that ends before PQ, or starts at PQ, keeps each assigned epoch exactly. -/
theorem Run.registryLifecycle_of_genesis {g first last : ForkedBeaconState preset}
    (run : Run config checks first last) (shared : Run config checks g first)
    (genesis : Genesis config checks g) :
    RegistryLifecycleTo config.PQ_FORK_EPOCH first.state last.state ∧
      (last.fork < .pq ∨ .pq ≤ first.fork → RegistryLifecycle first.state last.state) :=
  ⟨run.registryLifecycleTo_of_genesis shared genesis, fun
    | .inl early => run.registryLifecycle early
    | .inr pq => run.registryLifecycle_of_pq pq⟩

end EthLib.Consensus
