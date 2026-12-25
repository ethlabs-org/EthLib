module

public import EthLib.Consensus.Proofs.Transition.BalanceNotRaisedBlock
public import EthLib.Consensus.Proofs.Transition.BoundKeySteps
public import EthLib.Consensus.Proofs.Transition.SlashedPersistence
public import EthLib.Consensus.Proofs.Transition.Trace
public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq
import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.EffectiveKept
import EthLib.Consensus.Proofs.Transition.ForkBoundary
import EthLib.Consensus.Proofs.Transition.UpgradeExitsPq
import EthLib.Consensus.Proofs.Transition.ValidatorKeys
import EthLib.Consensus.Proofs.UpgradeAttestingSets

/-!
# Proofs: a late registration takes no balance of a validator with duties

A late registration takes the whole balance of the validator that it names, at once.

It names the validator by a derived key, the Keccak hash of its BLS key, and skips a slashed one.

The upgrade to Izar gives that key only to a validator without a registration.

It exits such a validator at the upgrade epoch, unless it is slashed.

So a late registration takes the balance of no active validator.

That needs one assumption, `Run.RegistrationsPossessed`: nobody registers a derived key.

* `Unclaimable`: a validator that is slashed or holds another key.
* `DerivedKeysExitedBy`: every unslashed holder of a derived key exits by an epoch.
* `upgradeToIzar1880_derivedKeysExited`: it holds after the upgrade, for the upgrade epoch.
* `Run.derivedKeysExited_of_genesis`: a run from genesis has it at every state from Izar.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-! ## The validators that no late registration names -/

/-- No late registration can take the balance of the validator.

It needs an unslashed validator that holds a derived key. -/
def Unclaimable (validator : Validator) : Prop :=
  validator.slashed = false → ¬DerivedKey validator.pubkey

/-- No payload has a late registration that names an unslashed validator without a derived key. -/
theorem Unclaimable.unnamed {validator : Validator} (safe : Unclaimable validator)
    (requests : ExecutionRequests preset fork) :
    validator.slashed = false → requests.NoLateRegistration validator.pubkey :=
  fun clean _ _ _ named => safe clean ⟨_, named.symm⟩

/-- A validator that no late registration can take stays so, as it keeps its key.

A slashed validator stays slashed. -/
theorem Unclaimable.later {after : Fork} {state : BeaconState preset fork}
    {next : BeaconState preset after} {i : Nat} {v w : Validator} (safe : Unclaimable v)
    (keys : validatorKeys state <+: validatorKeys next) (marks : SlashedPersistence state next)
    (found : state.validators.data[i]? = some v) (read : next.validators.data[i]? = some w) :
    Unclaimable w := by
  intro clean
  obtain ⟨u, atNext, same⟩ := validators_getElem?_of_validatorKeys_prefix keys found
  obtain rfl := Option.some.inj (read.symm.trans atNext)
  rw [same]
  refine safe ?_
  cases flag : v.slashed
  · rfl
  · obtain ⟨u, atNext, marked⟩ := marks i v found flag
    obtain rfl := Option.some.inj (read.symm.trans atNext)
    rw [marked] at clean
    cases clean

/-- From Izar, a run keeps a validator that no late registration can take so. -/
theorem Unclaimable.of_run {x y : ForkedBeaconState preset} (run : Run config checks x y)
    (izar : .izar ≤ x.fork) {i : Nat} {v w : Validator} (safe : Unclaimable v)
    (found : x.state.validators.data[i]? = some v) (read : y.state.validators.data[i]? = some w) :
    Unclaimable w :=
  safe.later (validatorKeys_prefix_and_distinct_of_chainSteps run.chainSteps (.of_izar_le izar)).1
    run.slashedPersistence found read

/-! ## Why a late registrant has exited -/

/-- Every unslashed validator that holds a derived key exits by `epoch`.

A late registration skips a slashed validator, so its exit does not matter. -/
def DerivedKeysExitedBy (epoch : Epoch) (state : BeaconState preset fork) : Prop :=
  ∀ (i : Nat) (v : Validator), state.validators.data[i]? = some v → DerivedKey v.pubkey →
    v.slashed = true ∨ (v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧ v.exitEpoch ≤ epoch)

/-- Every unslashed validator that holds a derived key has exited. -/
abbrev DerivedKeysExited (state : BeaconState preset fork) : Prop :=
  DerivedKeysExitedBy (getCurrentEpoch state) state

/-- A later bound asks less. -/
theorem DerivedKeysExitedBy.mono {early late : Epoch} {state : BeaconState preset fork}
    (exited : DerivedKeysExitedBy early state) (le : early ≤ late) :
    DerivedKeysExitedBy late state := fun i v found derived =>
  (exited i v found derived).imp_right fun gone => ⟨gone.1, UInt64.le_trans gone.2 le⟩

/-- No late registration can take a validator that exits after the bound. -/
theorem DerivedKeysExitedBy.unclaimable {epoch : Epoch} {state : BeaconState preset fork}
    (exited : DerivedKeysExitedBy epoch state) {i : Nat} {v : Validator}
    (found : state.validators.data[i]? = some v) (later : epoch < v.exitEpoch) :
    Unclaimable v := fun clean derived => by
  rcases exited i v found derived with slashed | gone
  · rw [slashed] at clean
    cases clean
  · exact absurd gone.2 (UInt64.not_le.mpr later)

/-- No late registration can take a validator that is active at a later state of a run.

It is active at the bound or later. -/
theorem DerivedKeysExitedBy.unclaimable_of_active {later : Fork}
    {state : BeaconState preset fork} {after : BeaconState preset later}
    {bound epoch : Epoch} (exited : DerivedKeysExitedBy bound state)
    (life : RegistryLifecycle state after) {i : Nat} (reached : bound ≤ epoch)
    (active : isActiveAt after epoch i = true) {v : Validator}
    (found : state.validators.data[i]? = some v) : Unclaimable v := fun clean derived => by
  rcases exited i v found derived with slashed | ⟨assigned, past⟩
  · rw [slashed] at clean
    cases clean
  obtain ⟨w, read, active⟩ := isActiveAt_eq_true_iff.mp active
  obtain ⟨u, read', kept⟩ := life.validators i v found
  obtain rfl := Option.some.inj (read.symm.trans read')
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  rw [kept.exitEpoch assigned] at active
  exact absurd (UInt64.le_trans past reached) (UInt64.not_le.mpr active.2)

/-- A step whose new validators hold no derived key keeps the holders of derived keys exited. -/
private theorem DerivedKeysExitedBy.carry {epoch : Epoch} {state after : BeaconState preset fork}
    (exited : DerivedKeysExitedBy epoch state) (keys : validatorKeys state <+: validatorKeys after)
    (life : RegistryLifecycle state after) (marks : SlashedPersistence state after)
    (added : ∀ (i : Nat) (v : Validator), state.validators.data.size ≤ i →
      after.validators.data[i]? = some v → ¬DerivedKey v.pubkey) :
    DerivedKeysExitedBy epoch after := by
  intro i v found derived
  by_cases old : i < state.validators.data.size
  swap
  · exact absurd derived (added i v (Nat.le_of_not_lt old) found)
  have before := Array.getElem?_eq_getElem old
  obtain ⟨w, read, same⟩ := validators_getElem?_of_validatorKeys_prefix keys before
  obtain ⟨u, read', kept⟩ := life.validators i _ before
  obtain rfl := Option.some.inj (found.symm.trans read)
  obtain rfl := Option.some.inj (found.symm.trans read')
  rcases exited i _ before (same ▸ derived) with slashed | ⟨assigned, past⟩
  · obtain ⟨z, atAfter, marked⟩ := marks i _ before slashed
    obtain rfl := Option.some.inj (found.symm.trans atAfter)
    exact .inl marked
  · rw [kept.exitEpoch assigned]
    exact .inr ⟨assigned, past⟩

/-- A slot at Izar adds validators only from the queue, so it adds no derived key.

The rest of the queue still names none. -/
private theorem advanceSlot_added (pq : .pq ≤ fork) {state after : BeaconState preset fork}
    (possessed : QueuedKeysPossessed state)
    (computed : advanceSlot config checks state = .ok after) :
    QueuedKeysPossessed after ∧ ∀ (i : Nat) (v : Validator), state.validators.data.size ≤ i →
      after.validators.data[i]? = some v → ¬DerivedKey v.pubkey := by
  let Q := fun s : BeaconState preset fork => QueuedKeysPossessed s ∧
    ∀ (i : Nat) (v : Validator), state.validators.data.size ≤ i →
      s.validators.data[i]? = some v → ¬DerivedKey v.pubkey
  refine advanceSlot_of_pq pq (fun s t => Q s → Q t) (fun one two held => two (one held))
    (fun {s t} kept held => ?_) (fun {s t _} _ deposited held => ?_) (fun _ _ held => held) computed
    ⟨possessed, fun i v outside found => absurd (Array.getElem?_eq_some_iff.mp found).1
      (Nat.not_lt_of_le outside)⟩
  · refine ⟨fun pq d member => held.1 pq d (by rw [← kept.load.2]; exact member),
      fun i v outside found => ?_⟩
    have inside : i < s.validators.data.size := by
      rw [← kept.load.1]
      exact (Array.getElem?_eq_some_iff.mp found).1
    obtain ⟨w, read, same⟩ := validators_getElem?_of_validatorKeys_prefix
      (by rw [kept.validatorKeys_eq]) (Array.getElem?_eq_getElem inside)
    obtain rfl := Option.some.inj (found.symm.trans read)
    rw [same]
    exact held.2 i _ outside (Array.getElem?_eq_getElem inside)
  · obtain ⟨ready, split, registry⟩ := (processPendingDepositsIzar_frame deposited).registry
    have queued : ∀ d ∈ ready ++ (t.pendingDeposits (Nat.le_trans (by decide) pq)).data.toList,
        ∀ data, requestXmssPubkey d.pubkey.bytes ≠ keccakBytes40 data := by
      intro d member
      rw [split] at member
      exact held.1 pq d (Array.mem_toList_iff.mp member)
    refine ⟨fun _ d member => queued d (List.mem_append_right _ (Array.mem_toList_iff.mpr member)),
      fun i v outside found => ?_⟩
    rw [registry] at found
    by_cases old : i < s.validators.data.size
    · rw [Array.getElem?_append_left old] at found
      exact held.2 i v outside found
    · rw [Array.getElem?_append_right (Nat.le_of_not_lt old)] at found
      obtain ⟨d, member, rfl⟩ :=
        List.mem_map.mp (List.mem_toArray.mp (Array.mem_of_getElem? found))
      exact fun ⟨bls, same⟩ =>
        queued d (List.mem_append_left _ member) _ (requestPubkey_injective same)

/-! ## The upgrade -/

/-- **After the upgrade to Izar, every unslashed holder of a derived key has exited.**

An old validator that holds one has no applied registration, so the upgrade exits it.

One that could already withdraw had exited before.

The upgrade adds a validator only for a leftover deposit, and exits it at the upgrade epoch. -/
theorem upgradeToIzar1880_derivedKeysExited {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post)
    (ordered : ExitsOrdered pre) (possessed : AppliedKeysPossessed pre (by decide)) :
    DerivedKeysExitedBy (getCurrentEpoch pre) post := by
  -- The next epoch fits, so the upgrade epoch is not the far future.
  have small : getCurrentEpoch pre ≠ FAR_FUTURE_EPOCH := by
    obtain ⟨_, q, setsOk, -, eq⟩ := upgradeToIzar1880_attestingSets ok
    have room := upgradeAttestingSets_next setsOk
    have slot : q.slot = pre.slot := by
      rw [← (upgradeFrame_upgradeToIzar1880 ok).slot, eq]
    rw [upgradeAttestingSets_frame setsOk] at slot
    have same := congrArg (computeEpochAtSlot preset) slot
    unfold getCurrentEpoch at room ⊢
    dsimp only at same
    intro far
    have top : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    rw [same, far] at room
    omega
  intro i w after derived
  by_cases old : i < pre.validators.data.size
  swap
  · obtain ⟨_, _, _, -, -, rfl⟩ := upgradeToIzar1880_new ok (Nat.le_of_not_lt old) after
    exact .inr ⟨small, UInt64.le_refl _⟩
  have before := Array.getElem?_eq_getElem old
  cases legacy : IzarUpgrade.legacy pre.validators.data[i] w
  · obtain ⟨slot, start, r, member, applied, key⟩ :=
      upgradeToIzar1880_registered ok before after legacy
    obtain ⟨bls, same⟩ := derived
    exact absurd (requestPubkey_injective (key.symm.trans same))
      (possessed slot start r member applied _)
  by_cases slashed : pre.validators.data[i].slashed = true
  · obtain ⟨-, -, each⟩ := upgradeToIzar1880_validators ok
    exact .inl ((each i _ w before after).1.trans slashed)
  right
  by_cases withdrawn : pre.validators.data[i].withdrawableEpoch < getCurrentEpoch pre
  · rw [(upgradeToIzar1880_dates_of_retired ok before after (.inr withdrawn)).1]
    have past := UInt64.lt_of_le_of_lt (ordered _ (Array.mem_of_getElem? before)) withdrawn
    refine ⟨fun far => ?_, UInt64.le_of_lt past⟩
    rw [far, UInt64.lt_iff_toNat_lt] at past
    have := (getCurrentEpoch pre).toNat_lt
    have top : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    omega
  have unslashed : pre.validators.data[i].slashed = false := by simpa using slashed
  have waiting := UInt64.not_lt.mp withdrawn
  have low : w.exitEpoch ≤ getCurrentEpoch pre := by
    by_cases far : pre.validators.data[i].exitEpoch = FAR_FUTURE_EPOCH
    · exact UInt64.le_of_eq (upgradeToIzar1880_dates_of_unexited ok before after legacy
        unslashed waiting far).1
    · rw [(upgradeToIzar1880_dates_of_queued ok before after legacy unslashed waiting far).1]
      exact Std.min_le_right
  refine ⟨fun far => small ?_, low⟩
  rw [far, UInt64.le_iff_toNat_le] at low
  have := (getCurrentEpoch pre).toNat_lt
  have top : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  exact UInt64.toNat_inj.mp (by omega)

/-! ## Along a run from genesis -/

/-- A run from genesis is at Izar only from the fork epoch on. -/
theorem Run.izarForkEpoch_le_of_genesis {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (genesis : Genesis config checks g) (pq : .pq ≤ a.fork) :
    config.IZAR_FORK_EPOCH ≤ getCurrentEpoch a.state := by
  induction run with
  | nil =>
    rw [genesis.phase0] at pq
    exact absurd pq (by decide)
  | @snoc middle last pre step ih =>
    by_cases late : .pq ≤ middle.fork
    · exact UInt64.le_trans (ih late) step.chainStep.currentEpoch_le
    cases step with
    | block engine signed due computed => exact absurd pq late
    | slot computed =>
      obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp computed
      exact processUpgrades_induction_due (forked := ⟨middle.fork, advanced⟩)
        (property := fun z => .pq ≤ z.fork → config.IZAR_FORK_EPOCH ≤ getCurrentEpoch z.state)
        (fun {s t} due _ stepOk reached => by
          obtain ⟨heze, p, rfl, same, upgradedOk⟩ := upgradeNext_toPq stepOk reached
          simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
            beq_iff_eq] at due
          rw [same]
          simp only [getCurrentEpoch, (upgradeFrame_upgradeToIzar1880 upgradedOk).slot]
          exact UInt64.le_of_eq due.2.symm)
        (fun reached => absurd reached late) upgraded pq

/-- What a run from genesis has at a state from Izar. -/
private structure AfterUpgrade (config : Config) (z : ForkedBeaconState preset) : Prop where
  exited : DerivedKeysExitedBy config.IZAR_FORK_EPOCH z.state
  queued : QueuedKeysPossessed z.state

private theorem Run.afterUpgrade {g a : ForkedBeaconState preset} (run : Run config checks g a)
    (genesis : Genesis config checks g) (possessed : run.RegistrationsPossessed)
    (pq : .pq ≤ a.fork) : AfterUpgrade config a := by
  induction run with
  | nil =>
    rw [genesis.phase0] at pq
    exact absurd pq (by decide)
  | @snoc middle last pre step ih =>
    have queued := possessed.2.2
    by_cases late : .pq ≤ middle.fork
    · have held := ih possessed.1 late
      refine ⟨?_, queued⟩
      cases step with
      | slot computed =>
        have marks := (Step.slot computed : Step config checks _ _).slashedPersistence
        obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
        obtain rfl := processUpgrades_eq_of_pq (forked := ⟨middle.fork, advanced⟩) late upgraded
        exact held.exited.carry (keys_advanceSlot advancedOk).1
          (registryLifecycle_advanceSlot_atFork advancedOk) marks
          (advanceSlot_added late held.queued advancedOk).2
      | block engine signed due computed =>
        obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps computed
        have blockOk := blockRun.processedOk
        have size := processBlock_validators_size late blockOk
        exact held.exited.carry (frame_processBlock blockOk).pubkeysPrefix
          (registryLifecycle_processBlock_atFork blockOk) (.of_frame (frame_processBlock blockOk))
          fun i v outside found => absurd (Array.getElem?_eq_some_iff.mp found).1
            (by rw [size]; exact Nat.not_lt_of_le outside)
    -- The step crosses into Izar, so it is a slot.
    cases step with
    | block engine signed due computed => exact absurd pq late
    | slot computed =>
      have early : middle.fork < .izar :=
        Nat.lt_of_not_le fun izar => late (pre.pq_le_of_izar_le genesis izar)
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      have invariant := (advanceSlot_invariant (pre.invariant genesis.invariant) advancedOk).1
      have applied := possessed.2.1 early (Nat.le_trans (by decide) pq) advanced advancedOk
      have result := processUpgrades_induction_due (forked := ⟨middle.fork, advanced⟩)
        (property := fun z => (z.fork < .izar → ExitsOrdered z.state ∧
            ∀ heze : .hegota ≤ z.fork ∧ z.fork < .izar,
              EthLib.Consensus.AppliedKeysPossessed z.state heze) ∧
          (.pq ≤ z.fork → DerivedKeysExitedBy config.IZAR_FORK_EPOCH z.state))
        (fun {s t} due ⟨before, _⟩ stepOk => by
          obtain ⟨ordered, owned⟩ := before (upgradeNext_fork_lt_izar stepOk)
          refine ⟨fun early => ⟨?_, fun heze =>
            upgradeNext_appliedKeysPossessed stepOk heze.1 heze.2⟩, fun reached => ?_⟩
          · exact (upgradeFrame_upgradeNext stepOk).exitsOrdered ordered
          · obtain ⟨heze, p, rfl, same, upgradedOk⟩ := upgradeNext_toPq stepOk reached
            have epoch : getCurrentEpoch heze = config.IZAR_FORK_EPOCH := by
              simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
                beq_iff_eq] at due
              exact due.2
            rw [same]
            exact epoch ▸ upgradeToIzar1880_derivedKeysExited upgradedOk ordered
              (owned ⟨(by decide : Fork.hegota ≤ Fork.hegota),
                (by decide : Fork.hegota < Fork.izar)⟩))
        ⟨fun _ => ⟨invariant.exitsOrdered, applied⟩, fun reached => absurd reached late⟩ upgraded
      exact ⟨result.2 pq, queued⟩

/-- **From Izar, every unslashed holder of a derived key exited by the upgrade epoch.**

The run starts at genesis, and no registration that it applies names a derived key. -/
theorem Run.derivedKeysExitedBy_of_genesis {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (genesis : Genesis config checks g)
    (possessed : run.RegistrationsPossessed) (pq : .pq ≤ a.fork) :
    DerivedKeysExitedBy config.IZAR_FORK_EPOCH a.state :=
  (run.afterUpgrade genesis possessed pq).exited

/-- So at every state from Izar, every unslashed holder of a derived key has exited. -/
theorem Run.derivedKeysExited_of_genesis {g a : ForkedBeaconState preset}
    (run : Run config checks g a) (genesis : Genesis config checks g)
    (possessed : run.RegistrationsPossessed) (pq : .pq ≤ a.fork) : DerivedKeysExited a.state :=
  (run.derivedKeysExitedBy_of_genesis genesis possessed pq).mono
    (run.izarForkEpoch_le_of_genesis genesis pq)

end EthLib.Consensus
