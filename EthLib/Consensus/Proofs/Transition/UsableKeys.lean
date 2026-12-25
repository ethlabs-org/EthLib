module

public import EthLib.Consensus.Proofs.Transition.IzarBranchKeys
public import EthLib.Consensus.Proofs.Transition.IzarValidators
public import EthLib.Consensus.Proofs.Transition.RegisteredEligible
public import EthLib.Consensus.Proofs.Transition.ActiveKept
public import EthLib.Consensus.Proofs.Transition.ActivationExitOrder
public import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.RegistrationOwners
public import EthLib.Consensus.Proofs.Transition.ValidatorKeysPq

/-!
# Proofs: an index has one usable key on two branches

Two branches can upgrade to Izar with different registrations, so an index can hold two keys.

The Keccak-derived keys are unusable: nobody knows a secret for them.

Take a common state after the first slot of epoch `IZAR_FORK_EPOCH - 2`.

Every registration that either upgrade can count was written before it, on the common chain.

So an index has at most one usable key over the two branches (`usableKey_eq_of_branches`).
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Cryptography.Bls IzarUpgrade

variable {preset : Preset} {fork : Fork} {config : Config} {checks : SignatureChecks}

/-- A key that the upgrade derives with Keccak-256, so nobody holds its secret.

It is the key of a validator without a registration, or that of a leftover deposit. -/
def UpgradeKey (key : BLSPubkey) : Prop :=
  DerivedKey key ∨ ∃ deposit : PendingDeposit, key = requestPubkey (leftoverKey deposit)

/-! ## The crossing into Izar -/

/-- A chain that crosses into Izar upgrades a Heze state with each property that the chain keeps.

The upgraded Heze state is in the first slot of `IZAR_FORK_EPOCH`. -/
theorem crossing_of_chainSteps {x last : ForkedBeaconState preset}
    (Q : ForkedBeaconState preset → Prop)
    -- The property survives a slot before Izar.
    (slot : ∀ {fork : Fork} {s t : BeaconState preset fork}, fork < .izar →
      advanceSlot config checks s = .ok t → Q ⟨fork, s⟩ → Q ⟨fork, t⟩)
    -- It survives a block before Izar.
    (block : ∀ {fork : Fork} {engine : ExecutionEngine preset fork}
      {block : BeaconBlock preset fork} {s t : BeaconState preset fork}, fork < .izar →
      processBlock config checks engine s block = .ok t → Q ⟨fork, s⟩ → Q ⟨fork, t⟩)
    -- It survives an upgrade to a fork before Izar.
    (upgrade : ∀ {pre : ForkedBeaconState preset}
      {post : {post : ForkedBeaconState preset // pre.fork < post.fork}},
      upgradeNext config checks pre = .ok post → post.val.fork < .izar → Q pre → Q post.val)
    -- Steps of a chain lead from `x` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x last)
    -- The state `x` is before Izar and has the property.
    (early : x.fork < .izar) (start : Q x) :
    -- If `last` is before Izar, it has the property.
    (last.fork < .izar → Q last) ∧ (.izar ≤ last.fork →
      -- Else a Heze state with it, at `IZAR_FORK_EPOCH`, upgrades to a state that leads to `last`.
      ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq),
        Q ⟨.hegota, pre⟩ ∧ getCurrentEpoch pre = config.IZAR_FORK_EPOCH ∧
        upgradeToIzar1880 config pre = .ok post ∧
        Relation.ReflTransGen (ChainStep config checks) ⟨.pq, post⟩ last) := by
  induction steps with
  | refl => exact ⟨fun _ => start, fun late => absurd early (Nat.not_lt_of_le late)⟩
  | @tail middle last _ step ih =>
    obtain ⟨before, after⟩ := ih
    by_cases crossed : .izar ≤ middle.fork
    · obtain ⟨pre, post, held, epoch, upgraded, reached⟩ := after crossed
      exact ⟨fun late => absurd (Nat.lt_of_le_of_lt (Nat.le_trans crossed step.fork_le) late)
        (Nat.lt_irrefl _), fun _ => ⟨pre, post, held, epoch, upgraded, reached.tail step⟩⟩
    have middleEarly := Nat.lt_of_not_le crossed
    have held := before middleEarly
    cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      refine processUpgrades_induction_due (forked := ⟨middle.fork, advanced⟩)
        (property := fun z => (z.fork < .izar → Q z) ∧ (.izar ≤ z.fork →
          ∃ (pre : BeaconState preset .hegota) (post : BeaconState preset .pq),
            Q ⟨.hegota, pre⟩ ∧ getCurrentEpoch pre = config.IZAR_FORK_EPOCH ∧
            upgradeToIzar1880 config pre = .ok post ∧
            Relation.ReflTransGen (ChainStep config checks) ⟨.pq, post⟩ z))
        (fun {pre post} due ⟨holds, _⟩ stepOk => ?_)
        ⟨fun _ => slot middleEarly advancedOk held,
          fun late => absurd middleEarly (Nat.not_lt_of_le late)⟩ upgraded
      have preHeld := holds (upgradeNext_fork_lt_izar stepOk)
      refine ⟨fun postEarly => upgrade stepOk postEarly preHeld, fun late => ?_⟩
      obtain ⟨heze, p, rfl, same, upgradedOk⟩ :=
        upgradeNext_toPq stepOk (upgradeNext_pq_of_izar_le stepOk late)
      refine ⟨heze, p, preHeld, ?_, upgradedOk, same ▸ .refl⟩
      simp only [upgradeDue, Config.nextConsensusFork, Option.any_some, Bool.and_eq_true,
        beq_iff_eq] at due
      exact due.2
    | block engine signed validateResult computed =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
      exact ⟨fun _ => block middleEarly run.processedOk held,
        fun late => absurd middleEarly (Nat.not_lt_of_le late)⟩

/-! ## What the upgrade can count -/

/-- What a chain from `x` keeps until Izar.

Each registration was written from the slot of `x` on, or `x` holds it.

A finalized epoch is the first epoch, or lies two epochs back. -/
private structure RegisteredSince (x z : ForkedBeaconState preset) : Prop where
  slot : x.state.slot.toNat ≤ z.state.slot.toNat
  registry : x.state.validators.data.size ≤ z.state.validators.data.size
  finalized : z.state.finalizedCheckpoint.epoch.toNat = 0 ∨
    z.state.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch z.state).toNat
  registrations : ∀ heze : .hegota ≤ z.fork ∧ z.fork < .izar,
    ∀ r ∈ (z.state.validatorPqRegistrations heze).data, x.state.slot.toNat ≤ r.slot.toNat ∨
      ∃ held : .hegota ≤ x.fork ∧ x.fork < .izar,
        r ∈ (x.state.validatorPqRegistrations held).data

private theorem mem_writtenRegistrations {registrations : Array ValidatorPQRegistration}
    {written r : ValidatorPQRegistration}
    (member : r ∈ writtenRegistrations registrations written) :
    r = written ∨ r ∈ registrations := by
  unfold writtenRegistrations at member
  split at member
  · exact (Array.mem_or_eq_of_mem_set member).symm
  · exact (Array.mem_push.mp member).symm

private theorem RegisteredSince.advanceSlot {x : ForkedBeaconState preset}
    {s t : BeaconState preset fork}
    (computed : advanceSlot config checks s = .ok t) (held : RegisteredSince x ⟨fork, s⟩) :
    RegisteredSince x ⟨fork, t⟩ where
  slot := by
    have := held.slot
    rw [advanceSlot_slot computed]
    exact Nat.le_succ_of_le this
  registry := Nat.le_trans held.registry (advanceSlot_registryGrows computed)
  finalized := by
    have := finalized_advance_bound (base := 0)
      (by have := held.finalized; dsimp only at this; omega)
      computed
    dsimp only
    omega
  registrations heze := advanceSlot_registrationsHold (P := fun _ registrations =>
    ∀ r ∈ registrations, x.state.slot.toNat ≤ r.slot.toNat ∨
      ∃ held : .hegota ≤ x.fork ∧ x.fork < .izar,
        r ∈ (x.state.validatorPqRegistrations held).data) (heze := heze) computed (fun _ => id)
    (held.registrations heze)

private theorem RegisteredSince.processBlock {x : ForkedBeaconState preset}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    {s t : BeaconState preset fork}
    (computed : processBlock config checks engine s block = .ok t)
    (held : RegisteredSince x ⟨fork, s⟩) : RegisteredSince x ⟨fork, t⟩ := by
  have frame := frame_processBlock computed
  refine ⟨?_, Nat.le_trans held.registry frame.registryGrows, ?_, fun heze => ?_⟩
  · dsimp only
    rw [frame.slot]
    exact held.slot
  · have := held.finalized
    dsimp only at this ⊢
    simpa only [frame.finalized, getCurrentEpoch, frame.slot] using this
  · exact (processBlock_registrationsHold (P := fun slot registrations =>
      x.state.slot.toNat ≤ slot.toNat ∧ ∀ r ∈ registrations,
        x.state.slot.toNat ≤ r.slot.toNat ∨ ∃ held : .hegota ≤ x.fork ∧ x.fork < .izar,
          r ∈ (x.state.validatorPqRegistrations held).data) (heze := heze) computed
      (fun slot registrations r same ⟨late, each⟩ => ⟨late, fun other member => by
        rcases mem_writtenRegistrations member with rfl | old
        · exact .inl (by rw [same]; exact late)
        · exact each other old⟩) ⟨held.slot, held.registrations heze⟩).2

private theorem RegisteredSince.upgradeNext {x pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (computed : upgradeNext config checks pre = .ok post) (held : RegisteredSince x pre) :
    RegisteredSince x post.val := by
  have frame := upgradeFrame_upgradeNext computed
  refine ⟨?_, Nat.le_trans held.registry frame.registryGrows, ?_, fun heze => ?_⟩
  · rw [frame.slot]
    exact held.slot
  · have := held.finalized
    simpa only [frame.finalized, getCurrentEpoch, frame.slot] using this
  · -- An upgrade that ends at Heze starts with no registration.
    obtain ⟨fork, s⟩ := pre
    obtain ⟨late, before⟩ := heze
    cases fork <;>
      simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
        throwThe, MonadExceptOf.throw, reduceCtorEq] at computed <;>
      obtain ⟨_, upgraded, rfl⟩ := computed
    all_goals first
      | (obtain rfl := upgradeToHeze_ok_iff.mp upgraded
         intro r member
         simp [upgradeHezeFields] at member)
      | exact absurd late (by dsimp; decide)
      | exact absurd before (by dsimp; decide)

/-- A usable key after the upgrade belongs to an old validator with a counted registration. -/
theorem upgradeToIzar1880_usableKey {pre : BeaconState preset .hegota}
    {post : BeaconState preset .pq} (ok : upgradeToIzar1880 config pre = .ok post)
    {i : Nat} {v : Validator} (found : post.validators.data[i]? = some v)
    (usable : ¬UpgradeKey v.pubkey) :
    ∃ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      r.slot.toNat ≤ pre.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat ∧
      r.validatorIndex.toNat = i ∧ v.pubkey = requestPubkey (pqKey r.pqData) := by
  by_cases old : i < pre.validators.data.size
  · obtain ⟨vs, converted, keyAt⟩ := upgradeToIzar1880_pubkeys ok
    obtain ⟨s, start, -⟩ := upgradeValidatorsToIzar_getElem? converted
    have before := Array.getElem?_eq_getElem old
    have key := keyAt i old
    rw [found, Option.map_some] at key
    cases held : lastAppliedRegistration s (pre.validatorPqRegistrations (by decide)).data.toList
        none i with
    | none =>
      rw [upgradeValidatorsToIzar_unregistered converted start before held, Option.map_some,
        Option.some.injEq] at key
      exact absurd (.inl ⟨_, key⟩) usable
    | some r =>
      obtain ⟨w, atIndex, registered, -⟩ :=
        upgradeValidatorsToIzar_registered converted start before held
      rw [atIndex, Option.map_some, Option.some.injEq, registered] at key
      rcases lastAppliedRegistration_some held with none | ⟨member, applied, index⟩
      · cases none
      · simp only [isAppliedRegistration, Bool.and_eq_true, decide_eq_true_eq] at applied
        refine ⟨r, Array.mem_toList_iff.mp member, ?_, index, key⟩
        rw [← (Uint64.mulChecked_ok_iff.mp start).2]
        exact UInt64.le_iff_toNat_le.mp applied.1
  · -- An added validator has the derived key of its deposit.
    obtain ⟨_, _, d, -, -, rfl⟩ := upgradeToIzar1880_new ok (Nat.le_of_not_lt old) found
    exact absurd (.inr ⟨d, rfl⟩) usable

/-! ## Two branches -/

/-- What a branch from before Izar says about a usable key at an index.

Either `x` holds the registration of that key, or the validator joined after the upgrade. -/
private theorem usableKey_of_crossing {x last : ForkedBeaconState preset}
    -- Steps of a chain lead from `x` to `last`.
    (steps : Relation.ReflTransGen (ChainStep config checks) x last)
    -- The state `x` is before Izar, and `last` is at Izar or later.
    (early : x.fork < .izar) (late : .pq ≤ last.fork)
    -- The state `x` has finalized nothing, or an epoch at least two before its current one.
    (finalized : x.state.finalizedCheckpoint.epoch.toNat = 0 ∨
      x.state.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch x.state).toNat)
    -- The state `x` holds the invariant.
    (invariant : Invariant x.state)
    -- The state `x` is past the first slot of epoch `IZAR_FORK_EPOCH - 2`.
    (checked : (config.IZAR_FORK_EPOCH.toNat - 2) * preset.SLOTS_PER_EPOCH.toNat <
      x.state.slot.toNat)
    -- The validator at index `i` of `last` is `v`.
    {i : Nat} {v : Validator} (found : last.state.validators.data[i]? = some v)
    -- Its key is not one that the upgrade derives.
    (usable : ¬UpgradeKey v.pubkey) :
    -- The state `x` is at Heze and holds a registration for `i` with the key of `v`.
    (∃ held : .hegota ≤ x.fork ∧ x.fork < .izar,
      ∃ r ∈ (x.state.validatorPqRegistrations held).data, r.validatorIndex.toNat = i ∧
        v.pubkey = requestPubkey (pqKey r.pqData)) ∨
    -- Or `v` joined past the registry of `x`, once `last` finalized past the slot of `x`.
    (x.state.validators.data.size ≤ i ∧ x.state.slot.toNat ≤
      last.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat) := by
  obtain ⟨-, after⟩ := crossing_of_chainSteps
    (fun z => RegisteredSince x z ∧ Invariant z.state)
    (fun _ ok held => ⟨held.1.advanceSlot ok, (advanceSlot_invariant held.2 ok).1⟩)
    (fun _ ok held => ⟨held.1.processBlock ok, (frame_processBlock ok).invariant held.2⟩)
    (fun ok _ held => ⟨held.1.upgradeNext ok, (upgradeFrame_upgradeNext ok).invariant held.2⟩)
    steps early
    ⟨⟨Nat.le_refl _, Nat.le_refl _, finalized, fun heze _ member => .inr ⟨heze, member⟩⟩,
      invariant⟩
  obtain ⟨pre, post, ⟨held, preHolds⟩, epoch, upgraded, reached⟩ :=
    after (Nat.le_trans (by decide) late)
  have frame := upgradeFrame_upgradeToIzar1880 upgraded
  by_cases inside : i < post.validators.data.size
  · -- The validator was there right after the upgrade, with the same key.
    left
    have kept := (validatorKeys_prefix_and_distinct_of_chainSteps reached
      (.of_izar_le (show Fork.izar ≤ Fork.pq by decide))).1
    obtain ⟨w, now, same⟩ :=
      validators_getElem?_of_validatorKeys_prefix kept (Array.getElem?_eq_getElem inside)
    obtain rfl := Option.some.inj (now.symm.trans found)
    obtain ⟨r, member, counted, index, key⟩ := upgradeToIzar1880_usableKey upgraded
      (Array.getElem?_eq_getElem inside) (same ▸ usable)
    -- The upgrade counts registrations up to epoch `IZAR_FORK_EPOCH - 2` at most.
    have age : pre.finalizedCheckpoint.epoch.toNat ≤ config.IZAR_FORK_EPOCH.toNat - 2 := by
      have := held.finalized
      dsimp only at this
      rw [epoch] at this
      omega
    have bound := Nat.mul_le_mul_right preset.SLOTS_PER_EPOCH.toNat age
    rcases held.registrations
      (show Fork.hegota ≤ Fork.hegota ∧ Fork.hegota < Fork.izar by decide) r member with
      written | ⟨before, old⟩
    · omega
    · exact ⟨before, r, old, index, same.trans key⟩
  · -- The validator joined later, from a deposit that a later finalized epoch covers.
    right
    refine ⟨Nat.le_trans (Nat.le_trans held.registry frame.registryGrows)
      (Nat.le_of_not_lt inside), Nat.le_of_not_lt fun shared => inside ?_⟩
    have slot : x.state.slot.toNat ≤ post.slot.toNat := by
      rw [frame.slot]
      exact held.slot
    let ready : PendingDeposit → Bool := fun deposit => decide (deposit.slot.toNat ≤
      last.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat)
    have order := (orderReached_of_chainSteps (ready := ready) reached (frame.invariant preHolds)
      (Nat.le_refl _)).2 fun _ bound => decide_eq_true bound
    have fixed := order.same fun _ since => decide_eq_false (by dsimp only at since; omega)
    have keys := (validatorKeys_prefix_registrationOrder (ready := ready) (pq := order.late)
      (state := last.state)).length_le
    rw [fixed] at keys
    have position := (Array.getElem?_eq_some_iff.mp found).1
    simp only [registrationOrder, upgradeToIzar1880_pendingDeposits upgraded, validatorKeys,
      List.takeWhile_nil, List.map_nil, List.append_nil, List.length_map,
      Array.length_toList] at keys
    omega

/-- Along a chain from genesis the finalized epoch is the first one, or lies two epochs back. -/
theorem Run.finalized_age {g x : ForkedBeaconState preset} (run : Run config checks g x)
    (genesis : Genesis config checks g) :
    x.state.finalizedCheckpoint.epoch.toNat = 0 ∨
      x.state.finalizedCheckpoint.epoch.toNat + 2 ≤ (getCurrentEpoch x.state).toNat := by
  induction run with
  | nil =>
    obtain ⟨_, _, _, _, initialized⟩ := genesis
    left
    have invariant := initializeBeaconStateFromEth1_invariant initialized
    have one := UInt64.le_iff_toNat_le.mp invariant.ordered.1
    have two := UInt64.le_iff_toNat_le.mp invariant.ordered.2
    rw [(initializeBeaconStateFromEth1_checkpoints initialized).2.2] at two
    change _ ≤ 0 at two
    omega
  | snoc pre step ih =>
    cases step with
    | slot computed =>
      obtain ⟨advanced, advancedOk, upgraded⟩ := bind_ok_iff.mp computed
      have aged := finalized_advance_bound (base := 0)
        (by omega) advancedOk
      rw [processUpgrades_finalized upgraded, getCurrentEpoch, processUpgrades_slot upgraded]
      dsimp only [getCurrentEpoch] at aged ⊢
      omega
    | block engine signed due computed =>
      obtain ⟨run, rfl⟩ := applySignedBlock_steps computed
      have frame := frame_processBlock run.processedOk
      dsimp only [ApplySignedBlockRun.result] at ih ⊢
      simpa only [frame.finalized, getCurrentEpoch, frame.slot] using ih

/-- **An index has at most one usable key over two branches from a late enough common state.**

The common state `x` is past the first slot of epoch `IZAR_FORK_EPOCH - 2`.

One of the branches has finalized no epoch that starts at or after `x`, and the other may have.

Two validators at one index of the two branches then have one key, unless a key is a derived one.

A store that has finalized epoch `IZAR_FORK_EPOCH - 2` gives such an `x`.

It is the state after the finalized block, one slot past the start of the finalized epoch. -/
theorem usableKey_eq_of_branches {g x a b : ForkedBeaconState preset}
    -- The common state is reached from genesis, and both branches from the common state.
    (toX : Run config checks g x) (genesis : Genesis config checks g)
    (toA : Relation.ReflTransGen (ChainStep config checks) x a)
    (toB : Relation.ReflTransGen (ChainStep config checks) x b)
    -- Both branches are at Izar.
    (izarA : .pq ≤ a.fork) (izarB : .pq ≤ b.fork)
    -- The common state is past the last epoch whose registrations an upgrade can count.
    (checked : (config.IZAR_FORK_EPOCH.toNat - 2) * preset.SLOTS_PER_EPOCH.toNat <
      x.state.slot.toNat)
    -- Branch `a` has not finalized past the common state.
    (finalized : a.state.finalizedCheckpoint.epoch.toNat * preset.SLOTS_PER_EPOCH.toNat <
      x.state.slot.toNat)
    -- The validator at index `i` of `a` is `v`.
    {i : Nat} {v w : Validator} (foundA : a.state.validators.data[i]? = some v)
    -- The validator at index `i` of `b` is `w`.
    (foundB : b.state.validators.data[i]? = some w)
    -- Neither has a key that the upgrade derives.
    (usableA : ¬UpgradeKey v.pubkey) (usableB : ¬UpgradeKey w.pubkey) :
    -- The two validators have the same key.
    v.pubkey = w.pubkey := by
  have invariant := toX.invariant genesis.invariant
  have aged := toX.finalized_age genesis
  by_cases early : x.fork < .izar
  · -- Both keys come from registrations that the common state holds, one for each owner.
    rcases usableKey_of_crossing toA early izarA aged invariant checked foundA usableA with
      ⟨heze, r, memberR, indexR, keyR⟩ | ⟨-, late⟩
    swap
    · omega
    have reachable := toX.registrationsReachable genesis heze.1 heze.2
    rcases usableKey_of_crossing toB early izarB aged invariant checked foundB usableB with
      ⟨_, s, memberS, indexS, keyS⟩ | ⟨outside, -⟩
    · have same : r = s := List.inj_on_of_nodup_map reachable.ownersDistinct
        (Array.mem_toList_iff.mpr memberR) (Array.mem_toList_iff.mpr memberS)
        (UInt64.toNat_inj.mp (indexR.trans indexS.symm))
      rw [keyR, keyS, same]
    · obtain ⟨_, owner, -⟩ := reachable.credentialed r memberR
      have := (Array.getElem?_eq_some_iff.mp owner).1
      omega
  · have pq : .pq ≤ x.fork := by
      have ne := toX.fork_ne_izar genesis
      have := Nat.le_of_not_lt early
      revert ne this
      generalize x.fork = f
      cases f <;> decide
    have keyA : (validatorKeys a.state)[i]? = some v.pubkey := by simp [validatorKeys, foundA]
    have keyB : (validatorKeys b.state)[i]? = some w.pubkey := by simp [validatorKeys, foundB]
    have agree {short long : List BLSPubkey} {k l : BLSPubkey} (starts : short <+: long)
        (atShort : short[i]? = some k) (atLong : long[i]? = some l) : k = l := by
      obtain ⟨rest, split⟩ := starts
      rw [← split, List.getElem?_append_left (List.getElem?_eq_some_iff.mp atShort).1,
        atShort] at atLong
      exact Option.some.inj atLong
    rcases validatorKeys_prefix_or_prefix_of_izarBranches toB toA invariant pq finalized with
      shorter | shorter
    · exact (agree shorter keyB keyA).symm
    · exact agree shorter keyA keyB

end EthLib.Consensus
