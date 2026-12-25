module

public import EthLib.Consensus.Proofs.Transition.Invariants
public import EthLib.Consensus.Transition.UpgradeIzar
import Std.Data.TreeMap.Lemmas

/-!
# Proofs: the leftover deposits at the Izar upgrade

`process_legacy_deposits` applies the whole Heze queue to the upgraded state.

A deposit for a known key raises the balance of that validator.

Any other deposit creates a validator that has exited.

Or it raises the validator that an earlier deposit of the queue created.

A deposit for a new validator with BLS withdrawal credentials is dropped, and its amount is lost.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz

variable {preset : Preset} {config : Config}

namespace IzarUpgrade

/-- The last index of each BLS key of the Heze registry, as `process_legacy_deposits` builds it. -/
def knownKeys (pre : BeaconState preset .hegota) : Std.TreeMap Cryptography.Bls.BLSPubkey Nat :=
  pre.validators.data.zipIdx.foldl (init := {}) fun known (v, i) => known.insert v.pubkey i

/-- The XMSS key of the validator that a leftover deposit creates.

It hashes the BLS key and the withdrawal credentials, so nobody holds a secret key for it. -/
def leftoverKey (deposit : PendingDeposit) : XMSSPubkey :=
  keccakBytes40 ((bytesOfVector (deposit.pubkey.bytes ++ deposit.withdrawalCredentials)).push
    LEGACY_DEPOSIT_PUBKEY_DOMAIN)

/-- What one leftover deposit does, from `state` and the indices `created` to `after`. -/
inductive LeftoverStep (config : Config) (known : Std.TreeMap Cryptography.Bls.BLSPubkey Nat)
    (state : BeaconState preset .pq) (created : Std.TreeMap XMSSPubkey ValidatorIndex)
    (deposit : PendingDeposit) :
    BeaconState preset .pq → Std.TreeMap XMSSPubkey ValidatorIndex → Prop
  /-- A validator of the Heze registry holds the key, and its balance rises. -/
  | topUp {position : Nat} {index : ValidatorIndex} {after : BeaconState preset .pq}
      (held : known[deposit.pubkey]? = some position) (indexed : index.toNat = position)
      (raised : increaseBalance state index deposit.amount = .ok after) :
      LeftoverStep config known state created deposit after created
  /-- No validator holds the key, and the credentials are BLS ones: the amount is lost. -/
  | dropped (unknown : known[deposit.pubkey]? = none)
      (bls : deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]) :
      LeftoverStep config known state created deposit state created
  /-- An earlier deposit of the queue created the validator, and its balance rises. -/
  | again {index : ValidatorIndex} {after : BeaconState preset .pq}
      (unknown : known[deposit.pubkey]? = none)
      (notBls : deposit.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
      (held : created[leftoverKey deposit]? = some index)
      (raised : increaseBalance state index deposit.amount = .ok after) :
      LeftoverStep config known state created deposit after created
  /-- The deposit creates a validator, which exits at the upgrade epoch. -/
  | create {index : ValidatorIndex} {added after : BeaconState preset .pq} {validator : Validator}
      {withdrawable : Epoch} (unknown : known[deposit.pubkey]? = none)
      (notBls : deposit.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0])
      (fresh : created[leftoverKey deposit]? = none)
      (indexed : index.toNat = state.validators.data.size)
      (addedOk : addValidatorToRegistry state (requestPubkey (leftoverKey deposit))
        deposit.withdrawalCredentials deposit.amount (leftoverKey deposit)
        (computeLegacyVrfRoot deposit.pubkey.bytes) = .ok added)
      (delay : addChecked (getCurrentEpoch added) config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY =
        .ok withdrawable)
      (read : getValidator added index = .ok validator)
      (written : added.setValidator index { validator with
        exitEpoch := getCurrentEpoch added, withdrawableEpoch := withdrawable } = .ok after) :
      LeftoverStep config known state created deposit after
        (created.insert (leftoverKey deposit) index)

/-- One leftover deposit takes one of the four steps. -/
theorem applyLegacyDeposit_ok {known : Std.TreeMap Cryptography.Bls.BLSPubkey Nat}
    {acc next : BeaconState preset .pq × Std.TreeMap XMSSPubkey ValidatorIndex}
    {deposit : PendingDeposit} (computed : applyLegacyDeposit config known acc deposit = .ok next) :
    LeftoverStep config known acc.1 acc.2 deposit next.1 next.2 := by
  obtain ⟨state, created⟩ := acc
  unfold applyLegacyDeposit at computed
  dsimp only at computed
  split at computed
  · rename_i position held
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at computed
    obtain ⟨index, indexed, after, raised, rfl⟩ := computed
    exact .topUp held (ofNatChecked_ok_iff.mp indexed).2 raised
  rename_i missing
  have unknown := Option.eq_none_iff_forall_ne_some.mpr missing
  split at computed
  · rename_i bls
    cases computed
    exact .dropped unknown bls
  rename_i notBls
  split at computed
  · rename_i index held
    simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at computed
    obtain ⟨after, raised, rfl⟩ := computed
    exact .again unknown notBls held raised
  rename_i absent
  have fresh := Option.eq_none_iff_forall_ne_some.mpr absent
  simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, pure, Except.pure,
    Except.ok.injEq] at computed
  obtain ⟨index, indexed, added, addedOk, withdrawable, delay, validator, read, after, written,
    rfl⟩ := computed
  exact .create unknown notBls fresh (getIndexForNewValidator_ok_iff.mp indexed).2 addedOk delay
    read written

/-- The leftover deposits are one fold over the Heze queue. -/
theorem processLegacyDeposits_ok {pre : BeaconState preset .hegota}
    {post after : BeaconState preset .pq}
    (computed : processLegacyDeposits config pre post = .ok after) :
    ∃ created, (pre.pendingDeposits (by decide)).data.toList.foldlM
      (applyLegacyDeposit config (knownKeys pre)) (post, {}) = .ok (after, created) := by
  simp only [processLegacyDeposits, bind_ok_iff, pure, Except.pure, Except.ok.injEq,
    ← Array.foldlM_toList] at computed
  obtain ⟨⟨_, created⟩, fold, rfl⟩ := computed
  exact ⟨created, fold⟩

/-- A relation that holds across each step of the leftover deposits holds across all of them. -/
theorem processLegacyDeposits_of (R : BeaconState preset .pq → BeaconState preset .pq → Prop)
    -- The relation is reflexive and transitive.
    (refl : ∀ s, R s s) (trans : ∀ {s m t}, R s m → R m t → R s t)
    -- It holds across a raised balance.
    (increase : ∀ {s t : BeaconState preset .pq} {index : ValidatorIndex} {amount : Gwei},
      increaseBalance s index amount = .ok t → R s t)
    -- It holds across a new validator added to the registry.
    (add : ∀ {s t : BeaconState preset .pq} {pubkey : Cryptography.Bls.BLSPubkey}
      {credentials : Bytes32} {amount : Gwei} {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot},
      addValidatorToRegistry s pubkey credentials amount xmssPubkey vrfRoot = .ok t → R s t)
    -- It holds from a new validator to the same validator exited at once.
    (exitAtOnce : ∀ {s a t : BeaconState preset .pq} {pubkey : Cryptography.Bls.BLSPubkey}
      {credentials : Bytes32} {amount : Gwei} {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
      {index : ValidatorIndex} {validator : Validator} {withdrawable : Epoch},
      addValidatorToRegistry s pubkey credentials amount xmssPubkey vrfRoot = .ok a →
      index.toNat = s.validators.data.size → getValidator a index = .ok validator →
      addChecked (getCurrentEpoch a) config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY =
        .ok withdrawable →
      a.setValidator index { validator with
        exitEpoch := getCurrentEpoch a, withdrawableEpoch := withdrawable } = .ok t → R a t)
    {pre : BeaconState preset .hegota} {post after : BeaconState preset .pq}
    -- The leftover deposits of `pre` take `post` to `after`, and the relation holds across them.
    (computed : processLegacyDeposits config pre post = .ok after) : R post after := by
  obtain ⟨created, fold⟩ := processLegacyDeposits_ok computed
  exact foldlM_ok_rel (fun a b => R a.1 b.1) (fun _ => refl _)
    (fun one two => by exact trans one two) (fun a d b ok => by
      obtain ⟨_, _⟩ := b
      cases applyLegacyDeposit_ok ok with
      | topUp _ _ raised => exact increase raised
      | dropped => exact refl _
      | again _ _ _ raised => exact increase raised
      | create _ _ _ indexed addedOk delay read written =>
        exact trans (add addedOk) (exitAtOnce addedOk indexed read delay written)) fold

/-- The validator that a leftover deposit creates, exited at `epoch`. -/
def leftoverValidator (preset : Preset) (epoch withdrawable : Epoch) (deposit : PendingDeposit) :
    Validator :=
  { validatorOfDeposit preset .pq (requestPubkey (leftoverKey deposit))
      deposit.withdrawalCredentials deposit.amount (leftoverKey deposit)
      (computeLegacyVrfRoot deposit.pubkey.bytes) with
    exitEpoch := epoch, withdrawableEpoch := withdrawable }

/-- Each validator after the leftover deposits is one from before them, or that of a deposit. -/
theorem processLegacyDeposits_mem {pre : BeaconState preset .hegota}
    {post after : BeaconState preset .pq}
    (computed : processLegacyDeposits config pre post = .ok after) :
    after.slot = post.slot ∧ ∀ v ∈ after.validators.data, v ∈ post.validators.data ∨
      ∃ withdrawable, ∃ d ∈ (pre.pendingDeposits (by decide)).data,
        v = leftoverValidator preset (getCurrentEpoch post) withdrawable d := by
  obtain ⟨created, fold⟩ := processLegacyDeposits_ok computed
  refine foldlM_ok_invariant_of_mem (fun a : BeaconState preset .pq × _ => a.1.slot = post.slot ∧
    ∀ v ∈ a.1.validators.data, v ∈ post.validators.data ∨
      ∃ withdrawable, ∃ d ∈ (pre.pendingDeposits (by decide)).data,
        v = leftoverValidator preset (getCurrentEpoch post) withdrawable d)
    (fun a d b member held ok => ?_) ⟨rfl, fun _ held => .inl held⟩ fold
  obtain ⟨next, more⟩ := b
  have raise {i : ValidatorIndex} (raised : increaseBalance a.1 i d.amount = .ok next) :
      next.validators = a.1.validators ∧ next.slot = a.1.slot := by
    obtain ⟨_, set⟩ := increaseBalance_ok raised
    obtain ⟨_, rfl⟩ := setBalance_ok set
    exact ⟨rfl, rfl⟩
  cases applyLegacyDeposit_ok ok with
  | topUp _ _ raised =>
    obtain ⟨validators, slot⟩ := raise raised
    exact ⟨slot.trans held.1, fun v found => held.2 v (validators ▸ found)⟩
  | again _ _ _ raised =>
    obtain ⟨validators, slot⟩ := raise raised
    exact ⟨slot.trans held.1, fun v found => held.2 v (validators ▸ found)⟩
  | dropped => exact held
  | @create _ added _ _ withdrawable _ _ _ indexed addedOk _ read written =>
    obtain ⟨validators, -⟩ := exitAtOnce_spec addedOk indexed read written
    have slot := (addValidatorToRegistry_slot addedOk).trans held.1
    have slotKept : next.slot = added.slot := by
      obtain ⟨_, rfl⟩ := setValidator_ok written
      rfl
    refine ⟨slotKept.trans slot, fun v found => ?_⟩
    rw [validators, Array.mem_push] at found
    rcases found with old | rfl
    · exact held.2 v old
    · refine .inr ⟨withdrawable, d, Array.mem_toList_iff.mp member, ?_⟩
      simp only [leftoverValidator, getCurrentEpoch, slot]

/-- What the leftover deposits keep of the state, whatever its balances were.

They write only the lists with one entry for each validator. -/
structure LeftoverFrame (config : Config) (pre : BeaconState preset .hegota)
    (s t : BeaconState preset .pq) : Prop where
  rest : t = { s with
    validators := t.validators
    balances := t.balances
    previousEpochParticipation := t.previousEpochParticipation
    currentEpochParticipation := t.currentEpochParticipation
    inactivityScores := t.inactivityScores }
  /-- The registry keeps every validator, and the new ones are those of leftover deposits. -/
  registry : ∃ fresh : Array Validator, t.validators.data = s.validators.data ++ fresh ∧
    ∀ v ∈ fresh, ∃ withdrawable, ∃ d ∈ (pre.pendingDeposits (by decide)).data,
      addChecked (getCurrentEpoch s) config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY =
        .ok withdrawable ∧
      v = leftoverValidator preset (getCurrentEpoch s) withdrawable d
  previous : Appended s.validators.data.size t.validators.data.size
    (s.previousEpochParticipation (by decide)).data (t.previousEpochParticipation (by decide)).data
  current : Appended s.validators.data.size t.validators.data.size
    (s.currentEpochParticipation (by decide)).data (t.currentEpochParticipation (by decide)).data
  scores : Appended s.validators.data.size t.validators.data.size
    (s.inactivityScores (by decide)).data (t.inactivityScores (by decide)).data
  balancesSize : s.balances.data.size = s.validators.data.size →
    t.balances.data.size = t.validators.data.size
  /-- No balance of an old validator falls. -/
  balances : ∀ i < s.validators.data.size, ∀ b, s.balances.data[i]? = some b →
    ∃ c, t.balances.data[i]? = some c ∧ b ≤ c
  /-- Each new validator has a balance of at least its effective balance. -/
  funded : ∀ i, s.validators.data.size ≤ i → ∀ v, t.validators.data[i]? = some v →
    ∃ b, t.balances.data[i]? = some b ∧ v.effectiveBalance ≤ b

theorem LeftoverFrame.slot {pre : BeaconState preset .hegota} {s t : BeaconState preset .pq}
    (frame : LeftoverFrame config pre s t) : t.slot = s.slot := by rw [frame.rest]

theorem LeftoverFrame.size_le {pre : BeaconState preset .hegota} {s t : BeaconState preset .pq}
    (frame : LeftoverFrame config pre s t) :
    s.validators.data.size ≤ t.validators.data.size := by
  obtain ⟨fresh, eq, -⟩ := frame.registry
  rw [eq, Array.size_append]
  omega

/-- The leftover deposits keep every validator at its position. -/
theorem LeftoverFrame.getElem? {pre : BeaconState preset .hegota} {s t : BeaconState preset .pq}
    (frame : LeftoverFrame config pre s t) {i : Nat} (inside : i < s.validators.data.size) :
    t.validators.data[i]? = s.validators.data[i]? := by
  obtain ⟨fresh, eq, -⟩ := frame.registry
  rw [eq, Array.getElem?_append_left inside]

theorem LeftoverFrame.refl (pre : BeaconState preset .hegota) (s : BeaconState preset .pq) :
    LeftoverFrame config pre s s :=
  ⟨rfl, ⟨#[], by simp, by simp⟩, .refl _ _, .refl _ _, .refl _ _, id,
    fun _ _ b found => ⟨b, found, UInt64.le_refl _⟩,
    fun i le v found => by rw [Array.getElem?_eq_none le] at found; cases found⟩

theorem LeftoverFrame.trans {pre : BeaconState preset .hegota} {s m t : BeaconState preset .pq}
    (one : LeftoverFrame config pre s m) (two : LeftoverFrame config pre m t) :
    LeftoverFrame config pre s t := by
  have le := one.size_le
  refine ⟨?_, ?_, one.previous.trans le two.previous, one.current.trans le two.current,
    one.scores.trans le two.scores, two.balancesSize ∘ one.balancesSize, fun i lt b found => ?_,
    fun i after v found => ?_⟩
  · have second := two.rest
    rw [one.rest] at second
    exact second
  · obtain ⟨a, aEq, aNew⟩ := one.registry
    obtain ⟨b, bEq, bNew⟩ := two.registry
    refine ⟨a ++ b, by rw [bEq, aEq, Array.append_assoc], fun v member => ?_⟩
    rcases Array.mem_append.mp member with old | new
    · exact aNew v old
    · have epoch : getCurrentEpoch m = getCurrentEpoch s := by simp only [getCurrentEpoch, one.slot]
      simpa only [epoch] using bNew v new
  · obtain ⟨c, middle, first⟩ := one.balances i lt b found
    obtain ⟨d, last, second⟩ := two.balances i (by omega) c middle
    exact ⟨d, last, UInt64.le_trans first second⟩
  · by_cases old : i < m.validators.data.size
    · rw [two.getElem? old] at found
      obtain ⟨b, held, le⟩ := one.funded i after v found
      obtain ⟨c, last, more⟩ := two.balances i old b held
      exact ⟨c, last, UInt64.le_trans le more⟩
    · exact two.funded i (by omega) v found

/-- A raised balance is a leftover frame. -/
theorem LeftoverFrame.of_increase {pre : BeaconState preset .hegota}
    {s t : BeaconState preset .pq} {index : ValidatorIndex} {amount : Gwei}
    (raised : increaseBalance s index amount = .ok t) : LeftoverFrame config pre s t := by
  have sizes := sameSizes_increaseBalance raised
  obtain ⟨inside, fits, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
  refine ⟨rfl, ⟨#[], by simp [BeaconState.putBalance], by simp⟩, .refl _ _, .refl _ _, .refl _ _,
    fun size => sizes.2.trans size, fun i lt b found => ?_,
    fun i le v found => by
      rw [show (s.putBalance _ inside _).validators = s.validators from rfl,
        Array.getElem?_eq_none le] at found
      cases found⟩
  simp only [BeaconState.putBalance, Array.getElem?_set]
  split
  · rename_i same
    subst same
    refine ⟨_, rfl, ?_⟩
    rw [Array.getElem?_eq_getElem inside] at found
    cases found
    rw [UInt64.le_iff_toNat_le, toNat_add_of_lt fits]
    exact Nat.le_add_right _ _
  · exact ⟨b, found, UInt64.le_refl _⟩

/-- The leftover deposits form a leftover frame. -/
theorem processLegacyDeposits_frame {pre : BeaconState preset .hegota}
    {post after : BeaconState preset .pq}
    (computed : processLegacyDeposits config pre post = .ok after) :
    LeftoverFrame config pre post after := by
  obtain ⟨created, fold⟩ := processLegacyDeposits_ok computed
  refine foldlM_ok_invariant_of_mem
    (fun a : BeaconState preset .pq × _ => LeftoverFrame config pre post a.1)
    (fun a d b member held ok => held.trans ?_) (.refl _ _) fold
  obtain ⟨next, more⟩ := b
  obtain ⟨s, known⟩ := a
  cases applyLegacyDeposit_ok ok with
  | topUp _ _ raised => exact .of_increase raised
  | again _ _ _ raised => exact .of_increase raised
  | dropped => exact .refl _ _
  | @create _ _ _ _ withdrawable _ _ _ indexed addedOk delay read written =>
    obtain ⟨validators, balances, -⟩ := exitAtOnce_spec addedOk indexed read written
    have epoch := congrArg (computeEpochAtSlot preset) (addValidatorToRegistry_slot addedOk)
    change getCurrentEpoch _ = getCurrentEpoch _ at epoch
    rw [epoch] at validators delay
    obtain ⟨run, rfl⟩ := addValidatorToRegistry_ok addedOk
    obtain ⟨_, rfl⟩ := setValidator_ok written
    refine ⟨rfl, ⟨#[leftoverValidator preset (getCurrentEpoch s) withdrawable d], ?_, ?_⟩, ?_, ?_,
      ?_, ?_, ?_, ?_⟩
    · exact validators
    · intro v hv
      rw [List.mem_toArray.mp hv |> List.mem_singleton.mp]
      exact ⟨_, d, Array.mem_toList_iff.mp member, delay, rfl⟩
    · rw [validators, Array.size_push]
      exact .of_entry (run.previousOk (by decide))
    · rw [validators, Array.size_push]
      exact .of_entry (run.currentOk (by decide))
    · rw [validators, Array.size_push]
      exact .of_entry (run.scoresOk (by decide))
    · intro same
      rw [validators, Array.size_push]
      change run.balances.data.size = _
      rw [run.balances_eq_push ((run.positionOk (by decide)).trans same.symm),
        Array.size_push, same]
    · intro i lt b found
      refine ⟨b, ?_, UInt64.le_refl _⟩
      change run.balances.data[i]? = _
      rw [run.balancesOk, run.positionOk (by decide), ite_eq_right (by omega), found]
    · intro i le v found
      rw [validators, Array.getElem?_push] at found
      split at found
      · rename_i last
        have le := validatorOfDeposit_effectiveBalance_le (preset := preset) (fork := .pq)
          (requestPubkey (leftoverKey d)) d.withdrawalCredentials d.amount
          (xmssPubkey := leftoverKey d) (vrfRoot := computeLegacyVrfRoot d.pubkey.bytes)
        rw [← Option.some.inj found]
        refine ⟨d.amount, ?_, le⟩
        change run.balances.data[i]? = _
        rw [run.balancesOk, run.positionOk (by decide), ite_eq_left last]
      · rw [Array.getElem?_eq_none le] at found
        cases found

/-- The leftover deposits add at most one validator for each deposit of the queue. -/
theorem processLegacyDeposits_size_le {pre : BeaconState preset .hegota}
    {post after : BeaconState preset .pq}
    (computed : processLegacyDeposits config pre post = .ok after) :
    after.validators.data.size ≤
      post.validators.data.size + (pre.pendingDeposits (by decide)).data.size := by
  obtain ⟨created, fold⟩ := processLegacyDeposits_ok computed
  rw [← Array.length_toList (xs := (pre.pendingDeposits (by decide)).data)]
  clear computed
  generalize (pre.pendingDeposits (by decide)).data.toList = queue at fold
  generalize ({} : Std.TreeMap XMSSPubkey ValidatorIndex) = known at fold
  induction queue generalizing post known with
  | nil => cases fold; exact Nat.le_refl _
  | cons d queue ih =>
    rw [List.foldlM_cons] at fold
    obtain ⟨⟨next, more⟩, ok, rest⟩ := bind_ok_iff.mp fold
    have one : next.validators.data.size ≤ post.validators.data.size + 1 := by
      cases applyLegacyDeposit_ok ok with
      | topUp _ _ raised | again _ _ _ raised =>
        exact Nat.le_succ_of_le (Nat.le_of_eq (sameSizes_increaseBalance raised).1)
      | dropped => exact Nat.le_succ _
      | create _ _ _ indexed addedOk _ read written =>
        rw [(exitAtOnce_spec addedOk indexed read written).1, Array.size_push]
        exact Nat.le_refl _
    have := ih _ rest
    rw [List.length_cons]
    omega

/-- The leftover deposits carry each relation that the mutators of an epoch carry. -/
theorem processLegacyDeposits_of_laws {R : BeaconState preset .pq → BeaconState preset .pq → Prop}
    (laws : EpochFrameCoreLaws R) {pre : BeaconState preset .hegota}
    {post after : BeaconState preset .pq}
    (computed : processLegacyDeposits config pre post = .ok after) : R post after :=
  processLegacyDeposits_of R laws.refl laws.trans laws.increaseBalance
    (fun added => laws.addValidatorToRegistry added fun before => absurd before (by decide))
    (fun _ _ read delay written => laws.setValidator_of_sameBalance written read rfl rfl fun _ =>
      UInt64.le_iff_toNat_le.mpr (by dsimp only; have := (addChecked_ok_iff.mp delay).2; omega))
    computed

/-- The leftover deposits form a mutator frame. -/
theorem frame_processLegacyDeposits {pre : BeaconState preset .hegota}
    {post after : BeaconState preset .pq}
    (computed : processLegacyDeposits config pre post = .ok after) : MutatorFrame post after :=
  processLegacyDeposits_of_laws mutatorEpochFrameLaws.toEpochFrameCoreLaws computed

/-- The leftover deposits slash no validator. -/
theorem LeftoverFrame.slashed {pre : BeaconState preset .hegota} {s t : BeaconState preset .pq}
    (frame : LeftoverFrame config pre s t) (position : Nat) :
    slashedFlagAt t position = slashedFlagAt s position ∨
      (slashedFlagAt s position = none ∧ slashedFlagAt t position = some false) := by
  unfold slashedFlagAt
  by_cases old : position < s.validators.data.size
  · exact .inl (by rw [frame.getElem? old])
  · obtain ⟨fresh, eq, new⟩ := frame.registry
    rw [Array.getElem?_eq_none (Nat.le_of_not_lt old)]
    cases found : t.validators.data[position]? with
    | none => exact .inl rfl
    | some v =>
      refine .inr ⟨rfl, ?_⟩
      rw [eq, Array.getElem?_append_right (Nat.le_of_not_lt old)] at found
      obtain ⟨_, _, -, -, rfl⟩ := new v (Array.mem_of_getElem? found)
      rfl

/-- A leftover deposit whose amount is lost.

No validator of the Heze registry holds its key, and it has BLS withdrawal credentials. -/
def LeftoverLost (pre : BeaconState preset .hegota) (deposit : PendingDeposit) : Prop :=
  (knownKeys pre)[deposit.pubkey]? = none ∧
    deposit.withdrawalCredentials[0] = BLS_WITHDRAWAL_PREFIX[0]

instance (pre : BeaconState preset .hegota) (deposit : PendingDeposit) :
    Decidable (LeftoverLost pre deposit) := inferInstanceAs (Decidable (_ ∧ _))

/-- What the leftover deposits `queue` do to the upgraded state `post`, with `created` after them.

The slot and the queue stay, and the registry only grows at its end.

Each new validator is that of a deposit of the queue. -/
structure LeftoversApplied (config : Config) (pre : BeaconState preset .hegota)
    (post : BeaconState preset .pq) (queue : List PendingDeposit)
    (after : BeaconState preset .pq) (created : Std.TreeMap XMSSPubkey ValidatorIndex) : Prop where
  slot : after.slot = post.slot
  matched : BalancesMatch after
  pendingDeposits : after.pendingDeposits = post.pendingDeposits
  /-- The new validators, in the order of the deposits that created them. -/
  registry : ∃ created : List PendingDeposit, ∃ withdrawable,
    after.validators.data = post.validators.data ++
      (created.map (leftoverValidator preset (getCurrentEpoch post) withdrawable)).toArray ∧
    (created ≠ [] → addChecked (getCurrentEpoch post)
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY = .ok withdrawable) ∧
    created.Sublist queue ∧
    (∀ d ∈ created, (knownKeys pre)[d.pubkey]? = none ∧
      d.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0]) ∧
    (created.map leftoverKey).Nodup
  /-- The dictionary holds the keys of the new validators, at their positions. -/
  dictionary : ∀ key (index : ValidatorIndex), created[key]? = some index →
    post.validators.data.size ≤ index.toNat ∧
      (after.validators.data[index.toNat]?).map (·.xmssPubkey) = some key
  complete : ∀ i, post.validators.data.size ≤ i → ∀ v, after.validators.data[i]? = some v →
    ∃ index, created[v.xmssPubkey]? = some index
  /-- The amounts go to balances, except for the deposits that are lost. -/
  ether : balanceSum after + pendingAmount (queue.filter (LeftoverLost pre ·)) =
    balanceSum post + pendingAmount queue

/-- A raised balance keeps what the leftover deposits did, with the deposit credited. -/
private theorem LeftoversApplied.raise {pre : BeaconState preset .hegota}
    {post mid next : BeaconState preset .pq} {queue : List PendingDeposit}
    {created : Std.TreeMap XMSSPubkey ValidatorIndex} {deposit : PendingDeposit}
    {index : ValidatorIndex} (held : LeftoversApplied config pre post queue mid created)
    (kept : ¬LeftoverLost pre deposit)
    (raised : increaseBalance mid index deposit.amount = .ok next) :
    LeftoversApplied config pre post (queue ++ [deposit]) next created := by
  have sum := balanceSum_increaseBalance raised
  have matched := balancesMatch_of_sameSizes (sameSizes_increaseBalance raised) held.matched
  obtain ⟨_, set⟩ := increaseBalance_ok raised
  obtain ⟨_, rfl⟩ := setBalance_ok set
  obtain ⟨fresh, withdrawable, registry, delay, sub, each, distinct⟩ := held.registry
  refine ⟨held.slot, matched, held.pendingDeposits, ⟨fresh, withdrawable, registry, delay,
    sub.trans (List.sublist_append_left _ _), each, distinct⟩, held.dictionary, held.complete, ?_⟩
  have ether := held.ether
  simp only [List.filter_append, pendingAmount, List.map_append, List.sum_append] at ether ⊢
  simp only [List.filter_cons, kept, decide_false, Bool.false_eq_true, ↓reduceIte,
    List.filter_nil, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] at ether ⊢
  omega

/-- One more deposit extends what the leftover deposits did. -/
private theorem LeftoversApplied.step {pre : BeaconState preset .hegota}
    {post mid next : BeaconState preset .pq} {queue : List PendingDeposit}
    {created more : Std.TreeMap XMSSPubkey ValidatorIndex} {deposit : PendingDeposit}
    (held : LeftoversApplied config pre post queue mid created)
    (one : LeftoverStep config (knownKeys pre) mid created deposit next more) :
    LeftoversApplied config pre post (queue ++ [deposit]) next more := by
  cases one with
  | topUp known _ raised => exact held.raise (fun lost => by simp [lost.1] at known) raised
  | again _ notBls _ raised => exact held.raise (fun lost => notBls lost.2) raised
  | dropped unknown bls =>
    obtain ⟨fresh, withdrawable, registry, delay, sub, each, distinct⟩ := held.registry
    refine ⟨held.slot, held.matched, held.pendingDeposits, ⟨fresh, withdrawable, registry, delay,
      sub.trans (List.sublist_append_left _ _), each, distinct⟩, held.dictionary, held.complete, ?_⟩
    have ether := held.ether
    have lost : LeftoverLost pre deposit := ⟨unknown, bls⟩
    simp only [List.filter_append, pendingAmount, List.map_append, List.sum_append] at ether ⊢
    simp only [List.filter_cons, lost, decide_true, ↓reduceIte,
      List.filter_nil, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] at ether ⊢
    omega
  | @create index added _ validator withdrawable unknown notBls absent indexed addedOk delay read
      written =>
    have grown := addValidatorToRegistry_push addedOk held.matched
    have addedMatched := balancesMatch_addValidatorToRegistry addedOk held.matched
    obtain ⟨validators, balances, -⟩ := exitAtOnce_spec addedOk indexed read written
    have epoch : getCurrentEpoch added = getCurrentEpoch post := by
      simp only [getCurrentEpoch, addValidatorToRegistry_slot addedOk, held.slot]
    have queueKept : next.pendingDeposits = mid.pendingDeposits ∧ next.slot = mid.slot := by
      obtain ⟨_, rfl⟩ := setValidator_ok written
      obtain ⟨_, rfl⟩ := addValidatorToRegistry_ok addedOk
      exact ⟨rfl, rfl⟩
    rw [epoch] at validators delay
    obtain ⟨fresh, before, registry, delayBefore, sub, each, distinct⟩ := held.registry
    have same : fresh = [] ∨ before = withdrawable := by
      by_cases none : fresh = []
      · exact .inl none
      · exact .inr (Except.ok.inj ((delayBefore none).symm.trans delay))
    have size : post.validators.data.size ≤ mid.validators.data.size := by
      rw [registry]; simp
    have lost : ¬LeftoverLost pre deposit := fun lost => notBls lost.2
    have newKey : (validatorOfDeposit preset .pq (requestPubkey (leftoverKey deposit))
        deposit.withdrawalCredentials deposit.amount (leftoverKey deposit)
        (computeLegacyVrfRoot deposit.pubkey.bytes)).xmssPubkey = leftoverKey deposit := rfl
    refine ⟨queueKept.2.trans held.slot, ?_, queueKept.1.trans held.pendingDeposits,
      ⟨fresh ++ [deposit], withdrawable, ?_, fun _ => delay, sub.append (List.Sublist.refl _), ?_,
        ?_⟩, ?_, ?_, ?_⟩
    · exact balancesMatch_of_sameSizes (sameSizes_setValidator written) addedMatched
    · rw [validators, registry]
      rcases same with rfl | rfl <;> simp [leftoverValidator]
    · intro d member
      rcases List.mem_append.mp member with old | new
      · exact each d old
      · rw [List.mem_singleton.mp new]
        exact ⟨unknown, notBls⟩
    · -- The key is new, since the dictionary holds the key of every validator created before.
      rw [List.map_append, List.nodup_append]
      refine ⟨distinct, by simp, ?_⟩
      intro key member other single equal
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at single
      subst single equal
      obtain ⟨position, inside, atPosition⟩ := List.getElem_of_mem member
      have found : mid.validators.data[post.validators.data.size + position]? =
          some (leftoverValidator preset (getCurrentEpoch post) before
            (fresh[position]'(by simpa using inside))) := by
        rw [registry, Array.getElem?_append_right (by omega)]
        simp [List.getElem?_eq_getElem (show position < fresh.length by simpa using inside)]
      obtain ⟨_, holds⟩ := held.complete _ (Nat.le_add_right _ _) _ found
      rw [show (leftoverValidator preset (getCurrentEpoch post) before
        (fresh[position]'(by simpa using inside))).xmssPubkey = leftoverKey deposit by
          simpa [leftoverValidator, validatorOfDeposit, validatorOfRounded] using atPosition,
        absent] at holds
      cases holds
    · intro key position found
      rw [Std.TreeMap.getElem?_insert] at found
      split at found
      · rename_i hit
        have equal := Std.LawfulEqCmp.eq_of_compare hit
        cases found
        rw [indexed, validators]
        exact ⟨size, by simp [validatorOfDeposit, validatorOfRounded, equal]⟩
      · obtain ⟨le, atIndex⟩ := held.dictionary key position found
        refine ⟨le, ?_⟩
        rw [validators, Array.getElem?_push]
        split
        · rename_i last
          rw [last, Array.getElem?_eq_none (Nat.le_refl _)] at atIndex
          cases atIndex
        · exact atIndex
    · intro i le v found
      rw [validators, Array.getElem?_push] at found
      split at found
      · have key : v.xmssPubkey = leftoverKey deposit := by
          rw [← Option.some.inj found]
          rfl
        exact ⟨index, by rw [key, Std.TreeMap.getElem?_insert_self]⟩
      · obtain ⟨other, holds⟩ := held.complete i le v found
        rw [Std.TreeMap.getElem?_insert]
        split
        · exact ⟨_, rfl⟩
        · exact ⟨other, holds⟩
    · have ether := held.ether
      have sum : balanceSum next = balanceSum mid + deposit.amount.toNat := by
        simp [balanceSum, balances, grown.2]
      simp only [List.filter_append, pendingAmount, List.map_append, List.sum_append] at ether ⊢
      simp only [List.filter_cons, lost, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.filter_nil, List.map_nil, List.sum_nil, List.map_cons, List.sum_cons] at ether ⊢
      omega

/-- **The leftover deposits conserve ether, apart from those that are lost.**

They also keep every validator of the registry.

They add one for each new pair of BLS key and withdrawal credentials. -/
theorem processLegacyDeposits_applied {pre : BeaconState preset .hegota}
    {post after : BeaconState preset .pq} (matched : BalancesMatch post)
    (computed : processLegacyDeposits config pre post = .ok after) :
    ∃ created, LeftoversApplied config pre post
      (pre.pendingDeposits (by decide)).data.toList after created := by
  obtain ⟨created, fold⟩ := processLegacyDeposits_ok computed
  refine ⟨created, ?_⟩
  -- Prove it for each prefix of the queue.
  suffices ∀ (rest done : List PendingDeposit) (mid : BeaconState preset .pq) (known : _)
      (final : BeaconState preset .pq × Std.TreeMap XMSSPubkey ValidatorIndex),
      LeftoversApplied config pre post done mid known →
      rest.foldlM (applyLegacyDeposit config (knownKeys pre)) (mid, known) = .ok final →
      LeftoversApplied config pre post (done ++ rest) final.1 final.2 by
    have start : LeftoversApplied config pre post [] post {} := by
      refine ⟨rfl, matched, rfl, ⟨[], 0, by simp, by simp, .refl _, by simp, by simp⟩,
        fun key index found => ?_, fun i le v found => ?_, by simp [pendingAmount]⟩
      · rw [Std.TreeMap.getElem?_emptyc] at found
        cases found
      · rw [Array.getElem?_eq_none le] at found
        cases found
    exact this _ [] post {} _ start fold
  intro rest
  induction rest with
  | nil =>
    intro done mid known final held ok
    cases ok
    simpa using held
  | cons deposit rest ih =>
    intro done mid known final held ok
    rw [List.foldlM_cons] at ok
    obtain ⟨⟨next, more⟩, stepOk, restOk⟩ := bind_ok_iff.mp ok
    rw [show done ++ deposit :: rest = (done ++ [deposit]) ++ rest by simp]
    refine ih (done ++ [deposit]) next more final (held.step (applyLegacyDeposit_ok stepOk)) restOk

end IzarUpgrade

end EthLib.Consensus
