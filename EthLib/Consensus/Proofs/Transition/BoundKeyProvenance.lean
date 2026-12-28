module

public import EthLib.Consensus.Proofs.Transition.BoundKeySteps
public import EthLib.Consensus.Proofs.Transition.DepositBinding
public import EthLib.Consensus.Proofs.Transition.ChainRoots
import EthLib.Consensus.Proofs.Transition.ActiveKept

/-!
# Proofs: who holds the key that a legacy deposit carried across the upgrade binds

Take a deposit pending at the upgrade to Izar that names a BLS key.

From Izar it reaches the validator that holds its bound key (`validatorDepositRecordPubkey`).

That key is the request form of the hash of its BLS key and its credentials.

Take a run from the first Izar state, while the deposit waits.

Each holder of that key comes from the upgrade, or from a legacy deposit pending at the upgrade.

That deposit has the same record key.

Such a holder pays the address in the credentials of that deposit.

Izar stores that address, and not the prefix or the 11 bytes before the address.

While no validator holds its key, the deposits ahead of it name a BLS key or reach a validator.

So a validator that a deposit request names by an XMSS key cannot take the key first.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## Lists split at the first occurrence -/

/-- A member of a list splits it at its first occurrence. -/
private theorem exists_split_first {α : Type} {a : α} :
    ∀ {l : List α}, a ∈ l → ∃ front back, l = front ++ a :: back ∧ a ∉ front
  | x :: l, member => by
    by_cases same : x = a
    · exact ⟨[], l, by rw [same]; rfl, by simp⟩
    · obtain ⟨front, back, rfl, fresh⟩ :=
        exists_split_first ((List.mem_cons.mp member).resolve_left (Ne.symm same))
      exact ⟨x :: front, back, rfl, by simp [Ne.symm same, fresh]⟩

/-- The split of a list at the first occurrence of a member is unique. -/
private theorem split_first_unique {α : Type} {a : α} :
    ∀ {front other back back' : List α}, front ++ a :: back = other ++ a :: back' →
      a ∉ front → a ∉ other → front = other
  | [], [], _, _, _, _, _ => rfl
  | [], x :: other, _, _, same, _, fresh => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at same
    exact absurd (same.1 ▸ List.mem_cons_self) fresh
  | x :: front, [], _, _, same, fresh, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at same
    exact absurd (same.1 ▸ List.mem_cons_self) fresh
  | x :: front, y :: other, _, _, same, fresh, fresh' => by
    simp only [List.cons_append, List.cons.injEq] at same
    obtain ⟨rfl, rest⟩ := same
    rw [split_first_unique rest (fun inside => fresh (List.mem_cons_of_mem _ inside))
      (fun inside => fresh' (List.mem_cons_of_mem _ inside))]

/-! ## Targets of deposits -/

/-- From Izar the record key of a deposit is the one Izar computes. -/
theorem validatorDepositRecordPubkey_of_izar_le {fork : Fork} (izar : .pq ≤ fork) :
    validatorDepositRecordPubkey fork = validatorDepositRecordPubkey .pq := by
  have atPq : Fork.pq ≤ Fork.pq := by decide
  funext pubkey withdrawalCredentials
  simp only [validatorDepositRecordPubkey, izar, atPq, ↓reduceIte]

/-- From Izar the record key of a deposit is a request form, which names no BLS key. -/
theorem isLegacyPubkey_validatorDepositRecordPubkey_izar {fork : Fork} (izar : .pq ≤ fork)
    (pubkey : BLSPubkey) (withdrawalCredentials : Bytes32) :
    isLegacyPubkey (validatorDepositRecordPubkey fork pubkey withdrawalCredentials).bytes =
      false := by
  simp only [validatorDepositRecordPubkey, izar, ↓reduceIte]
  exact isLegacyPubkey_requestPubkey _

/-- The target of a deposit reads only the keys of the registry. -/
theorem depositTargetPosition_eq_of_keys {fork : Fork} {state after : BeaconState preset fork}
    (keys : validatorKeys after = validatorKeys state) (pubkey : BLSPubkey)
    (withdrawalCredentials : Bytes32) :
    depositTargetPosition after pubkey withdrawalCredentials =
      depositTargetPosition state pubkey withdrawalCredentials := by
  have arrays : after.validators.data.map (·.pubkey) = state.validators.data.map (·.pubkey) :=
    Array.toList_inj.mp (by simpa [validatorKeys] using keys)
  have found := congrArg
    (Array.findIdx? (· == validatorDepositRecordPubkey fork pubkey withdrawalCredentials)) arrays
  simp only [Array.findIdx?_map, Function.comp_def] at found
  exact found

/-- Two deposits with one record key reach one validator. -/
theorem depositTargetPosition_eq_of_record {fork : Fork} {state : BeaconState preset fork}
    {one other : PendingDeposit}
    (same : validatorDepositRecordPubkey fork one.pubkey one.withdrawalCredentials =
      validatorDepositRecordPubkey fork other.pubkey other.withdrawalCredentials) :
    depositTargetPosition state one.pubkey one.withdrawalCredentials =
      depositTargetPosition state other.pubkey other.withdrawalCredentials := by
  unfold depositTargetPosition
  rw [same]

/-- A deposit whose target is not exited reads no exit; one whose validator exits reaches it. -/
theorem depositTargetPosition_ne_none_of_status {fork : Fork} {state : BeaconState preset fork}
    {nextEpoch : Epoch} {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32} {withdrawn : Bool}
    (status : depositTargetStatus state nextEpoch pubkey withdrawalCredentials =
      .ok (true, withdrawn)) :
    depositTargetPosition state pubkey withdrawalCredentials ≠ none := fun unknown => by
  rw [depositTargetStatus_of_not_mem unknown] at status
  cases status

/-- After a validator with the record key of a deposit is appended, the deposit reaches one. -/
theorem depositTargetPosition_push_ne_none {fork : Fork} {state after : BeaconState preset fork}
    {v : Validator} (pushed : after.validators.data = state.validators.data.push v)
    {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    (named : v.pubkey = validatorDepositRecordPubkey fork pubkey withdrawalCredentials) :
    depositTargetPosition after pubkey withdrawalCredentials ≠ none := by
  unfold depositTargetPosition
  rw [pushed, Array.findIdx?_push]
  simp [named]

/-! ## The deposit, the run and the premise -/

/-- A deposit pending at the first Izar state that names a BLS key, without BLS credentials.

A deposit with BLS credentials for a key of no validator is lost, as from Heze.

That is `applyPendingDeposit_zeroFilled_lost`. -/
structure CarriedLegacyDeposit (p : BeaconState preset .pq) (d : PendingDeposit) : Prop where
  queued : d ∈ (p.pendingDeposits (by decide)).data
  legacy : isLegacyPubkey d.pubkey.bytes = true
  credentials : d.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0]

/-- A holder at position `i` of a bound key comes from the upgrade, or from a deposit.

That deposit was pending at the first Izar state `p`, and names a BLS key.

Its record key is the key of the holder.

It pays the address in that deposit's credentials.

A holder from the upgrade pays the address that it had at `p`.

That is the one in its old execution credentials (`upgradeToIzar1880_key_cases`). -/
def BoundKeyHolder (p : BeaconState preset .pq) (i : Nat) (v : Validator) : Prop :=
  (∃ w, p.validators.data[i]? = some w ∧ w.pubkey = v.pubkey ∧
      v.executionAddress = w.executionAddress) ∨
    ∃ origin ∈ (p.pendingDeposits (by decide)).data, isLegacyPubkey origin.pubkey.bytes = true ∧
      validatorDepositRecordPubkey .pq origin.pubkey origin.withdrawalCredentials = v.pubkey ∧
      v.executionAddress = depositExecutionAddress origin.withdrawalCredentials

/-- What a state holds of the deposit `d` carried from `p`, with a view of the queue.

The view is `pending`, the deposits still to read, then `postponed`, those moved to its end.

Outside a pass over the queue, `pending` is the queue and `postponed` is empty.

- Each key of the registry is a request form, which names no BLS key.
- Each deposit of the view that names a BLS key was pending at `p`.
- While `d` is in the view, each holder of its bound key is a `BoundKeyHolder`.
- While no validator holds that key, each deposit ahead of the first `d` names a BLS key.
  Or it reaches a validator.
- A postponed `d` reaches a validator.
- The balances match the registry when they match at `p`. -/
structure BoundKeyView {fork : Fork} (p : BeaconState preset .pq) (d : PendingDeposit)
    (s : BeaconState preset fork) (pending postponed : List PendingDeposit) : Prop where
  requestKeys : ∀ v ∈ s.validators.data, isLegacyPubkey v.pubkey.bytes = false
  legacyQueued : ∀ e ∈ pending ++ postponed, isLegacyPubkey e.pubkey.bytes = true →
    e ∈ (p.pendingDeposits (by decide)).data
  holders : d ∈ pending ++ postponed → ∀ (i : Nat) (v : Validator),
    s.validators.data[i]? = some v →
    v.pubkey = validatorDepositRecordPubkey .pq d.pubkey d.withdrawalCredentials →
    BoundKeyHolder p i v
  ahead : d ∈ pending → depositTargetPosition s d.pubkey d.withdrawalCredentials = none →
    ∀ front back, pending = front ++ d :: back → d ∉ front → ∀ e ∈ front,
      isLegacyPubkey e.pubkey.bytes = true ∨
        depositTargetPosition s e.pubkey e.withdrawalCredentials ≠ none
  postponedHeld : d ∈ postponed →
    depositTargetPosition s d.pubkey d.withdrawalCredentials ≠ none
  balancesMatch : BalancesMatch p → BalancesMatch s

/-- **The provenance of the key bound by a carried legacy deposit.**

The view of `BoundKeyView` with the queue of the state and nothing postponed. -/
def BoundKeyProvenance {fork : Fork} (p : BeaconState preset .pq) (d : PendingDeposit)
    (s : BeaconState preset fork) (izar : .pq ≤ fork) : Prop :=
  BoundKeyView p d s (s.pendingDeposits (Nat.le_trans (by decide) izar)).data.toList []

namespace BoundKeyView

variable {fork : Fork} {p : BeaconState preset .pq} {d : PendingDeposit}

/-- A state with the same registry and balances holds the same view. -/
theorem of_validators {s t : BeaconState preset fork} {pending postponed : List PendingDeposit}
    (view : BoundKeyView p d s pending postponed) (validators : t.validators = s.validators)
    (balances : t.balances = s.balances) : BoundKeyView p d t pending postponed := by
  have target : ∀ pubkey withdrawalCredentials,
      depositTargetPosition t pubkey withdrawalCredentials =
        depositTargetPosition s pubkey withdrawalCredentials := fun _ _ => by
    unfold depositTargetPosition
    rw [validators]
  refine ⟨fun v member => view.requestKeys v (validators ▸ member), view.legacyQueued,
    fun member i v found => view.holders member i v (validators ▸ found),
    fun member absent front back split fresh e inFront => ?_,
    fun member => target _ _ ▸ view.postponedHeld member, fun base => ?_⟩
  · rw [target] at absent ⊢
    exact view.ahead member absent front back split fresh e inFront
  · have matched := view.balancesMatch base
    unfold BalancesMatch at matched ⊢
    rw [validators, balances]
    exact matched

/-- A deposit whose validator exits moves to the postponed ones. -/
theorem move {s : BeaconState preset fork} {e : PendingDeposit}
    {pending postponed : List PendingDeposit} {nextEpoch : Epoch}
    (view : BoundKeyView p d s (e :: pending) postponed)
    (status : depositTargetStatus s nextEpoch e.pubkey e.withdrawalCredentials =
      .ok (true, false)) :
    BoundKeyView p d s pending (postponed ++ [e]) := by
  have reached := depositTargetPosition_ne_none_of_status status
  have inView : ∀ {x}, x ∈ pending ++ (postponed ++ [e]) → x ∈ (e :: pending) ++ postponed := by
    intro x member
    rcases List.mem_append.mp member with early | late
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ early)
    · rcases List.mem_append.mp late with old | last
      · exact List.mem_append_right _ old
      · rw [List.mem_singleton.mp last]
        exact List.mem_append_left _ List.mem_cons_self
  refine ⟨view.requestKeys, fun x member => view.legacyQueued x (inView member),
    fun member => view.holders (inView member),
    fun member absent front back split fresh x inFront => ?_, fun member => ?_,
    view.balancesMatch⟩
  · by_cases same : e = d
    · subst same
      exact absurd absent reached
    · exact view.ahead (List.mem_cons_of_mem _ member) absent (e :: front) back
        (by rw [split]; rfl) (by simp [Ne.symm same, fresh]) x (List.mem_cons_of_mem _ inFront)
  · rcases List.mem_append.mp member with early | late
    · exact view.postponedHeld early
    · rw [List.mem_singleton] at late
      subst late
      exact reached

/-- A deposit applied by the pass keeps the view.

A validator it adds holds the record key of the deposit, at the end of the registry.

If that is the bound key of `d`, the deposit names a BLS key.

An XMSS-named one would be ahead of `d` with no validator to reach. -/
theorem apply (carried : CarriedLegacyDeposit p d) (izar : .pq ≤ fork)
    {s t : BeaconState preset fork}
    {e : PendingDeposit} {pending postponed : List PendingDeposit}
    (view : BoundKeyView p d s (e :: pending) postponed)
    (computed : applyPendingDeposit config checks s e = .ok t) :
    BoundKeyView p d t pending postponed := by
  have earlier : ∀ {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32},
      depositTargetPosition t pubkey withdrawalCredentials = none →
        depositTargetPosition s pubkey withdrawalCredentials = none :=
    fun unknown => depositTargetPosition_applyPendingDeposit computed unknown
  have matched := (frame_applyPendingDeposit computed).toFrame.balancesMatch
  have inView : ∀ {x}, x ∈ pending ++ postponed → x ∈ (e :: pending) ++ postponed :=
    fun member => by simp_all
  have legacyQueued : ∀ x ∈ pending ++ postponed, isLegacyPubkey x.pubkey.bytes = true →
      x ∈ (p.pendingDeposits (by decide)).data :=
    fun x member => view.legacyQueued x (inView member)
  -- The first `d` of the view after `e` is the first one after `e` too, unless `e` is `d`.
  have aheadOf : ∀ {front back : List PendingDeposit}, e ≠ d → pending = front ++ d :: back →
      d ∉ front → depositTargetPosition s d.pubkey d.withdrawalCredentials = none →
      ∀ x ∈ front, isLegacyPubkey x.pubkey.bytes = true ∨
        depositTargetPosition s x.pubkey x.withdrawalCredentials ≠ none :=
    by
      intro front back other split fresh absent x inFront
      exact view.ahead (by rw [split]; simp) absent (e :: front) back (by rw [split]; rfl)
        (by simp [Ne.symm other, fresh]) x (List.mem_cons_of_mem _ inFront)
  rcases applyPendingDeposit_registry_izar izar computed with ⟨same, skipped⟩ |
    ⟨unknown, v, pushed, key, -, address⟩
  · have target : ∀ pubkey withdrawalCredentials,
        depositTargetPosition t pubkey withdrawalCredentials =
          depositTargetPosition s pubkey withdrawalCredentials := fun _ _ => by
      unfold depositTargetPosition
      rw [same]
    refine ⟨fun w member => view.requestKeys w (same ▸ member), legacyQueued,
      fun member i w found => view.holders (inView member) i w (same ▸ found),
      fun member absent front back split fresh x inFront => ?_,
      fun member => target _ _ ▸ view.postponedHeld (by simp [member]),
      fun base => matched (view.balancesMatch base)⟩
    rw [target] at absent ⊢
    by_cases other : e = d
    · -- A carried deposit for a key of no validator adds one, since its credentials are not BLS.
      exact absurd (skipped (other ▸ absent)) (other ▸ carried.credentials)
    · exact aheadOf other split fresh absent x inFront
  · have atEnd : ∀ (i : Nat) (w : Validator), t.validators.data[i]? = some w →
        s.validators.data[i]? = some w ∨ (i = s.validators.data.size ∧ w = v) := by
      intro i w found
      rw [pushed, Array.getElem?_push] at found
      split at found
      · exact .inr ⟨‹_›, (Option.some.inj found).symm⟩
      · exact .inl found
    have keyIzar : v.pubkey = validatorDepositRecordPubkey .pq e.pubkey e.withdrawalCredentials :=
      by rw [key, validatorDepositRecordPubkey_of_izar_le izar]
    -- The new holder of the bound key of `d`, if any, was created by a legacy deposit.
    have newHolder : d ∈ pending ++ postponed →
        v.pubkey = validatorDepositRecordPubkey .pq d.pubkey d.withdrawalCredentials →
        BoundKeyHolder p s.validators.data.size v := by
      intro member named
      cases legacy : isLegacyPubkey e.pubkey.bytes
      · -- An XMSS-named deposit would be ahead of `d`, with no validator to reach.
        exfalso
        have absent : depositTargetPosition s d.pubkey d.withdrawalCredentials = none := by
          rw [depositTargetPosition_eq_of_record (one := d) (other := e)
            (by rw [validatorDepositRecordPubkey_of_izar_le izar]; exact named.symm.trans keyIzar)]
          exact unknown
        rcases List.mem_append.mp member with early | late
        · have other : e ≠ d := fun same => by rw [same, carried.legacy] at legacy; cases legacy
          obtain ⟨front, back, split, fresh⟩ := exists_split_first early
          rcases view.ahead (by rw [split]; simp) absent (e :: front) back (by rw [split]; rfl)
              (by simp [Ne.symm other, fresh]) e List.mem_cons_self with legacy' | reached
          · rw [legacy] at legacy'
            cases legacy'
          · exact reached unknown
        · exact view.postponedHeld (by simp [late]) absent
      · exact .inr ⟨e, view.legacyQueued e (by simp) legacy, legacy, keyIzar.symm,
          address⟩
    refine ⟨fun w member => ?_, legacyQueued, fun member i w found named => ?_,
      fun member absent front back split fresh x inFront => ?_,
      fun member reached => view.postponedHeld (by simp [member]) (earlier reached),
      fun base => matched (view.balancesMatch base)⟩
    · rw [pushed, Array.mem_push] at member
      rcases member with old | rfl
      · exact view.requestKeys w old
      · rw [key]
        exact isLegacyPubkey_validatorDepositRecordPubkey_izar izar _ _
    · rcases atEnd i w found with old | ⟨rfl, rfl⟩
      · exact view.holders (inView member) i w old named
      · exact newHolder member named
    · have absentBefore := earlier absent
      by_cases other : e = d
      · -- `d` itself adds the holder of its key.
        subst other
        exact absurd absent (depositTargetPosition_push_ne_none pushed key)
      · exact (aheadOf other split fresh absentBefore x inFront).imp_right
          fun reached later => reached (earlier later)

/-- After a pass, the postponed deposits join the end of the view. -/
theorem close {s : BeaconState preset fork} {pending postponed : List PendingDeposit}
    (view : BoundKeyView p d s pending postponed) :
    BoundKeyView p d s (pending ++ postponed) [] := by
  refine ⟨view.requestKeys, fun x member => view.legacyQueued x (by simpa using member),
    fun member => view.holders (by simpa using member),
    fun member absent front back split fresh x inFront => ?_, nofun, view.balancesMatch⟩
  by_cases early : d ∈ pending
  · obtain ⟨front', back', rfl, fresh'⟩ := exists_split_first early
    have same := split_first_unique (back := back) (back' := back' ++ postponed)
      (by rw [← split]; simp) fresh fresh'
    subst same
    exact view.ahead early absent front back' rfl fresh x inFront
  · exact absurd absent (view.postponedHeld ((List.mem_append.mp member).resolve_left early))

end BoundKeyView

namespace BoundKeyProvenance

variable {fork : Fork} {izar : .pq ≤ fork} {p : BeaconState preset .pq} {d : PendingDeposit}

/-- A step that keeps the registry and only appends to the queue keeps the provenance.

What it appends names no BLS key, or a key of the registry, which names none either. -/
theorem recordsKept (carried : CarriedLegacyDeposit p d) {s t : BeaconState preset fork}
    (holds : BoundKeyProvenance p d s izar) (kept : RecordsKept s t) :
    BoundKeyProvenance p d t izar := by
  have keys := kept.validatorKeys_eq
  have target := depositTargetPosition_eq_of_keys keys
  obtain ⟨added, queue, named⟩ := kept.kept.queue (Nat.le_trans (by decide) izar)
  -- The registry of `s` names no BLS key, so neither does an appended deposit.
  have requestKey : ∀ key ∈ validatorKeys s, isLegacyPubkey key.bytes = false := by
    intro key member
    simp only [validatorKeys, List.mem_map, Array.mem_toList_iff] at member
    obtain ⟨v, inside, rfl⟩ := member
    exact holds.requestKeys v inside
  have notAdded : ∀ x ∈ added, isLegacyPubkey x.pubkey.bytes = false := fun x member =>
    (named x member).elim id fun inside => requestKey _ (keys ▸ inside)
  have before : ∀ x ∈ (t.pendingDeposits (Nat.le_trans (by decide) izar)).data.toList,
      isLegacyPubkey x.pubkey.bytes = true →
        x ∈ (s.pendingDeposits (Nat.le_trans (by decide) izar)).data.toList := by
    intro x member legacy
    rw [queue, List.mem_append] at member
    exact member.resolve_right fun late => by rw [notAdded x late] at legacy; cases legacy
  have dBefore : d ∈ (t.pendingDeposits (Nat.le_trans (by decide) izar)).data.toList ++ [] →
      d ∈ (s.pendingDeposits (Nat.le_trans (by decide) izar)).data.toList ++ [] := fun member => by
    simpa using before d (by simpa using member) carried.legacy
  refine ⟨fun w member => ?_, fun x member legacy => holds.legacyQueued x
    (by simpa using before x (by simpa using member) legacy) legacy,
    fun member i w found named => ?_, fun member absent front back split fresh x inFront =>
    ?_, nofun, kept.balancesMatch ∘ holds.balancesMatch⟩
  · have inside : w.pubkey ∈ validatorKeys t := by
      simp only [validatorKeys, List.mem_map, Array.mem_toList_iff]
      exact ⟨w, member, rfl⟩
    exact requestKey _ (keys ▸ inside)
  · have bound : i < s.validators.data.size :=
      kept.size ▸ (Array.getElem?_eq_some_iff.mp found).1
    obtain ⟨w', found', key, address⟩ := kept.kept.records i _ (Array.getElem?_eq_getElem bound)
    obtain rfl : w' = w := Option.some.inj (found'.symm.trans found)
    rcases holds.holders (dBefore member) i _ (Array.getElem?_eq_getElem bound)
        (key ▸ named) with ⟨old, atP, oldKey, paid⟩ | ⟨origin, inP, legacy, record, paid⟩
    · exact .inl ⟨old, atP, oldKey.trans key.symm, address.trans paid⟩
    · exact .inr ⟨origin, inP, legacy, record.trans key.symm, address.trans paid⟩
  · rw [target] at absent ⊢
    have early : d ∈ (s.pendingDeposits (Nat.le_trans (by decide) izar)).data.toList := by
      simpa using dBefore (by simpa using member)
    obtain ⟨front', back', split', fresh'⟩ := exists_split_first early
    have same := split_first_unique (back := back) (back' := back' ++ added)
      (by rw [← split, queue, split']; simp) fresh fresh'
    subst same
    exact holds.ahead (by simpa using early) absent front back' (by simpa using split') fresh x
      inFront

/-- The pending deposits of an epoch keep the provenance. -/
theorem processPendingDeposits (carried : CarriedLegacyDeposit p d)
    {s t : BeaconState preset fork} {electra : Fork.pectra ≤ fork}
    (holds : BoundKeyProvenance p d s izar)
    (computed : Consensus.processPendingDeposits config checks s electra = .ok t) :
    BoundKeyProvenance p d t izar := by
  obtain ⟨last, pending, postponed, view, validators, balances, queue⟩ :=
    processPendingDeposits_walk (walk := BoundKeyView p d) computed
      (fun view status => view.move status) (fun view ok => view.apply carried izar ok) holds
  have closed := (view.close).of_validators validators balances
  unfold BoundKeyProvenance
  rw [show (t.pendingDeposits (Nat.le_trans (by decide) izar)).data.toList =
    pending ++ postponed from queue]
  exact closed

/-- Each stage of an epoch keeps the provenance. -/
theorem epochStage (carried : CarriedLegacyDeposit p d) {k : EpochStage}
    {s t : BeaconState preset fork} (holds : BoundKeyProvenance p d s izar)
    (computed : EpochStage.action config checks k s = .ok t) : BoundKeyProvenance p d t izar := by
  by_cases deposits : k = .pendingDeposits
  · subst deposits
    have edge := EpochStage.action_cases.mp computed
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact BoundKeyProvenance.processPendingDeposits carried holds edge
    · subst edge
      exact holds
  · exact BoundKeyProvenance.recordsKept carried holds (recordsKept_epochStage deposits computed)

/-- An epoch keeps the provenance. -/
theorem processEpoch (carried : CarriedLegacyDeposit p d) {s t : BeaconState preset fork}
    (holds : BoundKeyProvenance p d s izar)
    (computed : Consensus.processEpoch config checks s = .ok t) :
    BoundKeyProvenance p d t izar :=
  (processEpoch_trace computed).transport
    (fun a b => BoundKeyProvenance p d a izar → BoundKeyProvenance p d b izar) (fun _ => id)
    (fun one two => two ∘ one)
    (fun _ _ _ _ action held => BoundKeyProvenance.epochStage carried held action) holds

/-- A slot keeps the provenance. -/
theorem advanceSlot (carried : CarriedLegacyDeposit p d) {s t : BeaconState preset fork}
    (holds : BoundKeyProvenance p d s izar)
    (computed : Consensus.advanceSlot config checks s = .ok t) :
    BoundKeyProvenance p d t izar := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cached := BoundKeyProvenance.recordsKept carried holds
    (recordsKept_processSlot run.cachedOk)
  have epoched : BoundKeyProvenance p d run.epoched izar := by
    rcases processEpochIfLastSlot_cases run.epochedOk with ⟨_, crossed⟩ | ⟨_, same⟩
    · exact BoundKeyProvenance.processEpoch carried cached crossed
    · rw [same]
      exact cached
  exact BoundKeyProvenance.recordsKept carried epoched
    (RecordsKept.of_validators (after := run.result))

/-- A block keeps the provenance. -/
theorem processBlock (carried : CarriedLegacyDeposit p d) {s t : BeaconState preset fork}
    {engine : ExecutionEngine preset fork} {block : BeaconBlock preset fork}
    (holds : BoundKeyProvenance p d s izar)
    (computed : Consensus.processBlock config checks engine s block = .ok t) :
    BoundKeyProvenance p d t izar :=
  BoundKeyProvenance.recordsKept carried holds (recordsKept_processBlock izar computed)

end BoundKeyProvenance

/-! ## The base case and the run -/

/-- At the first Izar state, each pending deposit names a BLS key or reaches a validator.

The upgrade renames a deposit for a validator to that validator's key, which is a request form. -/
theorem upgradeToIzar1880_pendingDeposit_reaches {pre : BeaconState preset .hegota}
    {p : BeaconState preset .pq} (upgraded : upgradeToIzar1880 config pre = .ok p)
    {e : PendingDeposit} (queued : e ∈ (p.pendingDeposits (by decide)).data) :
    isLegacyPubkey e.pubkey.bytes = true ∨
      depositTargetPosition p e.pubkey e.withdrawalCredentials ≠ none := by
  obtain ⟨converted, convertedOk, size, keys, pending⟩ := upgradeToIzar1880_keys upgraded
  have count := upgradeValidatorsToIzar_size convertedOk
  rw [pending, Array.mem_filterMap] at queued
  obtain ⟨old, -, renamed⟩ := queued
  split at renamed
  · rename_i index _
    have inside : index.val < converted.size := by rw [count]; exact index.isLt
    have bound : index.val < p.validators.data.size := by rw [size]; exact index.isLt
    rw [Array.getElem?_eq_getElem inside, Option.map_some, Option.some.injEq] at renamed
    subst renamed
    have key := (keys index.val _ _ (Array.getElem?_eq_getElem inside)
      (Array.getElem?_eq_getElem bound)).1
    refine .inr ?_
    unfold depositTargetPosition validatorDepositRecordPubkey
    simp only [show Fork.pq ≤ Fork.pq by decide, ↓reduceIte,
      computeValidatorDepositPubkey_requestPubkey]
    rw [← key, Ne, Array.findIdx?_eq_none_iff]
    exact fun absent => by simpa using absent _ (Array.getElem_mem bound)
  · split at renamed
    · rename_i legacy
      obtain rfl := Option.some.inj renamed
      exact .inl legacy
    · cases renamed

/-- **At the first Izar state the provenance holds for any deposit.**

Each holder of a key comes from the upgrade.

Each deposit pending names a BLS key or reaches a validator. -/
theorem upgradeToIzar1880_boundKeyProvenance {pre : BeaconState preset .hegota}
    {p : BeaconState preset .pq} (upgraded : upgradeToIzar1880 config pre = .ok p)
    (d : PendingDeposit) :
    BoundKeyProvenance p d p (by decide) := by
  obtain ⟨converted, convertedOk, size, keys, -⟩ := upgradeToIzar1880_keys upgraded
  refine ⟨fun v member => ?_, fun e member _ => by simpa using member,
    fun _ i v found _ => .inl ⟨v, found, rfl, rfl⟩,
    fun _ _ front back split _ e inFront =>
      upgradeToIzar1880_pendingDeposit_reaches upgraded (by
        have member : e ∈ front ++ d :: back := List.mem_append_left _ inFront
        rw [← split] at member
        simpa using member),
    nofun, id⟩
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  have bound : i < converted.size := by rw [upgradeValidatorsToIzar_size convertedOk]; omega
  rw [(keys i _ _ (Array.getElem?_eq_getElem bound) (Array.getElem?_eq_getElem inside)).1]
  exact isLegacyPubkey_requestPubkey _

/-- **Along a run from the first Izar state, the provenance of the key bound by `d` holds.**

No later upgrade changes a state of the run. -/
theorem Run.boundKeyProvenance {pre : BeaconState preset .hegota} {p : BeaconState preset .pq}
    (upgraded : upgradeToIzar1880 config pre = .ok p) {d : PendingDeposit}
    (carried : CarriedLegacyDeposit p d) :
    ∀ {a : ForkedBeaconState preset}, Run config checks ⟨.pq, p⟩ a →
      ∃ izar : .pq ≤ a.fork, BoundKeyProvenance p d a.state izar
  | _, .nil => ⟨by dsimp only; decide, upgradeToIzar1880_boundKeyProvenance upgraded d⟩
  | _, .snoc pre step => by
    obtain ⟨izar, holds⟩ := Run.boundKeyProvenance upgraded carried pre
    have late := fork_le_of_chainSteps pre.chainSteps
    cases step with
    | slot ok =>
      simp only [advanceSlotAcross, bind_ok_iff] at ok
      obtain ⟨next, advanced, upgrades⟩ := ok
      have stepped := BoundKeyProvenance.advanceSlot carried holds advanced
      obtain rfl := processUpgrades_eq_of_pq (forked := ⟨_, next⟩) late upgrades
      exact ⟨izar, stepped⟩
    | block engine signed due ok =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact ⟨izar, BoundKeyProvenance.processBlock carried holds blockRun.processedOk⟩

/-! ## The three cases when the carried deposit applies -/

/-- No registration that the upgrade applies registers the key bound by `d`.

The upgrade applies a registration that a finalized slot wrote and a validator made for itself.

Any other registration gives no validator its key (`upgradeToIzar1880_key_cases`).

A registration's key is chosen by its registrant.

The bound key is the padded Keccak-256 digest of public inputs.

Heze's predeploy checks a proof of possession of a registered key (heze/beacon-chain.md:613–618).

That check stops a registrant from registering a key by copying its public bytes alone.

This premise remains an explicit assumption, not a consequence proved from that check.

The Lean does not model the check. -/
def RegisteredKeysSeparated (pre : BeaconState preset .hegota) (d : PendingDeposit) : Prop :=
  ∀ finalizedSlot,
    computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch = .ok finalizedSlot →
    ∀ r ∈ (pre.validatorPqRegistrations (by decide)).data,
      isAppliedRegistration finalizedSlot r = true →
        pqKey r.pqData ≠ computeValidatorDepositPubkey d.pubkey.bytes d.withdrawalCredentials

/-- **After the upgrade each key is that of an applied registration, or derived from a BLS key.**

So a registration that the upgrade does not apply creates no holder of its key.

Each validator pays the address in its old execution credentials, or the zero address. -/
theorem upgradeToIzar1880_key_cases {pre : BeaconState preset .hegota}
    {p : BeaconState preset .pq} (upgraded : upgradeToIzar1880 config pre = .ok p) {i : Nat}
    {w : Validator} (found : p.validators.data[i]? = some w) :
    ∃ finalizedSlot v,
      computeStartSlotAtEpoch preset pre.finalizedCheckpoint.epoch = .ok finalizedSlot ∧
      pre.validators.data[i]? = some v ∧
      w.executionAddress = upgradeExecutionAddress v ∧
      ((∃ r ∈ (pre.validatorPqRegistrations (by decide)).data,
          isAppliedRegistration finalizedSlot r = true ∧ r.validatorIndex.toNat = i ∧
            w.pubkey = requestPubkey (pqKey r.pqData)) ∨
        w.pubkey = requestPubkey (computeLegacyXmssPubkey v.pubkey.bytes)) := by
  obtain ⟨converted, convertedOk, size, keys, -⟩ := upgradeToIzar1880_keys upgraded
  obtain ⟨finalizedSlot, slot, each⟩ := upgradeValidatorsToIzar_getElem? convertedOk
  have inside : i < pre.validators.data.size := by
    rw [← size]
    exact (Array.getElem?_eq_some_iff.mp found).1
  have before := Array.getElem?_eq_getElem inside
  have bound : i < converted.size := by
    rw [upgradeValidatorsToIzar_size convertedOk]
    exact inside
  have converts := Array.getElem?_eq_getElem bound
  refine ⟨finalizedSlot, _, slot, before, (keys i _ w converts found).2.trans
    (upgradeValidatorsToIzar_fields convertedOk before converts).2.1, ?_⟩
  cases applied : lastAppliedRegistration finalizedSlot
      (pre.validatorPqRegistrations (by decide)).data.toList none i with
  | some r =>
    obtain ⟨v, record, key, -⟩ := upgradeValidatorsToIzar_registered convertedOk slot before applied
    obtain ⟨member, holds, index⟩ := (lastAppliedRegistration_some applied).resolve_left nofun
    exact .inl ⟨r, Array.mem_toList_iff.mp member, holds, index,
      by rw [(keys i v w record found).1, key]⟩
  | none =>
    have record := upgradeValidatorsToIzar_unregistered convertedOk slot before applied
    exact .inr (keys i _ w record found).1

/-- A state on which a slot applies its pending deposits.

The slot starts at a state that a run from the first Izar state `source` reaches.

The state is the input of the pending deposits of the epoch transition of that slot. -/
def PendingDepositsInput (config : Config) (checks : SignatureChecks)
    (source : BeaconState preset .pq) {fork : Fork} (input : BeaconState preset fork) : Prop :=
  ∃ (state : BeaconState preset fork) (slotRun : AdvanceSlotRun config checks state),
    Nonempty (Run config checks ⟨.pq, source⟩ ⟨fork, state⟩) ∧
    Consensus.processEpoch config checks slotRun.cached = .ok slotRun.epoched ∧
    EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .pendingDeposits) slotRun.cached input

/-- The provenance holds at the input of the pending deposits of a slot, which is from Izar. -/
theorem PendingDepositsInput.boundKeyProvenance {pre : BeaconState preset .hegota}
    {p : BeaconState preset .pq} {fork : Fork} {s : BeaconState preset fork}
    (upgraded : upgradeToIzar1880 config pre = .ok p) {d : PendingDeposit}
    (carried : CarriedLegacyDeposit p d) (input : PendingDepositsInput config checks p s) :
    ∃ izar : .pq ≤ fork, BoundKeyProvenance p d s izar := by
  obtain ⟨state, slotRun, ⟨run⟩, -, trace⟩ := input
  obtain ⟨izar, holds⟩ := Run.boundKeyProvenance upgraded carried run
  have cached := BoundKeyProvenance.recordsKept carried holds
    (recordsKept_processSlot slotRun.cachedOk)
  exact ⟨izar, trace.transport
    (fun a b => BoundKeyProvenance p d a izar → BoundKeyProvenance p d b izar)
    (fun _ => id) (fun one two => two ∘ one)
    (fun k member _ _ action held => BoundKeyProvenance.recordsKept carried held
      (recordsKept_epochStage (fun same => by subst same; exact absurd member (by decide))
        action)) cached⟩

/-- A holder of the key bound by `d` pays the address of `d`, unless Keccak-256 collides.

A holder from the upgrade holds a registered key, which the premise excludes.

Or it holds the key derived from a BLS key: a hash of 49 bytes, while the bound key hashes 81.

A holder created by a legacy deposit with the same record key pays the address of `d`.

Otherwise the two hash inputs collide. -/
theorem BoundKeyHolder.executionAddress_eq {pre : BeaconState preset .hegota}
    -- The upgrade to Izar takes `pre` to `p`.
    {p : BeaconState preset .pq} (upgraded : upgradeToIzar1880 config pre = .ok p)
    {d : PendingDeposit}
    -- The legacy deposit `d` is carried into `p`, and no applied registration has its bound key.
    (carried : CarriedLegacyDeposit p d) (separated : RegisteredKeysSeparated pre d) {i : Nat}
    -- The holder `v` at position `i` comes from the upgrade or from a carried legacy deposit.
    {v : Validator} (holder : BoundKeyHolder p i v)
    -- The key of `v` is the record key of `d`.
    (named : v.pubkey = validatorDepositRecordPubkey .pq d.pubkey d.withdrawalCredentials) :
    -- The holder pays the address in the credentials of `d`.
    v.executionAddress = depositExecutionAddress d.withdrawalCredentials ∨
      -- Or the hash input of the bound key of `d` collides with another input in Keccak-256.
      ∃ other, Keccak256Collision other
        ((bytesOfVector (d.pubkey.bytes ++ d.withdrawalCredentials)).push
          LEGACY_DEPOSIT_PUBKEY_DOMAIN) := by
  have bound : validatorDepositRecordPubkey .pq d.pubkey d.withdrawalCredentials =
      requestPubkey (computeValidatorDepositPubkey d.pubkey.bytes d.withdrawalCredentials) := by
    simp only [validatorDepositRecordPubkey, show Fork.pq ≤ Fork.pq by decide, ↓reduceIte]
  rcases holder with ⟨w, atP, key, -⟩ | ⟨origin, -, legacy, record, address⟩
  · -- The upgrade gives the holder a registered key or the key derived from a BLS key.
    obtain ⟨finalizedSlot, old, slot, -, -, ⟨r, member, applied, -, registered⟩ | derived⟩ :=
      upgradeToIzar1880_key_cases upgraded atP
    · exact absurd (requestPubkey_injective (registered.symm.trans (key.trans (named.trans bound))))
        (separated finalizedSlot slot r member applied)
    · have same := requestPubkey_injective (derived.symm.trans (key.trans (named.trans bound)))
      simp only [computeLegacyXmssPubkey, computeValidatorDepositPubkey, carried.legacy,
        ↓reduceIte] at same
      -- The two inputs differ in length: 48 bytes and a domain byte, against 80 and one.
      refine .inr ⟨_, .of_keccakBytes40 (fun equal => ?_) same⟩
      have sizes := congrArg ByteArray.size equal
      simp [bytesOfVector, ByteArray.size] at sizes
  · rcases validatorDepositRecordPubkey_legacy_eq (by decide : Fork.pq ≤ .pq) legacy
        carried.legacy (record.trans named) with ⟨-, credentials⟩ | collision
    · exact .inl (credentials ▸ address)
    · exact .inr ⟨_, collision⟩

/-- Where a pass applies the carried deposit, the view holds with that deposit next. -/
private theorem carriedLegacyDeposit_view {pre : BeaconState preset .hegota}
    {p : BeaconState preset .pq} {fork : Fork} {s u : BeaconState preset fork}
    (upgraded : upgradeToIzar1880 config pre = .ok p)
    {d : PendingDeposit} (carried : CarriedLegacyDeposit p d)
    (input : PendingDepositsInput config checks p s) {stop : PendingDeposit → Bool}
    {nextEpoch : Epoch} {available processed : Gwei} {count : Nat} {electra : .pectra ≤ fork}
    {pass : PendingDepositsPass preset fork} {read applied moved : List PendingDeposit}
    {statuses : List (Bool × Bool)}
    (facts : PassPendingDepositsFacts config checks stop nextEpoch available s processed count #[]
      (s.pendingDeposits electra).data.toList pass read applied moved statuses)
    {before after : List PendingDeposit} (split : applied = before ++ d :: after)
    (reached : before.foldlM (applyPendingDeposit config checks) s = .ok u) :
    -- The bound record exists in the Izar queue.
    .pq ≤ fork ∧ ∃ pending postponed, BoundKeyView p d u (d :: pending) postponed := by
  obtain ⟨izar, holds⟩ := input.boundKeyProvenance upgraded carried
  exact ⟨izar, (facts.walk (walk := BoundKeyView p d) (fun view status => view.move status)
    (fun view ok => view.apply carried izar ok) holds).1 before d after u split reached⟩

/-- **When the pass applies a carried legacy deposit, one of three cases holds.**

Take the first Izar state `p` of a run, from the upgrade of `pre`.

Take a legacy deposit `d` pending there without BLS credentials.

Take a slot of a run from `p`, and the state `u` on which its pass applies `d`.

Then no validator holds the key bound by `d`.

Or the first holder pays the address in the credentials of `d`.

Izar does not record the prefix of those credentials, or the 11 bytes before the address.

Or Keccak-256 collides, on the hash input of the bound key and another input.

No registration that the upgrade applies may register the bound key (`RegisteredKeysSeparated`). -/
theorem Run.carriedLegacyDeposit_cases {pre : BeaconState preset .hegota}
    {p : BeaconState preset .pq} {fork : Fork} {s u : BeaconState preset fork}
    -- The upgrade to Izar takes `pre` to `p`.
    (upgraded : upgradeToIzar1880 config pre = .ok p)
    -- The legacy deposit `d`, without BLS credentials, is carried into `p`.
    {d : PendingDeposit} (carried : CarriedLegacyDeposit p d)
    -- No registration that the upgrade applies has the key bound by `d`.
    (separated : RegisteredKeysSeparated pre d)
    -- A slot of a run from `p` applies its pending deposits on the state `s`.
    (input : PendingDepositsInput config checks p s) {stop : PendingDeposit → Bool}
    -- Take the values of one pass over the pending deposits, at a fork from Electra.
    {nextEpoch : Epoch} {available processed : Gwei} {count : Nat} {electra : .pectra ≤ fork}
    {pass : PendingDepositsPass preset fork} {read applied moved : List PendingDeposit}
    {statuses : List (Bool × Bool)}
    -- The pass over the pending deposits of `s` reads, applies and moves these lists.
    (facts : PassPendingDepositsFacts config checks stop nextEpoch available s processed count #[]
      (s.pendingDeposits electra).data.toList pass read applied moved statuses)
    -- The pass applies `before`, then `d`, then `after`.
    {before after : List PendingDeposit} (split : applied = before ++ d :: after)
    -- The deposits `before` take `s` to `u`.
    (reached : before.foldlM (applyPendingDeposit config checks) s = .ok u) :
    -- No validator of `u` holds the key bound by `d`.
    depositTargetPosition u d.pubkey d.withdrawalCredentials = none ∨
      -- Or the first holder of that key pays the address in the credentials of `d`.
      (∃ i v, depositTargetPosition u d.pubkey d.withdrawalCredentials = some i ∧
        u.validators.data[i]? = some v ∧
        v.executionAddress = depositExecutionAddress d.withdrawalCredentials) ∨
      -- Or the hash input of the bound key of `d` collides with another input in Keccak-256.
      ∃ other, Keccak256Collision other
        ((bytesOfVector (d.pubkey.bytes ++ d.withdrawalCredentials)).push
          LEGACY_DEPOSIT_PUBKEY_DOMAIN) := by
  obtain ⟨izar, pending, postponed, view⟩ :=
    carriedLegacyDeposit_view upgraded carried input facts split reached
  cases located : depositTargetPosition u d.pubkey d.withdrawalCredentials with
  | none => exact .inl rfl
  | some i =>
    obtain ⟨inside, holds, -⟩ := Array.findIdx?_eq_some_iff_getElem.mp located
    have named := (beq_iff_eq.mp holds).trans
      (by rw [validatorDepositRecordPubkey_of_izar_le izar])
    rcases (view.holders (by simp) i _ (Array.getElem?_eq_getElem inside) named).executionAddress_eq
        upgraded carried separated named with address | collision
    · exact .inr (.inl ⟨i, _, rfl, Array.getElem?_eq_getElem inside, address⟩)
    · exact .inr (.inr collision)

/-- **A carried legacy deposit creates its refund record, or tops up one with its address.**

The premises are those of `Run.carriedLegacyDeposit_cases`.

The balances must also match the registry at the first Izar state.

When no validator holds its bound key, the deposit creates its refund record, which peers join.

That is the conclusion of `applyPendingDeposit_legacy_refund`.

When one holds it, the deposit adds its amount to the balance of the first holder.

That holder pays the address in the credentials of `d`.

The new record also has the largest effective balance that the prefix of `d` decides.

Izar does not record that prefix, or the 11 bytes before the address.

Otherwise Keccak-256 collides.

The record is a refund record: an actual withdrawal needs an address other than zero. -/
theorem Run.carriedLegacyDeposit_refund {pre : BeaconState preset .hegota}
    {p : BeaconState preset .pq} {fork : Fork} {s u u' : BeaconState preset fork}
    -- The upgrade to Izar takes `pre` to `p`.
    (upgraded : upgradeToIzar1880 config pre = .ok p)
    -- The legacy deposit `d`, without BLS credentials, is carried into `p`.
    {d : PendingDeposit} (carried : CarriedLegacyDeposit p d)
    -- No applied registration has the key bound by `d`, and `p` has one balance per validator.
    (separated : RegisteredKeysSeparated pre d) (matched : BalancesMatch p)
    -- A slot of a run from `p` applies its pending deposits on the state `s`.
    (input : PendingDepositsInput config checks p s) {stop : PendingDeposit → Bool}
    -- Take the values of one pass over the pending deposits, at a fork from Electra.
    {nextEpoch : Epoch} {available processed : Gwei} {count : Nat} {electra : .pectra ≤ fork}
    {pass : PendingDepositsPass preset fork} {read applied moved : List PendingDeposit}
    {statuses : List (Bool × Bool)}
    -- The pass over the pending deposits of `s` reads, applies and moves these lists.
    (facts : PassPendingDepositsFacts config checks stop nextEpoch available s processed count #[]
      (s.pendingDeposits electra).data.toList pass read applied moved statuses)
    -- The pass applies `before`, then `d`, then `after`.
    {before after : List PendingDeposit} (split : applied = before ++ d :: after)
    -- The deposits `before` take `s` to `u`.
    (reached : before.foldlM (applyPendingDeposit config checks) s = .ok u)
    -- The deposit `d` takes `u` to `u'`.
    (computed : applyPendingDeposit config checks u d = .ok u') :
    -- Either the deposit creates a refund record `refund`, with the properties below.
    (∃ refund : Validator,
      -- The record is appended to the registry.
      u'.validators.data = u.validators.data.push refund ∧
      -- The amount of `d` is appended to the balances.
      u'.balances.data = u.balances.data.push d.amount ∧
      -- The record pays the address in the credentials of `d`.
      refund.executionAddress = depositExecutionAddress d.withdrawalCredentials ∧
      -- Its largest effective balance is the one that the credentials of `d` give.
      refund.maxEffectiveBalance = getDepositMaxEffectiveBalance preset d.withdrawalCredentials ∧
      -- Its key is the record key of `d`.
      refund.pubkey = validatorDepositRecordPubkey fork d.pubkey d.withdrawalCredentials ∧
      -- It exits at the current epoch of `u`.
      refund.exitEpoch = getCurrentEpoch u ∧
      -- It is withdrawable one withdrawability delay after that epoch.
      refund.withdrawableEpoch.toNat =
        (getCurrentEpoch u).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
      -- Each deposit at `u'` with the key and the credentials of `d` reaches the record.
      ∀ follow : PendingDeposit, follow.pubkey = d.pubkey →
        follow.withdrawalCredentials = d.withdrawalCredentials →
        depositTargetPosition u' follow.pubkey follow.withdrawalCredentials =
            some u.validators.data.size ∧
          -- Such a deposit adds its amount to the balance of the record.
          applyPendingDeposit config checks u' follow = liftAccessor (do
            increaseBalance u' (← liftArith (Uint64.ofNatChecked u.validators.data.size))
              follow.amount)) ∨
      -- Or the deposit tops up a validator `v` at position `i`, with the properties below.
      (∃ (i : Nat) (v : Validator) (index : ValidatorIndex),
        -- The first holder of the key bound by `d` is at position `i`.
        depositTargetPosition u d.pubkey d.withdrawalCredentials = some i ∧
        -- The validator at position `i` of `u` is `v`.
        u.validators.data[i]? = some v ∧
        -- It pays the address in the credentials of `d`.
        v.executionAddress = depositExecutionAddress d.withdrawalCredentials ∧
        -- The amount of `d` is added to its balance.
        index.toNat = i ∧ increaseBalance u index d.amount = .ok u') ∨
      -- Or the hash input of the bound key of `d` collides with another input in Keccak-256.
      ∃ other, Keccak256Collision other
        ((bytesOfVector (d.pubkey.bytes ++ d.withdrawalCredentials)).push
          LEGACY_DEPOSIT_PUBKEY_DOMAIN) := by
  obtain ⟨izar, pending, postponed, view⟩ :=
    carriedLegacyDeposit_view upgraded carried input facts split reached
  rcases Run.carriedLegacyDeposit_cases upgraded carried separated input facts split reached with
    absent | ⟨i, v, located, found, address⟩ | collision
  · exact .inl (applyPendingDeposit_legacy_refund izar carried.legacy
      carried.credentials absent (view.balancesMatch matched) computed)
  · obtain ⟨index, position, raised⟩ := applyPendingDeposit_known_increase located computed
    exact .inr (.inl ⟨i, v, index, located, found, address, position, raised⟩)
  · exact .inr (.inr collision)

/-! ## Runs from genesis -/

/-- Upgrades from a fork before PQ that reach a state at PQ upgrade a Heze state to it. -/
theorem processUpgrades_reaches_pq {forked : ForkedBeaconState preset}
    {p : BeaconState preset .pq}
    (computed : processUpgrades config checks forked = .ok ⟨.pq, p⟩)
    (early : forked.fork < .pq) : ∃ pre, upgradeToIzar1880 config pre = .ok p := by
  have reached := processUpgrades_induction
    (property := fun s => s.fork < .pq ∨
      ∃ heze q, s = ⟨.pq, q⟩ ∧ upgradeToIzar1880 config heze = .ok q)
    (fun {pre post} _ ok => by
      by_cases later : post.val.fork < .pq
      · exact .inl later
      · obtain ⟨heze, q, -, same, upgraded⟩ := upgradeNext_toPq ok (Nat.le_of_not_lt later)
        exact .inr ⟨heze, q, same, upgraded⟩) (.inl early) computed
  rcases reached with before | ⟨heze, q, same, upgraded⟩
  · exact absurd before (by decide : ¬ Fork.pq < Fork.pq)
  · cases same
    exact ⟨heze, upgraded⟩

/-- A step of a run from a state before PQ to a state at PQ upgrades a Heze state to it.

A block keeps the fork, so the step is a slot. -/
theorem Step.upgradeToIzar1880_of_lt_pq {x : ForkedBeaconState preset}
    {p : BeaconState preset .pq} (step : Step config checks x ⟨.pq, p⟩)
    (early : x.fork < .pq) : ∃ pre, upgradeToIzar1880 config pre = .ok p := by
  cases step with
  | slot ok =>
    simp only [advanceSlotAcross, bind_ok_iff] at ok
    obtain ⟨_, -, upgrades⟩ := ok
    exact processUpgrades_reaches_pq upgrades early
  | block => exact absurd early (by decide : ¬ Fork.pq < Fork.pq)

/-- **When the pass applies a carried legacy deposit, one of three cases holds, on any run.**

Take a run that contains a step to the first Izar state `p` and ends at `a`.

Take any Heze state `pre` that upgrades to `p`.

From genesis the run's step to Izar upgrades such a state (`Step.upgradeToIzar1880_of_lt_pq`).

Take the state `s` on which the epoch of a slot from `a` applies its pending deposits.

Then `Run.carriedLegacyDeposit_cases` holds.

Its one premise is `RegisteredKeysSeparated pre d`. -/
theorem Run.carriedLegacyDeposit_cases_of_contains {g x : ForkedBeaconState preset}
    {p : BeaconState preset .pq} {fork : Fork} {a s u : BeaconState preset fork}
    -- The run ends at `a`, and a step leads from `x` to the state `p`.
    (run : Run config checks g ⟨fork, a⟩) (step : Step config checks x ⟨.pq, p⟩)
    -- The step is in the run.
    (member : run.Contains step) {pre : BeaconState preset .hegota}
    -- The upgrade to Izar takes `pre` to `p`.
    (upgraded : upgradeToIzar1880 config pre = .ok p)
    -- One slot step runs from `a`.
    (slotRun : AdvanceSlotRun config checks a)
    -- The epoch transition of that slot takes the cached state to the epoched one.
    (epoched : Consensus.processEpoch config checks slotRun.cached = .ok slotRun.epoched)
    -- The epoch stages before the pending deposits take the cached state to `s`.
    (trace : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .pendingDeposits) slotRun.cached s)
    -- The legacy deposit `d`, without BLS credentials, is carried into `p`.
    {d : PendingDeposit} (carried : CarriedLegacyDeposit p d)
    -- No registration that the upgrade applies has the key bound by `d`.
    (separated : RegisteredKeysSeparated pre d) {stop : PendingDeposit → Bool}
    -- Take the values of one pass over the pending deposits, at a fork from Electra.
    {nextEpoch : Epoch} {available processed : Gwei} {count : Nat} {electra : .pectra ≤ fork}
    {pass : PendingDepositsPass preset fork} {read applied moved : List PendingDeposit}
    {statuses : List (Bool × Bool)}
    -- The pass over the pending deposits of `s` reads, applies and moves these lists.
    (facts : PassPendingDepositsFacts config checks stop nextEpoch available s processed count #[]
      (s.pendingDeposits electra).data.toList pass read applied moved statuses)
    -- The pass applies `before`, then `d`, then `after`.
    {before after : List PendingDeposit} (split : applied = before ++ d :: after)
    -- The deposits `before` take `s` to `u`.
    (reached : before.foldlM (applyPendingDeposit config checks) s = .ok u) :
    -- No validator of `u` holds the key bound by `d`.
    depositTargetPosition u d.pubkey d.withdrawalCredentials = none ∨
      -- Or the first holder of that key pays the address in the credentials of `d`.
      (∃ i v, depositTargetPosition u d.pubkey d.withdrawalCredentials = some i ∧
        u.validators.data[i]? = some v ∧
        v.executionAddress = depositExecutionAddress d.withdrawalCredentials) ∨
      -- Or the hash input of the bound key of `d` collides with another input in Keccak-256.
      ∃ other, Keccak256Collision other
        ((bytesOfVector (d.pubkey.bytes ++ d.withdrawalCredentials)).push
          LEGACY_DEPOSIT_PUBKEY_DOMAIN) := by
  obtain ⟨-, post, -⟩ := run.contains_split step member
  exact Run.carriedLegacyDeposit_cases upgraded carried separated
    ⟨a, slotRun, ⟨post⟩, epoched, trace⟩ facts split reached

/-- **From genesis, a carried legacy deposit creates its refund record, or tops up one.**

The premises are those of `Run.carriedLegacyDeposit_cases_of_contains`, on a run from genesis.

A state reached from genesis has one balance for each validator (`reachable_balancesMatch`).

Then `Run.carriedLegacyDeposit_refund` holds.

Its one premise is `RegisteredKeysSeparated pre d`. -/
theorem Run.carriedLegacyDeposit_refund_of_genesis {g x : ForkedBeaconState preset}
    {p : BeaconState preset .pq} {fork : Fork} {a s u u' : BeaconState preset fork}
    -- The state `g` is a genesis state, and the run leads from it to `a`.
    (genesis : Genesis config checks g) (run : Run config checks g ⟨fork, a⟩)
    -- A step of the run leads from `x` to the state `p`.
    (step : Step config checks x ⟨.pq, p⟩) (member : run.Contains step)
    -- The upgrade to Izar takes `pre` to `p`.
    {pre : BeaconState preset .hegota} (upgraded : upgradeToIzar1880 config pre = .ok p)
    -- One slot step runs from `a`.
    (slotRun : AdvanceSlotRun config checks a)
    -- The epoch transition of that slot takes the cached state to the epoched one.
    (epoched : Consensus.processEpoch config checks slotRun.cached = .ok slotRun.epoched)
    -- The epoch stages before the pending deposits take the cached state to `s`.
    (trace : EpochTrace (EpochStage.action config checks)
      (EpochStage.stagesBefore .pendingDeposits) slotRun.cached s)
    -- The legacy deposit `d`, without BLS credentials, is carried into `p`.
    {d : PendingDeposit} (carried : CarriedLegacyDeposit p d)
    -- No registration that the upgrade applies has the key bound by `d`.
    (separated : RegisteredKeysSeparated pre d) {stop : PendingDeposit → Bool}
    -- Take the values of one pass over the pending deposits, at a fork from Electra.
    {nextEpoch : Epoch} {available processed : Gwei} {count : Nat} {electra : .pectra ≤ fork}
    {pass : PendingDepositsPass preset fork} {read applied moved : List PendingDeposit}
    {statuses : List (Bool × Bool)}
    -- The pass over the pending deposits of `s` reads, applies and moves these lists.
    (facts : PassPendingDepositsFacts config checks stop nextEpoch available s processed count #[]
      (s.pendingDeposits electra).data.toList pass read applied moved statuses)
    -- The pass applies `before`, then `d`, then `after`.
    {before after : List PendingDeposit} (split : applied = before ++ d :: after)
    -- The deposits `before` take `s` to `u`.
    (reached : before.foldlM (applyPendingDeposit config checks) s = .ok u)
    -- The deposit `d` takes `u` to `u'`.
    (computed : applyPendingDeposit config checks u d = .ok u') :
    -- Either the deposit creates a refund record `refund`, with the properties below.
    (∃ refund : Validator,
      -- The record is appended to the registry.
      u'.validators.data = u.validators.data.push refund ∧
      -- The amount of `d` is appended to the balances.
      u'.balances.data = u.balances.data.push d.amount ∧
      -- The record pays the address in the credentials of `d`.
      refund.executionAddress = depositExecutionAddress d.withdrawalCredentials ∧
      -- Its largest effective balance is the one that the credentials of `d` give.
      refund.maxEffectiveBalance = getDepositMaxEffectiveBalance preset d.withdrawalCredentials ∧
      -- Its key is the record key of `d`.
      refund.pubkey = validatorDepositRecordPubkey fork d.pubkey d.withdrawalCredentials ∧
      -- It exits at the current epoch of `u`.
      refund.exitEpoch = getCurrentEpoch u ∧
      -- It is withdrawable one withdrawability delay after that epoch.
      refund.withdrawableEpoch.toNat =
        (getCurrentEpoch u).toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∧
      -- Each deposit at `u'` with the key and the credentials of `d` reaches the record.
      ∀ follow : PendingDeposit, follow.pubkey = d.pubkey →
        follow.withdrawalCredentials = d.withdrawalCredentials →
        depositTargetPosition u' follow.pubkey follow.withdrawalCredentials =
            some u.validators.data.size ∧
          -- Such a deposit adds its amount to the balance of the record.
          applyPendingDeposit config checks u' follow = liftAccessor (do
            increaseBalance u' (← liftArith (Uint64.ofNatChecked u.validators.data.size))
              follow.amount)) ∨
      -- Or the deposit tops up a validator `v` at position `i`, with the properties below.
      (∃ (i : Nat) (v : Validator) (index : ValidatorIndex),
        -- The first holder of the key bound by `d` is at position `i`.
        depositTargetPosition u d.pubkey d.withdrawalCredentials = some i ∧
        -- The validator at position `i` of `u` is `v`.
        u.validators.data[i]? = some v ∧
        -- It pays the address in the credentials of `d`.
        v.executionAddress = depositExecutionAddress d.withdrawalCredentials ∧
        -- The amount of `d` is added to its balance.
        index.toNat = i ∧ increaseBalance u index d.amount = .ok u') ∨
      -- Or the hash input of the bound key of `d` collides with another input in Keccak-256.
      ∃ other, Keccak256Collision other
        ((bytesOfVector (d.pubkey.bytes ++ d.withdrawalCredentials)).push
          LEGACY_DEPOSIT_PUBKEY_DOMAIN) := by
  obtain ⟨early, post, -⟩ := run.contains_split step member
  have matched : BalancesMatch p := reachable_balancesMatch (early.snoc step) genesis
  exact Run.carriedLegacyDeposit_refund upgraded carried separated matched
    ⟨a, slotRun, ⟨post⟩, epoched, trace⟩ facts split reached computed

end EthLib.Consensus
