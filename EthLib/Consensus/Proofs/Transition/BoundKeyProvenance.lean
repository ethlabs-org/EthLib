module

public import EthLib.Consensus.Proofs.Transition.BoundKeySteps
public import EthLib.Consensus.Proofs.Transition.DepositBinding

/-!
# Proofs: who holds the key that a legacy deposit carried across the upgrade binds

Take a deposit pending at the upgrade to PQ that names a BLS key.

From PQ it reaches the validator that holds its bound key (`validatorDepositRecordPubkey`).

That key is the request form of the hash of its BLS key and its credentials.

Take a run from the first PQ state, while the deposit waits.

Each holder of that key comes from the upgrade, or from a legacy deposit pending at the upgrade.

That deposit has the same record key.

Such a holder keeps the credentials of that deposit, up to the switch to compounding credentials.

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

/-- From PQ the record key of a deposit is a request form, which names no BLS key. -/
theorem isLegacyPubkey_validatorDepositRecordPubkey_pq (pubkey : BLSPubkey)
    (withdrawalCredentials : Bytes32) :
    isLegacyPubkey (validatorDepositRecordPubkey .pq pubkey withdrawalCredentials).bytes =
      false := by
  have pq : Fork.pq ≤ Fork.pq := Nat.le_refl _
  simp only [validatorDepositRecordPubkey, pq, ↓reduceIte]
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

/-- A deposit pending at the first PQ state that names a BLS key, without BLS credentials.

A deposit with BLS credentials for a key of no validator is lost, as from Heze.

That is `applyPendingDeposit_zeroFilled_lost`. -/
structure CarriedLegacyDeposit (p : BeaconState preset .pq) (d : PendingDeposit) : Prop where
  queued : d ∈ (p.pendingDeposits (by decide)).data
  legacy : isLegacyPubkey d.pubkey.bytes = true
  credentials : d.withdrawalCredentials[0] ≠ BLS_WITHDRAWAL_PREFIX[0]

/-- A holder at position `i` of a bound key comes from the upgrade, or from a deposit.

That deposit was pending at the first PQ state `p`, and names a BLS key.

Its record key is the key of the holder.

The holder's credentials follow from that deposit's credentials. -/
def BoundKeyHolder (p : BeaconState preset .pq) (i : Nat) (v : Validator) : Prop :=
  (∃ w, p.validators.data[i]? = some w ∧ w.pubkey = v.pubkey) ∨
    ∃ origin ∈ (p.pendingDeposits (by decide)).data, isLegacyPubkey origin.pubkey.bytes = true ∧
      validatorDepositRecordPubkey .pq origin.pubkey origin.withdrawalCredentials = v.pubkey ∧
      CredentialsReach origin.withdrawalCredentials v.withdrawalCredentials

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
structure BoundKeyView (p : BeaconState preset .pq) (d : PendingDeposit)
    (s : BeaconState preset .pq) (pending postponed : List PendingDeposit) : Prop where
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
def BoundKeyProvenance (p : BeaconState preset .pq) (d : PendingDeposit)
    (s : BeaconState preset .pq) : Prop :=
  BoundKeyView p d s (s.pendingDeposits (by decide)).data.toList []

namespace BoundKeyView

variable {p : BeaconState preset .pq} {d : PendingDeposit}

/-- A state with the same registry and balances holds the same view. -/
theorem of_validators {s t : BeaconState preset .pq} {pending postponed : List PendingDeposit}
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
theorem move {s : BeaconState preset .pq} {e : PendingDeposit}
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
theorem apply (carried : CarriedLegacyDeposit p d) {s t : BeaconState preset .pq}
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
  rcases applyPendingDeposit_registry_pq (Nat.le_refl _) computed with ⟨same, skipped⟩ |
    ⟨unknown, v, pushed, key, credentials⟩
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
    -- The new holder of the bound key of `d`, if any, was created by a legacy deposit.
    have newHolder : d ∈ pending ++ postponed →
        v.pubkey = validatorDepositRecordPubkey .pq d.pubkey d.withdrawalCredentials →
        BoundKeyHolder p s.validators.data.size v := by
      intro member named
      cases legacy : isLegacyPubkey e.pubkey.bytes
      · -- An XMSS-named deposit would be ahead of `d`, with no validator to reach.
        exfalso
        have absent : depositTargetPosition s d.pubkey d.withdrawalCredentials = none := by
          rw [depositTargetPosition_eq_of_record (one := d) (other := e) (named.symm.trans key)]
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
      · exact .inr ⟨e, view.legacyQueued e (by simp) legacy, legacy, key.symm,
          credentials ▸ .refl _⟩
    refine ⟨fun w member => ?_, legacyQueued, fun member i w found named => ?_,
      fun member absent front back split fresh x inFront => ?_,
      fun member reached => view.postponedHeld (by simp [member]) (earlier reached),
      fun base => matched (view.balancesMatch base)⟩
    · rw [pushed, Array.mem_push] at member
      rcases member with old | rfl
      · exact view.requestKeys w old
      · rw [key]
        exact isLegacyPubkey_validatorDepositRecordPubkey_pq _ _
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
theorem close {s : BeaconState preset .pq} {pending postponed : List PendingDeposit}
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

variable {p : BeaconState preset .pq} {d : PendingDeposit}

/-- A step that keeps the registry and only appends to the queue keeps the provenance.

What it appends names no BLS key, or a key of the registry, which names none either. -/
theorem recordsKept (carried : CarriedLegacyDeposit p d) {s t : BeaconState preset .pq}
    (holds : BoundKeyProvenance p d s) (kept : RecordsKept s t) : BoundKeyProvenance p d t := by
  have keys := kept.validatorKeys_eq
  have target := depositTargetPosition_eq_of_keys keys
  obtain ⟨added, queue, named⟩ := kept.kept.queue (by decide)
  -- The registry of `s` names no BLS key, so neither does an appended deposit.
  have requestKey : ∀ key ∈ validatorKeys s, isLegacyPubkey key.bytes = false := by
    intro key member
    simp only [validatorKeys, List.mem_map, Array.mem_toList_iff] at member
    obtain ⟨v, inside, rfl⟩ := member
    exact holds.requestKeys v inside
  have notAdded : ∀ x ∈ added, isLegacyPubkey x.pubkey.bytes = false := fun x member =>
    (named x member).elim id fun inside => requestKey _ (keys ▸ inside)
  have before : ∀ x ∈ (t.pendingDeposits (by decide)).data.toList,
      isLegacyPubkey x.pubkey.bytes = true →
        x ∈ (s.pendingDeposits (by decide)).data.toList := by
    intro x member legacy
    rw [queue, List.mem_append] at member
    exact member.resolve_right fun late => by rw [notAdded x late] at legacy; cases legacy
  have dBefore : d ∈ (t.pendingDeposits (by decide)).data.toList ++ [] →
      d ∈ (s.pendingDeposits (by decide)).data.toList ++ [] := fun member => by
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
    obtain ⟨w', found', key, reach⟩ := kept.kept.records i _ (Array.getElem?_eq_getElem bound)
    obtain rfl : w' = w := Option.some.inj (found'.symm.trans found)
    rcases holds.holders (dBefore member) i _ (Array.getElem?_eq_getElem bound)
        (key ▸ named) with ⟨old, atP, oldKey⟩ | ⟨origin, inP, legacy, record, reachOld⟩
    · exact .inl ⟨old, atP, oldKey.trans key.symm⟩
    · exact .inr ⟨origin, inP, legacy, record.trans key.symm, reachOld.trans reach⟩
  · rw [target] at absent ⊢
    have early : d ∈ (s.pendingDeposits (by decide)).data.toList := by
      simpa using dBefore (by simpa using member)
    obtain ⟨front', back', split', fresh'⟩ := exists_split_first early
    have same := split_first_unique (back := back) (back' := back' ++ added)
      (by rw [← split, queue, split']; simp) fresh fresh'
    subst same
    exact holds.ahead (by simpa using early) absent front back' (by simpa using split') fresh x
      inFront

/-- The pending deposits of an epoch keep the provenance. -/
theorem processPendingDeposits (carried : CarriedLegacyDeposit p d)
    {s t : BeaconState preset .pq} {electra : Fork.pectra ≤ Fork.pq}
    (holds : BoundKeyProvenance p d s)
    (computed : Consensus.processPendingDeposits config checks s electra = .ok t) :
    BoundKeyProvenance p d t := by
  obtain ⟨last, pending, postponed, view, validators, balances, queue⟩ :=
    processPendingDeposits_walk (walk := BoundKeyView p d) computed
      (fun view status => view.move status) (fun view ok => view.apply carried ok) holds
  have closed := (view.close).of_validators validators balances
  unfold BoundKeyProvenance
  rw [show (t.pendingDeposits (by decide)).data.toList = pending ++ postponed from queue]
  exact closed

/-- Each stage of an epoch keeps the provenance. -/
theorem epochStage (carried : CarriedLegacyDeposit p d) {k : EpochStage}
    {s t : BeaconState preset .pq} (holds : BoundKeyProvenance p d s)
    (computed : EpochStage.action config checks k s = .ok t) : BoundKeyProvenance p d t := by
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
theorem processEpoch (carried : CarriedLegacyDeposit p d) {s t : BeaconState preset .pq}
    (holds : BoundKeyProvenance p d s) (computed : Consensus.processEpoch config checks s = .ok t) :
    BoundKeyProvenance p d t :=
  (processEpoch_trace computed).transport
    (fun a b => BoundKeyProvenance p d a → BoundKeyProvenance p d b) (fun _ => id)
    (fun one two => two ∘ one)
    (fun _ _ _ _ action held => BoundKeyProvenance.epochStage carried held action) holds

/-- A slot keeps the provenance. -/
theorem advanceSlot (carried : CarriedLegacyDeposit p d) {s t : BeaconState preset .pq}
    (holds : BoundKeyProvenance p d s) (computed : Consensus.advanceSlot config checks s = .ok t) :
    BoundKeyProvenance p d t := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps computed
  have cached := BoundKeyProvenance.recordsKept carried holds
    (recordsKept_processSlot run.cachedOk)
  have epoched : BoundKeyProvenance p d run.epoched := by
    rcases epochIfLast_cases run.epochedOk with ⟨_, crossed⟩ | ⟨_, same⟩
    · exact BoundKeyProvenance.processEpoch carried cached crossed
    · rw [same]
      exact cached
  exact BoundKeyProvenance.recordsKept carried epoched
    (RecordsKept.of_validators (after := run.result))

/-- A block keeps the provenance. -/
theorem processBlock (carried : CarriedLegacyDeposit p d) {s t : BeaconState preset .pq}
    {engine : ExecutionEngine preset .pq} {block : BeaconBlock preset .pq}
    (holds : BoundKeyProvenance p d s)
    (computed : Consensus.processBlock config checks engine s block = .ok t) :
    BoundKeyProvenance p d t :=
  BoundKeyProvenance.recordsKept carried holds (recordsKept_processBlock (Nat.le_refl _) computed)

end BoundKeyProvenance

/-! ## The base case and the run -/

/-- At the first PQ state, each pending deposit names a BLS key or reaches a validator.

The upgrade renames a deposit for a validator to that validator's key, which is a request form. -/
theorem upgradeToPq_pendingDeposit_reaches {pre : BeaconState preset .hegota}
    {p : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok p)
    {e : PendingDeposit} (queued : e ∈ (p.pendingDeposits (by decide)).data) :
    isLegacyPubkey e.pubkey.bytes = true ∨
      depositTargetPosition p e.pubkey e.withdrawalCredentials ≠ none := by
  obtain ⟨merged, mid, -, ok, rfl⟩ := upgradeToPq_merged upgraded
  rw [upgradeToPqMerged_pendingDeposits ok, computePendingDeposits,
    computePendingDepositsWith_eq_scan, Array.mem_filterMap] at queued
  obtain ⟨old, -, renamed⟩ := queued
  split at renamed
  · rename_i index _
    obtain rfl := Option.some.inj renamed
    refine .inr ?_
    have inside : index.val < mid.validators.data.size := by
      rw [(computeValidators_spec (upgradeToPqMerged_validators ok)).1]
      exact index.isLt
    have key : (upgradePqKeys (upgradePqDataMap merged)[index.val]?
        merged.validators.data[index]).pubkey =
          requestPubkey mid.validators.data[index.val].xmssPubkey := by
      rw [upgradePqDataMap_getElem?, Fin.getElem_fin, upgradeToPqMerged_pendingKey ok index.isLt,
        upgradeToPqMerged_pubkey ok inside]
    unfold depositTargetPosition validatorDepositRecordPubkey
    simp only [show Fork.pq ≤ Fork.pq from Nat.le_refl _, ↓reduceIte, key,
      computeValidatorDepositPubkey_requestPubkey]
    rw [← upgradeToPqMerged_pubkey ok inside, Ne, Array.findIdx?_eq_none_iff]
    exact fun absent => by simpa using absent _ (Array.getElem_mem inside)
  · split at renamed
    · rename_i legacy
      obtain rfl := Option.some.inj renamed
      exact .inl legacy
    · cases renamed

/-- **At the first PQ state the provenance holds for any deposit.**

Each holder of a key comes from the upgrade.

Each deposit pending names a BLS key or reaches a validator. -/
theorem upgradeToPq_boundKeyProvenance {pre : BeaconState preset .hegota}
    {p : BeaconState preset .pq} (upgraded : upgradeToPq config pre = .ok p) (d : PendingDeposit) :
    BoundKeyProvenance p d p := by
  obtain ⟨merged, mid, -, ok, same⟩ := upgradeToPq_merged upgraded
  refine ⟨fun v member => ?_, fun e member _ => by simpa using member,
    fun _ i v found _ => .inl ⟨v, found, rfl⟩,
    fun _ _ front back split _ e inFront =>
      upgradeToPq_pendingDeposit_reaches upgraded (by
        have member : e ∈ front ++ d :: back := List.mem_append_left _ inFront
        rw [← split] at member
        simpa using member),
    nofun, id⟩
  subst same
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  rw [upgradeToPqMerged_pubkey ok inside]
  exact isLegacyPubkey_requestPubkey _

/-- No upgrade follows a state at PQ, the last fork. -/
theorem processUpgrades_pq {s : BeaconState preset .pq} {after : ForkedBeaconState preset}
    (computed : processUpgrades config checks ⟨.pq, s⟩ = .ok after) : after = ⟨.pq, s⟩ :=
  processUpgrades_induction (property := fun x => x = ⟨.pq, s⟩)
    (fun {pre _} same ok => absurd (fork_lt_pq_of_upgradeNext ok)
      (by subst same; exact (by decide : ¬ Fork.pq < Fork.pq))) rfl
    computed

/-- **Along a run from the first PQ state, the provenance of the key bound by `d` holds.**

Every state of the run is at PQ. -/
theorem Run.boundKeyProvenance {pre : BeaconState preset .hegota} {p : BeaconState preset .pq}
    (upgraded : upgradeToPq config pre = .ok p) {d : PendingDeposit}
    (carried : CarriedLegacyDeposit p d) :
    ∀ {a : ForkedBeaconState preset}, Run config checks ⟨.pq, p⟩ a →
      ∃ s, a = ⟨.pq, s⟩ ∧ BoundKeyProvenance p d s
  | _, .nil => ⟨p, rfl, upgradeToPq_boundKeyProvenance upgraded d⟩
  | _, .snoc pre step => by
    obtain ⟨m, same, holds⟩ := Run.boundKeyProvenance upgraded carried pre
    cases step with
    | slot ok =>
      subst same
      simp only [advanceSlotAcross, bind_ok_iff] at ok
      obtain ⟨next, advanced, upgrades⟩ := ok
      exact ⟨next, processUpgrades_pq upgrades,
        BoundKeyProvenance.advanceSlot carried holds advanced⟩
    | block engine signed due ok =>
      cases same
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps ok
      exact ⟨_, rfl, BoundKeyProvenance.processBlock carried holds blockRun.processedOk⟩

end EthLib.Consensus
