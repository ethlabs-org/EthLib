module

/-!
# Key agreement at Izar

The stop is a premise on Heze runs, not a rule of the specification.
Read the store after each slot, repeating the previous store at missed slots.

The first block at or after the stop decides whether to apply the last pre-stop payload.

Finalize that child or a descendant.

A checkpoint whose epoch has advanced through missed slots is not enough.
-/

@[expose] public section

namespace EthLib.Consensus.RegistrationPause

variable {Id Key : Type}

/-- The latest write for a validator, keyed by its stable pre-fork identity. -/
inductive Write (Id Key : Type) where
  | self (slot : Nat) (key : Key)
  | consolidation (slot : Nat) (target : Id)

structure Store (Id Key : Type) where
  validator : Id → Option (Write Id Key)
  builder : Id → Option Key

structure Run (Id Key : Type) where
  after : Nat → Store Id Key
  finalizedBlock : Nat → Prop
  finalizedSlot : Nat

/-- The first slot of the stop epoch admits no write, including a parent request. -/
def Stopped (r : Run Id Key) (stop fork : Nat) : Prop :=
  ∀ s, stop ≤ s → s < fork → r.after s = r.after (s - 1)

/-- Both histories contain the same finalized block and hence its post-state.
The checkpoint boundary can be later than its root block when slots were missed. -/
structure SharedFinalized (a b : Run Id Key) (stop fork root : Nat) : Prop where
  pastStop : stop ≤ root
  beforeFork : root < fork
  leftBlock : a.finalizedBlock root
  rightBlock : b.finalizedBlock root
  left : root ≤ a.finalizedSlot
  right : root ≤ b.finalizedSlot
  shared : a.after root = b.after root

def stopSlot (izar slotsPerEpoch : Nat) := (izar - 1024) * slotsPerEpoch

variable {a b : Run Id Key} {stop fork root : Nat}

theorem after_eq_of_stopped {α : Type} {after : Nat → α}
    (h : ∀ s, stop ≤ s → s < fork → after s = after (s - 1)) (lo : stop ≤ root)
    (hi : root < fork) : after (fork - 1) = after root := by
  suffices ∀ s, root ≤ s → s < fork → after s = after root from
    this (fork - 1) (by omega) (by omega)
  intro s
  induction s with
  | zero => intro le _; rw [show root = 0 by omega]
  | succ s ih =>
    intro le lt
    by_cases eq : root = s + 1
    · rw [eq]
    · exact (h (s + 1) (by omega) lt).trans (ih (by omega) (by omega))

theorem store_eq_of_stopped (h : Stopped a stop fork) (lo : stop ≤ root)
    (hi : root < fork) : a.after (fork - 1) = a.after root :=
  after_eq_of_stopped (after := a.after) h lo hi

theorem stores_eq (ha : Stopped a stop fork) (hb : Stopped b stop fork)
    (f : SharedFinalized a b stop fork root) : a.after (fork - 1) = b.after (fork - 1) :=
  (store_eq_of_stopped ha f.pastStop f.beforeFork).trans
    (f.shared.trans (store_eq_of_stopped hb f.pastStop f.beforeFork).symm)

/-- `compute_validators` in Izar fork.md:118–132 reads only finalized self writes.
Neither the source's exit nor the outcome of a consolidation changes the key. -/
def validatorKey (derive : Id → Key) (id : Id) (finalized : Nat) : Option (Write Id Key) → Key
  | some (.self slot key) => if slot ≤ finalized then key else derive id
  | _ => derive id

/-- A write present in a block cannot be dated later than that block. -/
def Dated (r : Run Id Key) : Prop :=
  ∀ s id slot key, (r.after s).validator id = some (.self slot key) → slot ≤ s

theorem validator_keys_eq {izar slots : Nat} (derive : Id → Key)
    (ha : Stopped a (stopSlot izar slots) (izar * slots))
    (hb : Stopped b (stopSlot izar slots) (izar * slots))
    (f : SharedFinalized a b (stopSlot izar slots) (izar * slots) root)
    (dated : Dated a) (id : Id) :
    validatorKey derive id a.finalizedSlot ((a.after (izar * slots - 1)).validator id) =
      validatorKey derive id b.finalizedSlot ((b.after (izar * slots - 1)).validator id) := by
  rw [← stores_eq ha hb f, store_eq_of_stopped ha f.pastStop f.beforeFork]
  cases e : (a.after root).validator id with
  | none => rfl
  | some w =>
    cases w with
    | consolidation => rfl
    | self slot key =>
      have h := dated root id slot key e
      simp [validatorKey, Nat.le_trans h f.left, Nat.le_trans h f.right]

/-- `get_eligible_builder_pq_registrations` tests membership in a set.

It does not filter writes by their slot.

The set holds the non-exiting builder pubkeys. -/
def builderKey (derive : Id → Key) (id : Id) (eligible : Bool) (record : Option Key) : Key :=
  match eligible, record with
  | true, some key => key
  | _, _ => derive id

theorem builder_keys_eq (derive : Id → Key) (id : Id) (eligible : Bool)
    (ha : Stopped a stop fork) (hb : Stopped b stop fork)
    (f : SharedFinalized a b stop fork root) :
    builderKey derive id eligible ((a.after (fork - 1)).builder id) =
      builderKey derive id eligible ((b.after (fork - 1)).builder id) := by
  rw [stores_eq ha hb f]

theorem builder_keys_ne_of_exit (derive : Id → Key) (id : Id) {key : Key}
    (different : key ≠ derive id) :
    builderKey derive id true (some key) ≠ builderKey derive id false (some key) := different

end EthLib.Consensus.RegistrationPause
