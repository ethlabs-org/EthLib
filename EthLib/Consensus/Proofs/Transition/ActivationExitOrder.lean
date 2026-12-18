module

public import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.Genesis
public import EthLib.Consensus.Proofs.Transition.PqUnqueuedExit
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.UpgradeFilterFacts
import EthLib.Consensus.Proofs.Churn
import EthLib.Consensus.Proofs.Time
import Batteries.Data.UInt

/-!
# Activation before exit

Every validator in a reachable state activates no later than it exits.

It also exits no later than it can withdraw.

A new validator has no exit epoch.

An exit is only assigned to a validator whose activation epoch has passed.

An activation is only assigned to a validator whose exit is not yet assigned.

An activation is only assigned to a validator that is eligible by the finalized epoch.
-/

@[expose] public section

namespace EthLib.Consensus

open Base Uint64 Serialization.Ssz Cryptography.Bls

variable {preset : Preset} {fork : Base.Fork} {config : Config} {checks : SignatureChecks}
  {engine : ExecutionEngine preset fork} {state after : BeaconState preset fork}

/-- Every validator activates no later than it exits. -/
def ActivationExitOrder (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, v.activationEpoch ≤ v.exitEpoch

namespace ActivationExitOrder

private theorem far_max (e : Epoch) : e ≤ FAR_FUTURE_EPOCH := by
  have := e.toNat_lt
  change e.toNat ≤ (FAR_FUTURE_EPOCH).toNat
  change e.toNat ≤ 18446744073709551615
  omega

private theorem exit_pending {v : Validator} (ordered : v.activationEpoch ≤ v.exitEpoch)
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH) : v.exitEpoch = FAR_FUTURE_EPOCH := by
  exact UInt64.le_antisymm (far_max _) (pending ▸ ordered)

/-- From Izar, a validator whose exit PQ assigned outside the exit queue. -/
private abbrev Unq (config : Config) (f : Base.Fork) (v : Validator) : Prop :=
  .izar ≤ f ∧ PqUnqueuedExit config v

/-- A validator activates no later than it exits, or PQ assigned its exit outside the queue. -/
private abbrev Ord (config : Config) (f : Base.Fork) (v : Validator) : Prop :=
  v.activationEpoch ≤ v.exitEpoch ∨ Unq config f v

/-- Every validator activates no later than it exits, up to the PQ exits outside the queue. -/
private def OrderW (config : Config) (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, Ord config fork v

/-- An assigned exit comes at least the seed lookahead and one epoch after the activation. -/
private def Gap (preset : Preset) (v : Validator) : Prop :=
  v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    v.activationEpoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ v.exitEpoch.toNat

/-- Every validator with an assigned exit has the gap after its activation, up to the PQ exits. -/
private def ExitGap (config : Config) (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, Gap preset v ∨ Unq config fork v

private theorem gap_far {v : Validator} (gap : Gap preset v)
    (pending : v.activationEpoch = FAR_FUTURE_EPOCH) : v.exitEpoch = FAR_FUTURE_EPOCH := by
  refine Classical.byContradiction fun assigned => ?_
  have bound := gap assigned
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have := v.exitEpoch.toNat_lt
  rw [pending] at bound
  omega

/-- An assigned exit waits the withdrawal delay before the validator can withdraw. -/
private def Delayed (config : Config) (v : Validator) : Prop :=
  v.exitEpoch ≠ FAR_FUTURE_EPOCH →
    v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
      v.withdrawableEpoch.toNat

/-- Every validator with an assigned exit waits the withdrawal delay, up to the PQ exits. -/
private def ExitDelay (config : Config) (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, Delayed config v ∨ Unq config fork v

/-- From Izar, a PQ exit outside the queue whose withdrawable epoch the Izar rewrite's cap bounds.

The cap is the unregistered delay after the Izar fork epoch. -/
private abbrev UnqCapped (config : Config) (f : Base.Fork) (v : Validator) : Prop :=
  Unq config f v ∧ v.withdrawableEpoch.toNat ≤
    config.IZAR_FORK_EPOCH.toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat

/-- A validator has no withdrawable epoch before its exit is assigned.

After that, if it is not slashed, it can withdraw at most the withdrawal delay after its exit.

The PQ exits outside the queue are the exception, and the Izar rewrite's cap bounds them. -/
private def Upper (config : Config) (f : Base.Fork) (v : Validator) : Prop :=
  (v.exitEpoch = FAR_FUTURE_EPOCH → v.withdrawableEpoch = FAR_FUTURE_EPOCH) ∧
    (v.slashed = false → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      v.withdrawableEpoch.toNat ≤
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∨
          UnqCapped config f v)

/-- Every validator has no withdrawable epoch before its exit is assigned.

After that, every validator that is not slashed meets the delay bound, up to the PQ exits. -/
private def ExitUpper (config : Config) (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, Upper config fork v

/-- An assigned exit comes from a validator whose activation epoch the epoch has reached. -/
private def Reached (epoch : Epoch) (v : Validator) : Prop :=
  v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ epoch

/-- From Izar, an assigned exit before the activation is at most the epoch `e`.

From Izar it is also the Izar fork epoch or comes before the validator entered. -/
private def Pin (config : Config) (e : Epoch) (v : Validator) : Prop :=
  v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.exitEpoch < v.activationEpoch →
    v.exitEpoch ≤ e ∧ (v.exitEpoch = config.IZAR_FORK_EPOCH ∨ ExitBeforeEntry config v)

/-- An unassigned exit is pinned. -/
private theorem Pin.of_unassigned {e : Epoch} {v : Validator}
    (far : v.exitEpoch = FAR_FUTURE_EPOCH) : Pin config e v :=
  fun assigned => absurd far assigned

/-- An exit no earlier than the activation is pinned. -/
private theorem Pin.of_le {e : Epoch} {v : Validator} (le : v.activationEpoch ≤ v.exitEpoch) :
    Pin config e v :=
  fun _ before => absurd le (UInt64.not_le.mpr before)

/-- A pin at an epoch holds at every later epoch. -/
private theorem Pin.mono {e e' : Epoch} {v : Validator} (le : e ≤ e') (pin : Pin config e v) :
    Pin config e' v :=
  fun assigned early => (pin assigned early).imp_left (UInt64.le_trans · le)

/-- Every validator with an assigned exit has reached its activation epoch, up to the PQ exits.

From Izar an exit before the activation is also pinned (`Pin`) at the current epoch. -/
private def Activated (config : Config) (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, (Reached (getCurrentEpoch s) v ∨ Unq config fork v) ∧
    (.izar ≤ fork → Pin config (getCurrentEpoch s) v)

/-- A validator with an assigned activation was eligible by an epoch, at every fork. -/
private def Elig (bound : Epoch) (v : Validator) : Prop :=
  v.activationEpoch ≠ FAR_FUTURE_EPOCH → v.activationEligibilityEpoch ≤ bound

/-- Every validator with an assigned activation was eligible by the finalized epoch. -/
private def Eligible (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data,
    Elig s.finalizedCheckpoint.epoch v

/-- From Izar, the current epoch has reached the Izar fork epoch. -/
private def ForkReached (config : Config) (s : BeaconState preset fork) : Prop :=
  .izar ≤ fork → config.IZAR_FORK_EPOCH ≤ getCurrentEpoch s

/-- A write of one validator keeps its eligibility below the bound, if it was below it. -/
private abbrev EligibleStep (bound : Epoch) (old v : Validator) : Prop :=
  Elig bound old → Elig bound v

/-- From Izar at the fork `g`, the gap and the activations, with their pins, hold. -/
private abbrev Ctx (config : Config) (g : Base.Fork) (s : BeaconState preset fork) : Prop :=
  .izar ≤ g → ExitGap config s ∧ Activated config s

/-- A step after which the properties hold.

Each holds after it whenever it held before, and the step never lowers the finalized epoch.

Some fields need more: the gap, the Izar fork epoch reached, or the delays of PQ to cross into it.
-/
private structure Kept (config : Config) {f g : Fork} (s : BeaconState preset f)
    (t : BeaconState preset g) : Prop where
  -- From Izar the order, the delay, the gap and the upper bound also read the pins of `Activated`.
  order : Ctx config g s → OrderW config s → OrderW config t
  delay : (f < .izar → .izar ≤ g → config.UpgradeDelayFits) → Ctx config g s →
    ExitDelay config s → ExitDelay config t
  gap : (.izar ≤ g → Activated config s) → ExitGap config s → ExitGap config t
  fin : s.finalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch
  reached : ForkReached config s → ForkReached config t
  eligible : ForkReached config s → Eligible s → Eligible t
  upper : Ctx config g s → ExitUpper config s → ExitUpper config t
  activated : ExitGap config s → Activated config s → Activated config t

/-- A weak property is kept when the plain one is, and the PQ exception carries over. -/
private theorem keepW {P : Validator → Prop} {f : Base.Fork} {old v : Validator}
    (plain : P old → P v) (unq : Unq config f old → Unq config f v) :
    P old ∨ Unq config f old → P v ∨ Unq config f v :=
  Or.imp plain unq

/-- Before Izar no exit is assigned outside the queue. -/
private theorem noUnq {f : Base.Fork} {v : Validator} (early : f < .izar) : ¬ Unq config f v :=
  fun ⟨pq, _⟩ => absurd pq (Nat.not_le_of_lt early)

private theorem eligibleStep_queue {bound : Epoch} {old : Validator} (next : Epoch)
    (queued : old.activationEligibilityEpoch = FAR_FUTURE_EPOCH) :
    EligibleStep bound old { old with activationEligibilityEpoch := next } := by
  intro held assigned
  have below := held assigned
  rw [queued] at below
  exact UInt64.le_trans (far_max next) below

private theorem addValidator_keeps {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {xmssPubkey : XMSSPubkey} {vrfRoot : VRFRoot}
    {amount : Gwei}
    (ok : addValidatorToRegistry state pubkey withdrawalCredentials amount xmssPubkey vrfRoot
      = .ok after) :
    after.slot = state.slot ∧ after.finalizedCheckpoint = state.finalizedCheckpoint := by
  unfold addValidatorToRegistry at ok
  split at ok
  · simp only [addValidatorToRegistryAltair, liftAccessor_ok, bind_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := ok
    exact ⟨rfl, rfl⟩
  split at ok
  · cases ok
    exact ⟨rfl, rfl⟩
  · cases ok

namespace Kept

private theorem refl (s : BeaconState preset fork) : Kept config s s :=
  ⟨fun _ => id, fun _ _ => id, fun _ => id, UInt64.le_refl _, id, fun _ => id, fun _ => id,
    fun _ h => h⟩

private theorem trans {f g h : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : Kept config s t) (two : Kept config t u)
    (le : g ≤ h := by first | exact Nat.le_refl _ | decide)
    (forward : f ≤ g := by first | exact Nat.le_refl _ | decide) :
    Kept config s u :=
  have down (c : Ctx config h s) : Ctx config g s := fun pq => c (Nat.le_trans pq le)
  have lift (c : Ctx config h s) : Ctx config h t := fun pq =>
    ⟨one.gap (fun p => (down c p).2) (c pq).1, one.activated (c pq).1 (c pq).2⟩
  ⟨fun c => two.order (lift c) ∘ one.order (down c),
    fun fits c => two.2 (fun early pq => fits (Nat.lt_of_le_of_lt forward early) pq) (lift c) ∘
      one.2 (fun early pq => fits early (Nat.le_trans pq le)) (down c),
    fun a gs => two.gap (fun p => one.activated gs (a p))
      (one.gap (fun p => a (Nat.le_trans p le)) gs),
    UInt64.le_trans one.fin two.fin, two.reached ∘ one.reached,
    fun r e => two.eligible (one.reached r) (one.eligible r e),
    fun c => two.upper (lift c) ∘ one.upper (down c),
    fun g h => two.activated (one.gap (fun _ => h) g) (one.activated g h)⟩

/-- The PQ exception at one fork holds at a later fork. -/
private theorem unq_mono {f g : Fork} {v : Validator} (le : f ≤ g) :
    Unq config f v → Unq config g v :=
  fun ⟨pq, unqueued⟩ => ⟨Nat.le_trans pq le, unqueued⟩

private theorem of_data_le {g : Fork} {t : BeaconState preset g}
    (same : t.validators.data = state.validators.data)
    (finalized : state.finalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch)
    (epoch : getCurrentEpoch state ≤ getCurrentEpoch t)
    (forkLe : fork ≤ g := by first | exact Nat.le_refl _ | (dsimp only; decide))
    (reach : .izar ≤ g → .izar ≤ fork := by
      first | exact id | (intro pq; dsimp only at pq; exact absurd pq (by decide))) :
    Kept config state t :=
  ⟨fun _ h v member => (h v (same ▸ member)).imp id (unq_mono forkLe),
    fun _ _ h v member => (h v (same ▸ member)).imp id (unq_mono forkLe),
    fun _ h v member => (h v (same ▸ member)).imp id (unq_mono forkLe), finalized,
    fun r pq => UInt64.le_trans (r (reach pq)) epoch,
    fun _ h v member assigned => UInt64.le_trans (h v (same ▸ member) assigned) finalized,
    fun _ h v member => ⟨(h v (same ▸ member)).1,
      fun unslashed assigned => ((h v (same ▸ member)).2 unslashed assigned).imp id
        fun capped => ⟨unq_mono forkLe capped.1, capped.2⟩⟩,
    fun _ h v member => ⟨(h v (same ▸ member)).1.imp
      (fun held assigned => UInt64.le_trans (held assigned) epoch) (unq_mono forkLe),
      fun pq => ((h v (same ▸ member)).2 (reach pq)).mono epoch⟩⟩

private theorem of_data {g : Fork} {t : BeaconState preset g}
    (same : t.validators.data = state.validators.data := by rfl)
    (finalized : t.finalizedCheckpoint = state.finalizedCheckpoint := by rfl)
    (slot : t.slot = state.slot := by rfl)
    (forkLe : fork ≤ g := by first | exact Nat.le_refl _ | (dsimp only; decide))
    (reach : .izar ≤ g → .izar ≤ fork := by
      first | exact id | (intro pq; dsimp only at pq; exact absurd pq (by decide))) :
    Kept config state t :=
  of_data_le same (by rw [finalized]; exact UInt64.le_refl _)
    (by simp only [getCurrentEpoch, slot]; exact UInt64.le_refl _) forkLe reach

private theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s a t, step s a = .ok t → Kept config s t) {xs : List α}
    (ok : xs.foldlM step state = .ok after) : Kept config state after :=
  foldlM_ok_rel (Kept config) refl trans keeps ok

/-- A write of one validator, whose new value keeps each property of the old one.

The order and the gap may read the old value's pin. -/
private theorem setValidatorAtPinned {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old)
    (set : state.setValidatorAt i v = .ok after)
    (keeps : (.izar ≤ fork → Pin config (getCurrentEpoch state) old) →
      Ord config fork old → Ord config fork v)
    (delays : (.izar ≤ fork → Pin config (getCurrentEpoch state) old) →
      Delayed config old ∨ Unq config fork old → Delayed config v ∨ Unq config fork v)
    (gaps : (.izar ≤ fork → Pin config (getCurrentEpoch state) old) →
      Gap preset old ∨ Unq config fork old → Gap preset v ∨ Unq config fork v)
    (eligibles : EligibleStep state.finalizedCheckpoint.epoch old v)
    (uppers : (.izar ≤ fork → Pin config (getCurrentEpoch state) old) →
      Upper config fork old → Upper config fork v := by exact fun _ => id)
    (reaches : Gap preset old ∨ Unq config fork old →
      (Reached (getCurrentEpoch state) old ∨ Unq config fork old) ∧
        (.izar ≤ fork → Pin config (getCurrentEpoch state) old) →
      (Reached (getCurrentEpoch state) v ∨ Unq config fork v) ∧
        (.izar ≤ fork → Pin config (getCurrentEpoch state) v) := by exact fun _ h => h) :
    Kept config state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[i] = old := by simpa [getValidatorAt, inside] using found
  have mem := oldEq ▸ Array.getElem_mem inside
  have pinOf (c : Ctx config fork state) : .izar ≤ fork → Pin config (getCurrentEpoch state) old :=
    fun pq => ((c pq).2 old mem).2 pq
  refine ⟨fun c h w member => ?_, fun _ c h w member => ?_, fun act h w member => ?_,
    UInt64.le_refl _, id, fun _ h w member => ?_, fun c h w member => ?_,
    fun g h w member => ?_⟩ <;>
    simp only [BeaconState.putValidator, RootedForkList.data_set] at member <;>
    rcases Array.mem_or_eq_of_mem_set member with member | rfl
  · exact h w member
  · exact keeps (pinOf c) (h old mem)
  · exact h w member
  · exact delays (pinOf c) (h old mem)
  · exact h w member
  · exact gaps (fun pq => (act pq old mem).2 pq) (h old mem)
  · exact h w member
  · exact eligibles (h old mem)
  · exact h w member
  · exact uppers (pinOf c) (h old mem)
  · exact h w member
  · exact reaches (g old mem) (h old mem)

/-- A write of one validator, whose new value keeps each property of the old one. -/
private theorem setValidatorAt {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old)
    (set : state.setValidatorAt i v = .ok after)
    (keeps : Ord config fork old → Ord config fork v)
    (delays : Delayed config old ∨ Unq config fork old → Delayed config v ∨ Unq config fork v)
    (gaps : Gap preset old ∨ Unq config fork old → Gap preset v ∨ Unq config fork v)
    (eligibles : EligibleStep state.finalizedCheckpoint.epoch old v)
    (uppers : Upper config fork old → Upper config fork v := by exact id)
    (reaches : Gap preset old ∨ Unq config fork old →
      (Reached (getCurrentEpoch state) old ∨ Unq config fork old) ∧
        (.izar ≤ fork → Pin config (getCurrentEpoch state) old) →
      (Reached (getCurrentEpoch state) v ∨ Unq config fork v) ∧
        (.izar ≤ fork → Pin config (getCurrentEpoch state) v) := by exact fun _ h => h) :
    Kept config state after :=
  setValidatorAtPinned found set (fun _ => keeps) (fun _ => delays) (fun _ => gaps) eligibles
    (fun _ => uppers) reaches

private theorem setValidator {i : ValidatorIndex} {old v : Validator}
    (found : getValidator state i = .ok old)
    (set : state.setValidator i v = .ok after)
    (keeps : Ord config fork old → Ord config fork v)
    (delays : Delayed config old ∨ Unq config fork old → Delayed config v ∨ Unq config fork v)
    (gaps : Gap preset old ∨ Unq config fork old → Gap preset v ∨ Unq config fork v)
    (eligibles : EligibleStep state.finalizedCheckpoint.epoch old v)
    (uppers : Upper config fork old → Upper config fork v := by exact id)
    (reaches : Gap preset old ∨ Unq config fork old →
      (Reached (getCurrentEpoch state) old ∨ Unq config fork old) ∧
        (.izar ≤ fork → Pin config (getCurrentEpoch state) old) →
      (Reached (getCurrentEpoch state) v ∨ Unq config fork v) ∧
        (.izar ≤ fork → Pin config (getCurrentEpoch state) v) := by exact fun _ h => h) :
    Kept config state after :=
  setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) keeps delays gaps eligibles uppers reaches

/-- A validator whose exit comes before it entered waits the withdrawal delay. -/
private theorem delayed_of_exitBeforeEntry {v : Validator} (entry : ExitBeforeEntry config v) :
    Delayed config v := by
  intro _
  cases slashed : v.slashed
  · exact Nat.le_of_eq (entry.2.2.1 slashed).symm
  · exact entry.2.2.2 slashed

/-- Take a write that keeps the epochs and the slashing.

Suppose it moves the eligibility only past the epoch `e`.

Then it keeps an exit before entry that is at most `e`. -/
private theorem entry_of_epochs {e : Epoch} {old v : Validator}
    (a : v.activationEpoch = old.activationEpoch) (x : v.exitEpoch = old.exitEpoch)
    (w : v.withdrawableEpoch = old.withdrawableEpoch) (s : v.slashed = old.slashed)
    (later : old.activationEligibilityEpoch ≠ v.activationEligibilityEpoch →
      e < v.activationEligibilityEpoch)
    (le : old.exitEpoch ≤ e) (entry : ExitBeforeEntry config old) : ExitBeforeEntry config v := by
  obtain ⟨before, eligible, unslashed, slashed⟩ := entry
  refine ⟨a ▸ x ▸ before, ?_, ?_, ?_⟩
  · rw [x]
    by_cases same : old.activationEligibilityEpoch = v.activationEligibilityEpoch
    · exact same ▸ eligible
    · exact UInt64.lt_of_le_of_lt le (later same)
  · rw [s, w, x]; exact unslashed
  · rw [s, w, x]; exact slashed

/-- An exit before the activation is assigned. -/
private theorem assigned_of_lt {v : Validator} (before : v.exitEpoch < v.activationEpoch) :
    v.exitEpoch ≠ FAR_FUTURE_EPOCH := fun far => by
  rw [far] at before
  exact absurd before (UInt64.not_lt.mpr (far_max _))

/-- The same write keeps the PQ exception, given the old value's pin. -/
private theorem unq_of_epochs {f : Base.Fork} {e : Epoch} {old v : Validator}
    (a : v.activationEpoch = old.activationEpoch) (x : v.exitEpoch = old.exitEpoch)
    (w : v.withdrawableEpoch = old.withdrawableEpoch) (s : v.slashed = old.slashed)
    (later : old.activationEligibilityEpoch ≠ v.activationEligibilityEpoch →
      e < v.activationEligibilityEpoch)
    (pin : .izar ≤ f → Pin config e old) : Unq config f old → Unq config f v := by
  intro ⟨pq, exception⟩
  rcases exception with unset | lowered | entry
  · exact ⟨pq, .inl (a.trans unset)⟩
  · exact ⟨pq, .inr (.inl (x.trans lowered))⟩
  · exact ⟨pq, .inr (.inr (entry_of_epochs a x w s later
      (pin pq (assigned_of_lt entry.1) entry.1).1 entry))⟩

/-- The same write keeps the pin. -/
private theorem pin_of_epochs {e : Epoch} {old v : Validator}
    (a : v.activationEpoch = old.activationEpoch) (x : v.exitEpoch = old.exitEpoch)
    (w : v.withdrawableEpoch = old.withdrawableEpoch) (s : v.slashed = old.slashed)
    (later : old.activationEligibilityEpoch ≠ v.activationEligibilityEpoch →
      e < v.activationEligibilityEpoch)
    (pin : Pin config e old) : Pin config e v := by
  intro assigned before
  rw [x] at assigned ⊢
  rw [a, x] at before
  obtain ⟨le, fork | entry⟩ := pin assigned before
  · exact ⟨le, .inl fork⟩
  · exact ⟨le, .inr (entry_of_epochs a x w s later le entry)⟩

/-- The queue sets the eligibility past the current epoch, or keeps it. -/
private theorem queueForActivation_later {v queued : Validator}
    (ok : queueForActivation state v = .ok queued) :
    v.activationEligibilityEpoch ≠ queued.activationEligibilityEpoch →
      getCurrentEpoch state < queued.activationEligibilityEpoch := by
  unfold queueForActivation at ok
  split at ok
  · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq] at ok
    obtain ⟨next, sum, rfl⟩ := ok
    intro _
    have total := Uint64.addChecked_ok_iff.mp sum
    have one : (1 : UInt64).toNat = 1 := rfl
    apply UInt64.lt_iff_toNat_lt.mpr
    dsimp only
    omega
  · cases ok; exact fun moved => absurd rfl moved

/-- A write that keeps the activation, exit and withdrawable epochs and the slashing.

It may set the eligibility, but only past the current epoch. -/
private theorem setValidatorAt_epochs {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old)
    (set : state.setValidatorAt i v = .ok after)
    (epochs : v.activationEpoch = old.activationEpoch ∧ v.exitEpoch = old.exitEpoch ∧
      v.withdrawableEpoch = old.withdrawableEpoch ∧ v.slashed = old.slashed)
    (later : old.activationEligibilityEpoch ≠ v.activationEligibilityEpoch →
      getCurrentEpoch state < v.activationEligibilityEpoch)
    (eligibles : EligibleStep state.finalizedCheckpoint.epoch old v) :
    Kept config state after := by
  obtain ⟨a, x, w, s⟩ := epochs
  have unq := fun pin => unq_of_epochs (config := config) (f := fork) a x w s later pin
  -- An exception that does not read the eligibility needs no pin.
  have plain : Unq config fork old → Unq config fork v ∨ Delayed config v ∧
      (v.slashed = false → v.withdrawableEpoch.toNat =
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) := by
    intro ⟨pq, exception⟩
    rcases exception with unset | lowered | entry
    · exact .inl ⟨pq, .inl (a.trans unset)⟩
    · exact .inl ⟨pq, .inr (.inl (x.trans lowered))⟩
    · refine .inr ⟨?_, fun unslashed => ?_⟩
      · have delayed := delayed_of_exitBeforeEntry entry
        simpa only [Delayed, x, w] using delayed
      · rw [w, x]; exact entry.2.2.1 (s ▸ unslashed)
  refine setValidatorAtPinned found set
    (fun pin ord => ord.imp (fun le => by rw [a, x]; exact le) (unq pin))
    (fun _ held => ?_)
    (fun pin gap => gap.imp (fun held => by simpa only [Gap, a, x] using held) (unq pin))
    eligibles (fun _ ⟨far, bound⟩ => ⟨fun exit => ?_, fun unslashed assigned => ?_⟩)
    (fun _ ⟨reach, pin⟩ => ⟨reach.imp (fun held => by simpa only [Reached, a, x] using held)
      (unq pin), fun pq => pin_of_epochs a x w s later (pin pq)⟩)
  · rcases held with delayed | exception
    · exact .inl (by simpa only [Delayed, x, w] using delayed)
    · exact (plain exception).symm.imp_left And.left
  · rw [w]; exact far (x ▸ exit)
  · rcases bound (s ▸ unslashed) (x ▸ assigned) with le | exception
    · exact .inl (by rw [w, x]; exact le)
    · rcases plain exception.1 with unq | ⟨-, exact⟩
      · exact .inr ⟨unq, by rw [w]; exact exception.2⟩
      · exact .inl (Nat.le_of_eq (exact unslashed))

/-- A write that keeps every epoch and the slashing keeps each property. -/
private theorem setValidatorAt_same {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old)
    (set : state.setValidatorAt i v = .ok after)
    (epochs : v.activationEpoch = old.activationEpoch ∧ v.exitEpoch = old.exitEpoch ∧
      v.withdrawableEpoch = old.withdrawableEpoch ∧ v.slashed = old.slashed ∧
      v.activationEligibilityEpoch = old.activationEligibilityEpoch) :
    Kept config state after := by
  obtain ⟨a, e, w, s, l⟩ := epochs
  apply setValidatorAt_epochs found set ⟨a, e, w, s⟩ (fun moved => absurd l.symm moved)
  intro held
  simp only [Elig, a, l] at held ⊢
  exact held

private theorem setValidator_same {i : ValidatorIndex} {old v : Validator}
    (found : getValidator state i = .ok old)
    (set : state.setValidator i v = .ok after)
    (epochs : v.activationEpoch = old.activationEpoch ∧ v.exitEpoch = old.exitEpoch ∧
      v.withdrawableEpoch = old.withdrawableEpoch ∧ v.slashed = old.slashed ∧
      v.activationEligibilityEpoch = old.activationEligibilityEpoch) :
    Kept config state after :=
  setValidatorAt_same (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) epochs

/-- A step whose registry holds members of the state and new values with the properties. -/
private theorem ofNew {t : BeaconState preset fork} {N : Validator → Prop}
    (members : ∀ x ∈ t.validators.data, x ∈ state.validators.data ∨ N x)
    (finalized : t.finalizedCheckpoint = state.finalizedCheckpoint) (slot : t.slot = state.slot)
    (ord : OrderW config state → ∀ w, N w → Ord config fork w)
    (del : ExitDelay config state → ∀ w, N w → Delayed config w ∨ Unq config fork w)
    (gap : ExitGap config state → ∀ w, N w → Gap preset w ∨ Unq config fork w)
    (elig : ForkReached config state → Eligible state → ∀ w, N w →
      Elig state.finalizedCheckpoint.epoch w)
    (up : ExitUpper config state → ∀ w, N w → Upper config fork w)
    (reach : ExitGap config state → Activated config state → ∀ w, N w →
      (Reached (getCurrentEpoch state) w ∨ Unq config fork w) ∧
        (.izar ≤ fork → Pin config (getCurrentEpoch state) w)) :
    Kept config state t := by
  have epochEq : getCurrentEpoch t = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  refine ⟨fun _ h x member => ?_, fun _ _ h x member => ?_, fun _ h x member => ?_,
    by rw [finalized]; exact UInt64.le_refl _, fun r pq => epochEq ▸ r pq,
    fun r h x member => ?_, fun _ h x member => ?_, fun g h x member => ?_⟩ <;>
    rcases members x member with member | new
  · exact h x member
  · exact ord h x new
  · exact h x member
  · exact del h x new
  · exact h x member
  · exact gap h x new
  · rw [finalized]; exact h x member
  · rw [finalized]; exact elig r h x new
  · exact h x member
  · exact up h x new
  · rw [epochEq]; exact h x member
  · rw [epochEq]; exact reach g h x new

/-- A step whose registry is that of the state but for one new value with the properties. -/
private theorem ofMembers {t : BeaconState preset fork} {w : Validator}
    (members : ∀ x ∈ t.validators.data, x ∈ state.validators.data ∨ x = w)
    (finalized : t.finalizedCheckpoint = state.finalizedCheckpoint) (slot : t.slot = state.slot)
    (ord : OrderW config state → Ord config fork w)
    (del : ExitDelay config state → Delayed config w ∨ Unq config fork w)
    (gap : ExitGap config state → Gap preset w ∨ Unq config fork w)
    (elig : ForkReached config state → Eligible state →
      Elig state.finalizedCheckpoint.epoch w)
    (up : ExitUpper config state → Upper config fork w)
    (reach : ExitGap config state → Activated config state →
      (Reached (getCurrentEpoch state) w ∨ Unq config fork w) ∧
        (.izar ≤ fork → Pin config (getCurrentEpoch state) w)) :
    Kept config state t :=
  ofNew members finalized slot (fun h _ e => e ▸ ord h) (fun h _ e => e ▸ del h)
    (fun h _ e => e ▸ gap h) (fun r h _ e => e ▸ elig r h) (fun h _ e => e ▸ up h)
    (fun g h _ e => e ▸ reach g h)

/-- A member of a registry with one position set is a member of the registry, or the new value.
-/
private theorem mem_set_or {a : Array Validator} {i : Nat} {inside : i < a.size}
    {v x : Validator} (member : x ∈ a.set i v inside) : x ∈ a ∨ x = v :=
  Array.mem_or_eq_of_mem_set member

private theorem append {v : Validator}
    (added : after.validators.data = state.validators.data.push v)
    (pending : v.exitEpoch = FAR_FUTURE_EPOCH) (unassigned : v.activationEpoch = FAR_FUTURE_EPOCH)
    (finalized : after.finalizedCheckpoint = state.finalizedCheckpoint)
    (slot : after.slot = state.slot)
    (unwithdrawable : v.withdrawableEpoch = FAR_FUTURE_EPOCH := by rfl) :
    Kept config state after := by
  have epochEq : getCurrentEpoch after = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  refine ⟨fun _ h w member => ?_, fun _ _ h w member => ?_, fun _ h w member => ?_,
    by rw [finalized]; exact UInt64.le_refl _, fun r pq => epochEq ▸ r pq,
    fun _ h w member => ?_, fun _ h w member => ?_, fun _ h w member => ?_⟩ <;>
    rw [added] at member <;> rcases Array.mem_push.mp member with member | rfl
  · exact h w member
  · exact .inl (by rw [pending]; exact far_max _)
  · exact h w member
  · exact .inl fun assigned => absurd pending assigned
  · exact h w member
  · exact .inl fun assigned => absurd pending assigned
  · rw [finalized]; exact h w member
  · exact fun assigned => absurd unassigned assigned
  · exact h w member
  · exact ⟨fun _ => unwithdrawable, fun _ assigned => absurd pending assigned⟩
  · rw [epochEq]; exact h w member
  · exact ⟨.inl fun assigned => absurd pending assigned, fun _ => Pin.of_unassigned pending⟩

private theorem initiateValidatorExit {i : ValidatorIndex} {v : Validator}
    (found : getValidator state i = .ok v)
    (assigned : v.activationEpoch ≤ getCurrentEpoch state)
    (ok : Consensus.initiateValidatorExit config state i = .ok after) :
    Kept config state after := by
  obtain ⟨old, read, unchanged | ⟨_, queued, _, exited, queue, delayed, set⟩⟩ :=
    initiateValidatorExit_ok ok
  · rw [unchanged.2]; exact refl _
  · have equal := Except.ok.inj (read.symm.trans found)
    have same := (exitQueue_validators_removed queue).1
    have removed : Kept config state (removeValidatorPqRegistration state i) :=
      of_data (state := state)
    exact removed.trans <| (of_data (congrArg (·.data) same) (frame_exitQueue queue).finalized
      (frame_exitQueue queue).slot).trans <|
      setValidator (config := config) ((getValidator_of_validators_eq same i).trans read) set
        (fun _ => .inl (by
          have later := exitQueue_lt_removed queue
          have bound := UInt64.le_iff_toNat_le.mp assigned
          rw [UInt64.le_iff_toNat_le]
          rw [equal]
          dsimp only at *
          omega))
        -- The new exit waits exactly the withdrawal delay.
        (fun _ => .inl fun _ => by
          have sum := (Uint64.addChecked_ok_iff.mp delayed).2
          dsimp only
          omega)
        -- The new exit is beyond the seed lookahead of the current epoch.
        (fun _ => .inl fun _ => by
          have later := exitQueue_lt_removed queue
          have bound := UInt64.le_iff_toNat_le.mp assigned
          subst equal
          dsimp only at *
          omega)
        (fun held => held)
        -- The new exit leaves the withdrawable epoch exactly the delay after it.
        (fun _ => by
          have sum := (Uint64.addChecked_ok_iff.mp delayed).2
          have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
          have below := (Uint64.addChecked_ok_iff.mp delayed).1
          refine ⟨fun exitFar => UInt64.toNat_inj.mp ?_, fun _ _ => .inl ?_⟩
          · have exitNat := congrArg UInt64.toNat exitFar
            dsimp only at *
            omega
          · dsimp only at *
            omega)
        -- The new exit starts from a validator that the epoch has reached, after its activation.
        (fun _ _ => ⟨.inl fun _ => by
          subst equal
          simp only [getCurrentEpoch, (frame_exitQueue queue).slot]
          exact assigned, fun _ => Pin.of_le (by
          have later := exitQueue_lt_removed queue
          have bound := UInt64.le_iff_toNat_le.mp assigned
          rw [UInt64.le_iff_toNat_le]
          rw [equal]
          dsimp only at *
          omega)⟩)

private theorem increaseBalance {i : ValidatorIndex} {amount : Gwei}
    (ok : Consensus.increaseBalance state i amount = .ok after) :
    Kept config state after :=
  of_data (congrArg (·.data) (increaseBalance_validators ok)) (frame_increaseBalance ok).finalized
    (frame_increaseBalance ok).slot

private theorem decreaseBalance {i : ValidatorIndex} {amount : Gwei}
    (ok : Consensus.decreaseBalance state i amount = .ok after) :
    Kept config state after :=
  of_data (congrArg (·.data) (decreaseBalance_validators ok)) (frame_decreaseBalance ok).finalized
    (frame_decreaseBalance ok).slot

/-- Slashing keeps an exit before entry.

It keeps the epochs but the withdrawable one, which it only raises. -/
private theorem entry_of_slash {old v : Validator}
    (a : v.activationEpoch = old.activationEpoch) (x : v.exitEpoch = old.exitEpoch)
    (l : v.activationEligibilityEpoch = old.activationEligibilityEpoch)
    (raise : old.withdrawableEpoch ≤ v.withdrawableEpoch) (slashed : v.slashed = true)
    (entry : ExitBeforeEntry config old) : ExitBeforeEntry config v := by
  obtain ⟨before, eligible, plain, kept⟩ := entry
  have raised := UInt64.le_iff_toNat_le.mp raise
  refine ⟨by rw [a, x]; exact before, by rw [x, l]; exact eligible,
    fun unslashed => absurd (slashed.symm.trans unslashed) (by decide), fun _ => ?_⟩
  rw [x]
  cases flag : old.slashed
  · have := plain flag; omega
  · have := kept flag; omega

private theorem unq_of_slash {f : Base.Fork} {old v : Validator}
    (a : v.activationEpoch = old.activationEpoch) (x : v.exitEpoch = old.exitEpoch)
    (l : v.activationEligibilityEpoch = old.activationEligibilityEpoch)
    (raise : old.withdrawableEpoch ≤ v.withdrawableEpoch) (slashed : v.slashed = true) :
    Unq config f old → Unq config f v := by
  intro ⟨pq, exception⟩
  rcases exception with unset | lowered | entry
  · exact ⟨pq, .inl (a.trans unset)⟩
  · exact ⟨pq, .inr (.inl (x.trans lowered))⟩
  · exact ⟨pq, .inr (.inr (entry_of_slash a x l raise slashed entry))⟩

private theorem pin_of_slash {e : Epoch} {old v : Validator}
    (a : v.activationEpoch = old.activationEpoch) (x : v.exitEpoch = old.exitEpoch)
    (l : v.activationEligibilityEpoch = old.activationEligibilityEpoch)
    (raise : old.withdrawableEpoch ≤ v.withdrawableEpoch) (slashed : v.slashed = true)
    (pin : Pin config e old) : Pin config e v := by
  intro assigned before
  rw [x] at assigned ⊢
  rw [a, x] at before
  obtain ⟨le, fork | entry⟩ := pin assigned before
  · exact ⟨le, .inl fork⟩
  · exact ⟨le, .inr (entry_of_slash a x l raise slashed entry)⟩

private theorem slashValidator {i : ValidatorIndex} {v : Validator}
    {whistleblower : Option ValidatorIndex}
    (found : getValidator state i = .ok v)
    (assigned : v.activationEpoch ≤ getCurrentEpoch state)
    (ok : Consensus.slashValidator config state i whistleblower = .ok after) :
    Kept config state after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have raise : run.validator.withdrawableEpoch ≤
      run.validator.withdrawableEpoch ⊔ run.withdrawable := by
    rw [UInt64.max_def]
    split
    · assumption
    · exact UInt64.le_refl _
  have unq : ∀ {f : Base.Fork}, Unq config f run.validator →
      Unq config f { run.validator with
        slashed := true
        withdrawableEpoch := run.validator.withdrawableEpoch ⊔ run.withdrawable } :=
    unq_of_slash rfl rfl rfl raise rfl
  have first := (initiateValidatorExit found assigned run.exitedOk).trans
    (setValidator (config := config) run.validatorOk run.markedOk (fun h => h.imp id unq)
      (keepW (fun h assigned => by
      -- Slashing only raises the withdrawable epoch.
      refine Nat.le_trans (h assigned) (UInt64.le_iff_toNat_le.mp ?_)
      rw [UInt64.max_def]
      split
      · assumption
      · exact UInt64.le_refl _) unq) (fun g => g.imp id unq) (fun held => held)
      (fun held => ⟨fun far => by
        -- An unassigned exit keeps the largest withdrawable epoch.
        rw [held.1 far, UInt64.max_def]
        split
        · exact UInt64.le_antisymm (far_max _) (by assumption)
        · rfl,
        -- The slashed validator is out of reach of the bound.
        fun unslashed => by simp at unslashed⟩)
      (fun _ ⟨reach, pin⟩ => ⟨reach.imp id unq,
        fun pq => pin_of_slash (old := run.validator) rfl rfl rfl raise rfl (pin pq)⟩))
  have second := (of_data (config := config) (state := run.marked)
    (t := { run.marked with slashings := run.slashings })).trans
    ((decreaseBalance run.loweredOk).trans
      ((increaseBalance run.raisedOk).trans (increaseBalance run.lastOk)))
  apply (first.trans second).trans
  rw [run.result_writes]
  exact of_data

private theorem processProposerSlashing {slashing : ProposerSlashing fork}
    (ok : Consensus.processProposerSlashing config checks state slashing = .ok after) :
    Kept config state after := by
  obtain ⟨run, -⟩ := processProposerSlashing_steps ok
  exact slashValidator run.proposerOk (activationLe_of_slashable run.slashable)
    (slashValidator_of_processProposerSlashing ok)

private theorem slashIfSlashable {step next : BeaconState preset fork × Bool}
    {index : ValidatorIndex} (ok : Consensus.slashIfSlashable config step index = .ok next) :
    Kept config step.1 next.1 := by
  obtain ⟨state, slashedAny⟩ := step
  obtain ⟨run, rfl⟩ := slashIfSlashable_steps ok
  refine run.result_of slashedAny (refl _) fun _ slashable slashed => ?_
  apply slashValidator run.validatorOk ?_ slashed
  simp only [isSlashableValidator, Bool.and_eq_true, decide_eq_true_eq] at slashable
  exact slashable.1.2

private theorem processAttesterSlashing {slashing : AttesterSlashing preset fork}
    (ok : Consensus.processAttesterSlashing config checks state slashing = .ok after) :
    Kept config state after := by
  have folded := foldlM_slashIfSlashable_of_processAttesterSlashing ok
  exact foldlM_ok_invariant (fun step => Kept config state step.1)
    (fun _ _ _ before ok => before.trans (slashIfSlashable ok))
    (show Kept config state (state, false).1 from refl state) folded

private theorem processVoluntaryExit {signed : SignedVoluntaryExit}
    (ok : Consensus.processVoluntaryExit config checks state signed = .ok after) :
    Kept config state after := by
  unfold Consensus.processVoluntaryExit at ok
  simp only [bind_ok_iff, ensure_ok_iff, liftAccessor_ok, liftSsz_ok] at ok
  obtain ⟨v, found, _, active, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, exited⟩ := ok
  exact initiateValidatorExit found (activationLe_of_active active) exited

private theorem applyPendingDeposit {deposit : PendingDeposit}
    (ok : Consensus.applyPendingDeposit config checks state deposit = .ok after) :
    Kept config state after := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, raised⟩ |
    ⟨-, mid, added, rfl |
      ⟨index, validator, withdrawable, pq, atEnd, read, sum, set⟩⟩
  · exact refl _
  · exact increaseBalance raised
  · exact append (addValidatorToRegistry_validators_eq_push added) rfl rfl
      (addValidator_keeps added).2 (addValidator_keeps added).1
  · -- From Izar the validator of a legacy deposit exits at once (spec e181c0d1e). It was just added
    -- with no activation, so the PQ exception covers its exit.
    have pushed := addValidatorToRegistry_validators_eq_push added
    have first := append (config := config) pushed rfl rfl
      (addValidator_keeps added).2 (addValidator_keeps added).1
    have found := getValidator_eq_ok_iff.mp read
    rw [pushed, atEnd, Array.getElem?_push_size, Option.some.injEq] at found
    have unassigned : validator.activationEpoch = FAR_FUTURE_EPOCH := by rw [← found]; rfl
    have uneligible : validator.activationEligibilityEpoch = FAR_FUTURE_EPOCH := by
      rw [← found]; rfl
    have unslashed : validator.slashed = false := by rw [← found]; rfl
    have unq : Unq config fork { validator with
        exitEpoch := getCurrentEpoch mid, withdrawableEpoch := withdrawable } :=
      ⟨pq, .inl unassigned⟩
    -- Its exit, the current epoch, comes before it entered, with the deposit's delay.
    have entry : getCurrentEpoch mid ≠ FAR_FUTURE_EPOCH → ExitBeforeEntry config { validator with
        exitEpoch := getCurrentEpoch mid, withdrawableEpoch := withdrawable } := by
      intro live
      have below := UInt64.lt_of_le_of_ne (far_max (getCurrentEpoch mid)) live
      have total := (Uint64.addChecked_ok_iff.mp sum).2
      refine ⟨?_, ?_, fun _ => total, fun flag => absurd (unslashed.symm.trans flag) (by decide)⟩
      · change getCurrentEpoch mid < validator.activationEpoch
        rw [unassigned]; exact below
      · change getCurrentEpoch mid < validator.activationEligibilityEpoch
        rw [uneligible]; exact below
    refine first.trans (setValidator read set (fun _ => .inr unq) (fun _ => .inr unq)
      (fun _ => .inr unq) (fun _ assigned => absurd unassigned assigned) (fun _ => ⟨?_, ?_⟩)
      (fun _ _ => ⟨.inr unq, fun _ live _ => ⟨UInt64.le_refl _, .inr (entry live)⟩⟩))
    · -- A far exit leaves no room for a delay, so the withdrawable epoch is far too.
      intro far
      have total := (Uint64.addChecked_ok_iff.mp sum)
      have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      have exitNat := congrArg UInt64.toNat far
      apply UInt64.toNat_inj.mp
      dsimp only at exitNat ⊢
      omega
    · -- Its withdrawable epoch is exactly the delay after its exit, so no cap is needed.
      exact fun _ _ => .inl (Nat.le_of_eq (Uint64.addChecked_ok_iff.mp sum).2)

private theorem applyDeposit {pubkey : BLSPubkey} {credentials : Bytes32} {amount : Gwei}
    {signature : BLSSignature}
    (ok : Consensus.applyDeposit config checks state pubkey credentials amount signature =
      .ok after) : Kept config state after := by
  rcases applyDeposit_cases ok with rfl | ⟨_, _, _, rfl | ⟨-, added⟩, -, rfl⟩ | ⟨_, ok⟩
  · exact refl _
  · exact of_data
  · exact (append (addValidatorToRegistry_validators_eq_push added) rfl rfl
      (addValidator_keeps added).2 (addValidator_keeps added).1).trans of_data
  · exact applyPendingDeposit ok

private theorem processDeposit {before : fork < .hegota} {deposit : Deposit}
    (ok : Consensus.processDeposit config checks before state deposit = .ok after) :
    Kept config state after := by
  obtain ⟨_, _, next, _, credited⟩ := processDeposit_ok ok
  exact (of_data (state := state)
    (t := { state with eth1DepositIndex := fun _ => next })).trans (applyDeposit credited)

private theorem processBlsToExecutionChange {signed : SignedBLSToExecutionChange}
    (ok : Consensus.processBlsToExecutionChange config checks state signed = .ok after) :
    Kept config state after := by
  obtain ⟨run, rfl⟩ := processBlsToExecutionChange_ok ok
  have found := run.validatorOk
  have set := run.nextOk
  exact setValidator_same (config := config) found set ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem queueExcessActiveBalance {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : Consensus.queueExcessActiveBalance state electra index = .ok after) :
    Kept config state after := by
  obtain ⟨_, rfl⟩ := queueExcessActiveBalance_writes ok
  exact of_data

private theorem switchToCompoundingValidator {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (ok : Consensus.switchToCompoundingValidator state electra index = .ok after) :
    Kept config state after := by
  rcases switchToCompoundingValidator_run_or_credentials ok with
      ⟨run, rfl⟩ | ⟨rv, rc, rRead, rWrite⟩
  case inr => exact setValidator (config := config) rRead rWrite id id id (fun held => held)
  exact (setValidator (config := config) run.validatorOk run.switchedOk id id id
    (fun held => held)).trans (queueExcessActiveBalance run.queuedOk)

/-- A request that may exit its validator was activated by the current epoch, at every fork.

It has been active for `SHARD_COMMITTEE_PERIOD` epochs, with no overflow. -/
private theorem activationLe_of_canRequest {v : Validator}
    (allowed : canRequest config state v = .ok true) :
    v.activationEpoch ≤ getCurrentEpoch state := by
  unfold canRequest at allowed
  dsimp only at allowed
  split at allowed
  · cases allowed
  · simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff, pure, Except.pure,
      Except.ok.injEq, decide_eq_true_eq] at allowed
    obtain ⟨eligible, sum, le⟩ := allowed
    have sumNat := (Uint64.addChecked_ok_iff.mp sum).2
    have leNat := UInt64.le_iff_toNat_le.mp le
    rw [UInt64.le_iff_toNat_le]
    omega

private theorem processWithdrawalRequest {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : Consensus.processWithdrawalRequest config state electra request = .ok after) :
    Kept config state after := by
  unfold Consensus.processWithdrawalRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals try first
    | (cases ok; done)
    | (cases ok; exact refl _)
  -- A full exit of a validator that may request it, with nothing owed.
  · rename_i position _ _ index converted _ _ _ canOk allowed _ _ _ _ _
    have indexEq : index.toNat = position :=
      (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp converted))).2
    subst allowed
    exact initiateValidatorExit (getValidator_eq_ok_iff.mpr (by simp [indexEq]))
      (activationLe_of_canRequest canOk) (liftAccessor_ok.mp ok)
  -- A partial withdrawal writes no validator.
  · rename_i position _ _ index converted _ _ _ _ _ _ _ _ _
    have indexEq : index.toNat = position :=
      (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp converted))).2
    have inside : index.toNat < state.validators.data.size := by rw [indexEq]; exact position.isLt
    exact of_data (congrArg (·.data) (requestPartialWithdrawal_kept ok).1)
      (frame_requestPartialWithdrawal inside ok).finalized
      (frame_requestPartialWithdrawal inside ok).slot

/-- From Izar, an exit request by the XMSS key of a validator. -/
private theorem processVoluntaryExitRequest {pq : .izar ≤ fork} {request : VoluntaryExitRequest}
    (ok : Consensus.processVoluntaryExitRequest config state pq request = .ok after) :
    Kept config state after := by
  rcases processVoluntaryExitRequest_exits ok with rfl | ⟨_, _, read, canOk, exited⟩
  · exact refl _
  -- An exit of a validator that may request it.
  · exact initiateValidatorExit read (activationLe_of_canRequest canOk) exited

private theorem queueConsolidation {electra : .pectra ≤ fork}
    {sourceIndex targetIndex : ValidatorIndex} {source : Validator}
    (found : state.validators.data[sourceIndex.toNat]? = some source)
    (assigned : source.activationEpoch ≤ getCurrentEpoch state)
    (ok : Consensus.queueConsolidation config state electra sourceIndex source targetIndex =
      .ok after) : Kept config state after := by
  obtain ⟨run, rfl⟩ := queueConsolidation_steps ok
  have churnOk := run.churned
  exact (of_data (config := config) (state := state) (t := run.churn.result.1) rfl).trans <|
    (setValidator (config := config) (old := source)
      (getValidator_eq_ok_iff.mpr (by simpa using found)) run.writtenOk (fun _ => .inl (by
      have early := (computeConsolidationEpochAndUpdateChurn_first churnOk).1
      have bound := UInt64.le_iff_toNat_le.mp assigned
      rw [UInt64.le_iff_toNat_le]
      dsimp only at *
      omega))
      -- The source's new exit waits exactly the withdrawal delay.
      (fun _ => .inl fun _ => by
        have sum := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).2
        dsimp only at *
        omega)
      -- The source's new exit is beyond the seed lookahead of the current epoch.
      (fun _ => .inl fun _ => by
        have early := (computeConsolidationEpochAndUpdateChurn_first churnOk).1
        have bound := UInt64.le_iff_toNat_le.mp assigned
        change source.activationEpoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤
          UInt64.toNat _
        dsimp only at *
        omega)
      (fun held => held)
      -- The source's new exit leaves the withdrawable epoch exactly the delay after it.
      (fun _ => by
        have sum := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).2
        have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
        have below := (Uint64.addChecked_ok_iff.mp run.withdrawalOk).1
        refine ⟨fun exitFar => UInt64.toNat_inj.mp ?_, fun _ _ => .inl ?_⟩
        · have exitNat := congrArg UInt64.toNat exitFar
          dsimp only at *
          omega
        · dsimp only at *
          omega)
      -- The source's new exit starts from a validator that the epoch has reached.
      --
      -- So the exit starts after its activation.
      (fun _ _ => ⟨.inl fun _ => assigned, fun _ => Pin.of_le (by
        have early := (computeConsolidationEpochAndUpdateChurn_first churnOk).1
        have bound := UInt64.le_iff_toNat_le.mp assigned
        apply UInt64.le_iff_toNat_le.mpr
        dsimp only at *
        omega)⟩)).trans of_data

private theorem processConsolidationRequest {electra : .pectra ≤ fork}
    {request : ConsolidationRequest}
    (ok : Consensus.processConsolidationRequest config state electra request = .ok after) :
    Kept config state after := by
  rcases consolidationRequest_cases ok with rfl | ⟨_, _, _, switched⟩ |
    ⟨_, _, _, _, accepted, queued⟩
  · exact refl _
  · exact switchToCompoundingValidator switched
  -- The source is active, so its activation epoch is at most the current one.
  · exact queueConsolidation accepted.sourceAt (activationLe_of_active accepted.sourceActive) queued

private theorem processDepositRequest {electra : .pectra ≤ fork} {request : DepositRequest}
    (ok : Consensus.processDepositRequest state electra request = .ok after) :
    Kept config state after :=
  of_data (congrArg (·.data) (processDepositRequest_registry_balances ok).1)
    (frame_processDepositRequest ok).finalized (frame_processDepositRequest ok).slot

private theorem processExecutionRequests {body : BeaconBlockBody preset fork}
    {electra : .pectra ≤ fork ∧ fork < .glamsterdam}
    (ok : Consensus.processExecutionRequests config state body electra = .ok after) :
    Kept config state after := by
  simp only [Consensus.processExecutionRequests, bind_ok_iff, ← Array.foldlM_toList] at ok
  obtain ⟨_, deposits, _, withdrawals, consolidations⟩ := ok
  exact (foldlM (fun _ _ _ ok => processDepositRequest ok) deposits).trans <|
    (foldlM (fun _ _ _ ok => processWithdrawalRequest ok) withdrawals).trans
      (foldlM (fun _ _ _ ok => processConsolidationRequest ok) consolidations)

private theorem genesisDeposit {before : fork < .hegota} {leaves : Array DepositData}
    {entry : Deposit × Nat}
    (ok : Consensus.genesisDeposit config checks before leaves state entry = .ok after) :
    Kept config state after := by
  simp only [Consensus.genesisDeposit, bind_ok_iff] at ok
  obtain ⟨root, _, deposited⟩ := ok
  exact (of_data (state := state)
    (t := { state with
      eth1Data := fun _ => { state.eth1Data before with depositRoot := root } })).trans
    (processDeposit deposited)

private theorem activateAtGenesis {index : Nat} (early : fork < .izar)
    (ok : Consensus.activateAtGenesis state index = .ok after) :
    Kept config state after := by
  simp only [Consensus.activateAtGenesis, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, _, _, set⟩ := ok
  have none : ∀ {w : Validator}, ¬ Unq config fork w := noUnq early
  refine setValidatorAt found set ?_ ?_ ?_ ?_ ?_ ?_ <;> split
  · exact fun _ => .inl (by change (0 : UInt64) ≤ _; exact UInt64.zero_le)
  · exact fun w => .inl (w.resolve_right none)
  · exact fun w => .inl (w.resolve_right none)
  · exact fun w => .inl (w.resolve_right none)
  · intro w
    refine .inl fun assigned => ?_
    have bound := (w.resolve_right none) assigned
    dsimp only at *
    change 0 + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ _
    omega
  · exact fun w => .inl (w.resolve_right none)
  · exact fun _ _ => by change (0 : UInt64) ≤ _; exact UInt64.zero_le
  · exact id
  · exact fun ⟨one, two⟩ => ⟨one, fun u a => .inl ((two u a).resolve_right fun c => none c.1)⟩
  · exact fun ⟨one, two⟩ => ⟨one, fun u a => .inl ((two u a).resolve_right fun c => none c.1)⟩
  · exact fun _ _ => ⟨.inl fun _ => by change (0 : UInt64) ≤ _; exact UInt64.zero_le,
      fun pq => absurd pq (Nat.not_le_of_lt early)⟩
  · exact fun _ w => ⟨.inl (w.1.resolve_right none), fun pq => absurd pq (Nat.not_le_of_lt early)⟩

private theorem updateRegistryEntry {index : Nat}
    (ok : Consensus.updateRegistryEntry config state index = .ok after) :
    Kept config state after := by
  simp only [Consensus.updateRegistryEntry, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, queued, queuedOk, marked, markedOk, ok⟩ := ok
  have epochs : queued.activationEpoch = v.activationEpoch ∧ queued.exitEpoch = v.exitEpoch ∧
      queued.withdrawableEpoch = v.withdrawableEpoch ∧
      queued.slashed = v.slashed := by
    unfold queueForActivation at queuedOk
    split at queuedOk
    · simp only [bind_ok_iff, liftAccessor_ok, pure, Except.pure, Except.ok.injEq] at queuedOk
      obtain ⟨_, _, rfl⟩ := queuedOk
      exact ⟨rfl, rfl, rfl, rfl⟩
    · cases queuedOk; exact ⟨rfl, rfl, rfl, rfl⟩
  have eligibles : EligibleStep state.finalizedCheckpoint.epoch v queued := by
    unfold queueForActivation at queuedOk
    split at queuedOk
    · rename_i queue
      simp only [bind_ok_iff, pure, Except.pure] at queuedOk
      obtain ⟨_, _, queuedOk⟩ := queuedOk
      cases queuedOk
      simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at queue
      exact eligibleStep_queue _ queue.1
    · cases queuedOk; exact fun held => held
  have first := setValidatorAt_epochs (config := config) found markedOk epochs
    (queueForActivation_later queuedOk) eligibles
  split at ok
  · rename_i active
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨i, converted, exited⟩ := ok
    have indexEq : i.toNat = index := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp converted)).2
    have set : state.setValidator i queued = .ok marked := by
      simpa [setValidator_eq_setValidatorAt, indexEq] using markedOk
    apply first.trans (initiateValidatorExit (getValidator_setValidator_self set) ?_ exited)
    simp only [Bool.and_eq_true] at active
    exact activationLe_of_active active.1
  · cases ok; exact first

/-- From Izar, the pass activates a validator with no activation, at an epoch past the current one.

If its exit is assigned, the pin puts that exit at most the current epoch.

So the exit comes before the activation.

The validator was queued after it exited at once.

PQ-FORK.md describes the case in "An exit before entry is a named PQ exception".

Its exit comes before it entered. -/
private theorem activated_pin {e epoch : Epoch} {v : Validator}
    (far : v.activationEpoch = FAR_FUTURE_EPOCH) (later : e < epoch) (pin : Pin config e v) :
    Pin config e { v with activationEpoch := epoch } ∧
      (v.exitEpoch ≠ FAR_FUTURE_EPOCH → .izar ≤ fork →
        Unq config fork { v with activationEpoch := epoch }) := by
  have pinned : v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.exitEpoch ≤ e ∧
      (v.exitEpoch = config.IZAR_FORK_EPOCH ∨
        ExitBeforeEntry config { v with activationEpoch := epoch }) := by
    intro assigned
    have below : v.exitEpoch < v.activationEpoch := by
      rw [far]; exact UInt64.lt_of_le_of_ne (far_max _) assigned
    obtain ⟨le, fork | ⟨-, eligible, unslashed, slashed⟩⟩ := pin assigned below
    · exact ⟨le, .inl fork⟩
    · exact ⟨le, .inr ⟨UInt64.lt_of_le_of_lt le later, eligible, unslashed, slashed⟩⟩
  refine ⟨fun assigned _ => pinned assigned, fun assigned pq => ⟨pq, .inr ?_⟩⟩
  exact (pinned assigned).2

private theorem updateRegistryEntryElectra {epoch : Epoch} {index : Nat}
    (later : .izar ≤ fork → getCurrentEpoch state < epoch)
    (ok : Consensus.updateRegistryEntryElectra config epoch state index = .ok after) :
    Kept config state after := by
  simp only [Consensus.updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, ok⟩ := ok
  split at ok
  · rename_i queue
    simp only [bind_ok_iff] at ok
    obtain ⟨next, nextOk, set⟩ := ok
    simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at queue
    -- The queue sets the eligibility to the epoch after the current one.
    have past : getCurrentEpoch state < next := by
      have total := Uint64.addChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp nextOk))
      have one : (1 : UInt64).toNat = 1 := rfl
      apply UInt64.lt_iff_toNat_lt.mpr
      omega
    exact setValidatorAt_epochs found (liftAccessor_ok.mp set) ⟨rfl, rfl, rfl, rfl⟩
      (fun _ => past) (eligibleStep_queue _ queue.1)
  split at ok
  · rename_i active
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨i, converted, exited⟩ := ok
    have indexEq : i.toNat = index := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp converted)).2
    apply initiateValidatorExit
      (by simpa [getValidator_eq_getValidatorAt, indexEq] using found) ?_ exited
    simp only [Bool.and_eq_true] at active
    -- At every fork the active-index test implies ordinary activity.
    have ordinary : isActiveValidator v (getCurrentEpoch state) = true := active.1
    exact activationLe_of_active ordinary
  split at ok
  · rename_i eligible
    have far := activationEpoch_of_isEligibleForActivation eligible
    have eligibles : EligibleStep state.finalizedCheckpoint.epoch v
        { v with activationEpoch := epoch } := fun _ _ => by
      simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq] at eligible
      exact eligible.1
    by_cases early : fork < .izar
    case pos =>
      have none : ∀ {w : Validator}, ¬ Unq config fork w := noUnq early
      refine setValidatorAt found (liftAccessor_ok.mp ok) (fun w => .inl ?_)
        (fun w => .inl (w.resolve_right none))
        (fun w => .inl fun assigned => absurd (gap_far (w.resolve_right none) far) assigned)
        eligibles
        (fun ⟨one, two⟩ => ⟨one, fun u a => .inl ((two u a).resolve_right fun c => none c.1)⟩)
        (fun g _ => ⟨.inl fun assigned => absurd (gap_far (g.resolve_right none) far) assigned,
          fun pq => absurd pq (Nat.not_le_of_lt early)⟩)
      change epoch ≤ v.exitEpoch
      rw [exit_pending (w.resolve_right none) far]
      exact far_max _
    -- From Izar an assigned exit before the activation comes before entry, by the pin.
    have pq : Fork.izar ≤ fork := Nat.le_of_not_lt early
    have step := fun pin => activated_pin (config := config) (fork := fork) far (later pq) pin
    -- An unassigned exit stays unassigned, so every property holds of it.
    have unassigned : v.exitEpoch = FAR_FUTURE_EPOCH → Ord config fork
        { v with activationEpoch := epoch } := fun exit => .inl (by
      change epoch ≤ v.exitEpoch
      rw [exit]; exact far_max _)
    refine setValidatorAtPinned found (liftAccessor_ok.mp ok)
      (fun pin _ => ?_) (fun pin _ => ?_) (fun pin _ => ?_) eligibles
      (fun pin ⟨empty, bound⟩ => ⟨empty, fun unslashed assigned =>
        (bound unslashed assigned).imp id fun capped => ⟨(step (pin pq)).2 assigned pq, capped.2⟩⟩)
      (fun _ ⟨_, pin⟩ => ⟨?_, fun _ => (step (pin pq)).1⟩)
    · by_cases exit : v.exitEpoch = FAR_FUTURE_EPOCH
      · exact unassigned exit
      · exact .inr ((step (pin pq)).2 exit pq)
    · by_cases exit : v.exitEpoch = FAR_FUTURE_EPOCH
      · exact .inl fun assigned => absurd exit assigned
      · exact .inr ((step (pin pq)).2 exit pq)
    · by_cases exit : v.exitEpoch = FAR_FUTURE_EPOCH
      · exact .inl fun assigned => absurd exit assigned
      · exact .inr ((step (pin pq)).2 exit pq)
    · by_cases exit : v.exitEpoch = FAR_FUTURE_EPOCH
      · exact .inl fun assigned => absurd exit assigned
      · exact .inr ((step (pin pq)).2 exit pq)
  · cases ok; exact refl _

private theorem foldActivateValidator (early : fork < .izar) :
    ∀ {indices : List ValidatorIndex} {state after : BeaconState preset fork},
      indices.Nodup →
      (∀ index ∈ indices, ∃ v, getValidator state index = .ok v ∧
        v.activationEpoch = FAR_FUTURE_EPOCH ∧
          v.activationEligibilityEpoch ≤ state.finalizedCheckpoint.epoch) →
      indices.foldlM activateValidator state = .ok after → Kept config state after
  | [], _, _, _, _, ok => by cases ok; exact refl _
  | index :: rest, state, after, unique, eligible, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, tail⟩ := ok
    obtain ⟨v, found, far, low⟩ := eligible index List.mem_cons_self
    obtain ⟨absent, restUnique⟩ := List.nodup_cons.mp unique
    simp only [activateValidator, bind_ok_iff, liftAccessor_ok] at first
    obtain ⟨old, read, _, _, set⟩ := first
    have equal := Except.ok.inj (read.symm.trans found)
    have farOld : old.activationEpoch = FAR_FUTURE_EPOCH := by rw [equal]; exact far
    have none : ∀ {w : Validator}, ¬ Unq config fork w := noUnq early
    have kept : Kept config state middle := setValidator (config := config) read set
      (fun w => .inl (by
        change _ ≤ old.exitEpoch
        rw [exit_pending (w.resolve_right none) farOld]
        exact far_max _))
      (fun w => .inl (w.resolve_right none))
      (fun w => .inl fun assigned => absurd (gap_far (w.resolve_right none) farOld) assigned)
      (fun _ _ => by subst equal; exact low)
      (fun ⟨one, two⟩ => ⟨one, fun u a => .inl ((two u a).resolve_right fun c => none c.1)⟩)
      (fun g _ => ⟨.inl fun assigned => absurd (gap_far (g.resolve_right none) farOld) assigned,
        fun pq => absurd pq (Nat.not_le_of_lt early)⟩)
    refine kept.trans (foldActivateValidator early restUnique (fun other member => ?_) tail)
    have distinct : other ≠ index := fun same => absent (same ▸ member)
    obtain ⟨w, read, pending, lower⟩ := eligible other (List.mem_cons_of_mem _ member)
    exact ⟨w, (getValidator_setValidator_of_ne set distinct).trans read, pending,
      UInt64.le_trans lower kept.fin⟩

/-- The registry updates keep the properties.

From Electra, the ring included, they are one pass that queues, ejects and activates. -/
private theorem processRegistryUpdates
    (ok : Consensus.processRegistryUpdates config state = .ok after) :
    Kept config state after := by
  by_cases electra : .pectra ≤ fork
  · -- Each step activates at the epoch the pass computed, past the current one.
    refine (processRegistryUpdates_invariant_of_electra electra
      (fun t => Kept config state t ∧ t.slot = state.slot)
      (fun epoch epochOk current _ _ ⟨before, slot⟩ step => ⟨before.trans
        (updateRegistryEntryElectra (fun _ => ?_) step),
        (frame_updateRegistryEntryElectra step).slot.trans slot⟩) ⟨refl state, rfl⟩ ok).1
    have sum := (computeActivationExitEpoch_ok_iff.mp epochOk).2
    apply UInt64.lt_iff_toNat_lt.mpr
    simp only [getCurrentEpoch, slot] at sum ⊢
    omega
  obtain ⟨updated, _, first, _, activated⟩ :=
    processRegistryUpdates_ok_of_lt_electra (Nat.lt_of_not_le electra) ok
  have before : fork < .glamsterdam := Nat.lt_trans (Nat.lt_of_not_le electra) (by decide)
  have small : updated.validators.data.size < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (updated.validators.bound before) (UInt64.toNat_lt _)
  refine (foldlM (fun _ _ _ ok => updateRegistryEntry ok) first).trans
    (foldActivateValidator (Nat.lt_trans (Nat.lt_of_not_le electra) (by decide))
      (List.Nodup.sublist (List.take_sublist _ _) (activationQueue_nodup small))
      (fun index member => ?_) activated)
  obtain ⟨position, v, equal, found, eligible⟩ :=
    mem_activationQueue (List.mem_of_mem_take member)
  refine ⟨v, ?_, activationEpoch_of_isEligibleForActivation eligible, ?_⟩
  swap
  · simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq] at eligible
    exact eligible.1
  have inside := (Array.getElem?_eq_some_iff.mp found).1
  have exact : index.toNat = position := by
    have bound : position < UInt64.size := by change position < 2 ^ 64; omega
    rw [← equal, Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' bound]
  simp [getValidator, exact, found]

private theorem processPendingDeposits {electra : .pectra ≤ fork}
    (ok : Consensus.processPendingDeposits config checks state electra = .ok after) :
    Kept config state after := by
  obtain ⟨run, rfl⟩ := processPendingDeposits_applied ok
  exact (foldlM (fun _ _ _ => applyPendingDeposit) run.applies).trans of_data

/-- A validator that is not yet activated, put back into the queue, stays not activated. -/
private theorem queuePreActivation {electra : .pectra ≤ fork} {index : ValidatorIndex}
    (waiting : ∀ v, getValidator state index = .ok v → v.activationEpoch = FAR_FUTURE_EPOCH)
    (ok : Consensus.queuePreActivation state electra index = .ok after) :
    Kept config state after := by
  simp only [Consensus.queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨v, found, _, _, _, _, _, set₁, _, set₂, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setBalance_ok set₁
  have far := waiting v found
  -- The validator has no activation before or after, which is the first PQ exception.
  have unq : ∀ {u : Validator}, u.activationEpoch = FAR_FUTURE_EPOCH →
      Unq config fork v → Unq config fork u := fun unset ⟨pq, _⟩ => ⟨pq, .inl unset⟩
  exact (of_data (state := state)).trans <|
    (setValidator (config := config) (old := v) (by exact found) set₂
      (fun o => o.imp id (unq far)) (fun d => d.imp id (unq far)) (fun g => g.imp id (unq far))
      (fun _ assigned => absurd far assigned)
      (fun ⟨empty, bound⟩ => ⟨empty, fun unslashed assigned =>
        (bound unslashed assigned).imp id fun capped => ⟨unq far capped.1, capped.2⟩⟩)
      (fun _ ⟨reach, pin⟩ => ⟨reach.imp id (unq far), fun pq assigned before => by
        obtain ⟨le, fork | ⟨-, -, unslashed, slashed⟩⟩ := pin pq assigned before
        · exact ⟨le, .inl fork⟩
        · refine ⟨le, .inr ⟨before, ?_, unslashed, slashed⟩⟩
          change v.exitEpoch < FAR_FUTURE_EPOCH
          rw [← far]; exact before⟩)).trans of_data

/-- Putting a validator back into the queue leaves the activation epoch of each validator. -/
private theorem queuePreActivation_activation {electra : .pectra ≤ fork}
    {index other : ValidatorIndex} {w : Validator}
    (ok : Consensus.queuePreActivation state electra index = .ok after)
    (found : getValidator after other = .ok w) :
    ∃ v, getValidator state other = .ok v ∧ v.activationEpoch = w.activationEpoch := by
  simp only [Consensus.queuePreActivation, bind_ok_iff, liftAccessor_ok, pure, Except.pure,
    Except.ok.injEq] at ok
  obtain ⟨v, readV, _, _, _, _, _, set₁, _, set₂, rfl⟩ := ok
  obtain ⟨_, rfl⟩ := setBalance_ok set₁
  by_cases same : other = index
  · subst same
    have written := (getValidator_setValidator_self set₂).symm.trans found
    exact ⟨v, readV, by rw [← Except.ok.inj written]⟩
  · exact ⟨w, (getValidator_setValidator_of_ne set₂ same).symm.trans found, rfl⟩

private theorem foldQueuePreActivation {electra : .pectra ≤ fork} :
    ∀ {indices : List ValidatorIndex} {state after : BeaconState preset fork},
      (∀ index ∈ indices, ∀ v, getValidator state index = .ok v →
        v.activationEpoch = FAR_FUTURE_EPOCH) →
      indices.foldlM (fun s i => Consensus.queuePreActivation s electra i) state = .ok after →
      Kept config state after
  | [], _, _, _, ok => by cases ok; exact refl _
  | index :: rest, state, after, waiting, ok => by
    rw [List.foldlM_cons, bind_ok_iff] at ok
    obtain ⟨middle, first, tail⟩ := ok
    refine (queuePreActivation (config := config) (waiting index List.mem_cons_self) first).trans
      (foldQueuePreActivation (fun other member w found => ?_) tail)
    obtain ⟨v, read, same⟩ := queuePreActivation_activation first found
    exact same ▸ waiting other (List.mem_cons_of_mem _ member) v read

/-- Take an unregistered upgrade to PQ that caps an unslashed withdrawable epoch.

It computed the cap without overflow. -/
private theorem upgradePq_fit {epoch delay : Epoch} {v w : Validator}
    (ok : upgradePqValidator epoch delay false v = .ok w)
    (unslashed : v.slashed = false) : epoch.toNat + delay.toNat < 2 ^ 64 := by
  refine Classical.byContradiction fun fit => ?_
  have fit : ¬ epoch.toNat + delay.toNat < 18446744073709551616 := fit
  simp [upgradePqValidator, unslashed, liftAccessor, liftArith, addChecked, fit,
    Except.mapError, bind, Except.bind] at ok

/-- The upgrade to PQ keeps each property of one validator, up to the exits it lowers.

A registered validator is unchanged, and no validator is activated at the upgrade on the ring. -/
private theorem upgradePqOne {epoch : Epoch} {registered : Bool} {v w : Validator}
    (due : epoch = config.IZAR_FORK_EPOCH)
    (ok : upgradePqValidator epoch config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
      registered v = .ok w) :
    (Ord config .hegota v → Ord config .izar w) ∧
    (config.UpgradeDelayFits → Delayed config v ∨ Unq config .hegota v →
      Delayed config w ∨ Unq config .izar w) ∧
    (Gap preset v ∨ Unq config .hegota v → Gap preset w ∨ Unq config .izar w) ∧
    (∀ bound, Elig bound v → Elig bound w) ∧
    (Upper config .hegota v → Upper config .izar w) ∧
    (Reached epoch v ∨ Unq config .hegota v → Reached epoch w ∨ Unq config .izar w) := by
  have early : Fork.hegota < .izar := by decide
  have pq : Fork.izar ≤ .izar := Nat.le_refl _
  have eq := upgradePqValidator_eq ok
  have off {u : Validator} : ¬ Unq config .hegota u := noUnq early
  cases registered
  case true =>
    simp only [↓reduceIte] at eq
    subst eq
    exact ⟨fun h => .inl (h.resolve_right off), fun _ h => .inl (h.resolve_right off),
      fun h => .inl (h.resolve_right off), fun _ => id,
      fun ⟨a, b⟩ => ⟨a, fun u e => .inl ((b u e).resolve_right fun c => off c.1)⟩,
      fun h => .inl (h.resolve_right off)⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at eq
  subst eq
  -- The exit becomes the earlier of the old exit and the fork epoch.
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have minNat : (min v.exitEpoch epoch).toNat = min v.exitEpoch.toNat epoch.toNat :=
    UInt64.toNat_min _ _
  have wdLe : ∀ unslashed : v.slashed = false,
      (min v.withdrawableEpoch (epoch + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY)).toNat
        = min v.withdrawableEpoch.toNat
          (epoch.toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :=
    fun unslashed => by
    have fit := upgradePq_fit ok unslashed
    rw [UInt64.toNat_min, UInt64.toNat_add, Nat.mod_eq_of_lt fit]
  by_cases lowered : min v.exitEpoch epoch = epoch
  · -- The upgrade lowered the exit to the fork epoch: an exit outside the queue.
    have unq {u : Validator} (exit : u.exitEpoch = min v.exitEpoch epoch) :
        Unq config .izar u := ⟨pq, .inr (.inl (exit.trans (lowered.trans due)))⟩
    refine ⟨fun _ => .inr (unq rfl), fun _ _ => .inr (unq rfl), fun _ => .inr (unq rfl),
      fun _ => id,
      fun ⟨first, _⟩ => ⟨fun exited => ?_, fun unslashed _ => .inr ⟨unq rfl, ?_⟩⟩,
      fun _ => .inr (unq rfl)⟩
    · have exitedNat := congrArg UInt64.toNat exited
      simp only [minNat, farNat] at exitedNat
      have oldFar : v.exitEpoch = FAR_FUTURE_EPOCH := UInt64.toNat_inj.mp (by
        have := v.exitEpoch.toNat_lt; rw [farNat]; omega)
      have wdFar := first oldFar
      show (if v.slashed = true then _ else _) = _
      split
      · exact wdFar
      · rename_i unslashed
        have sum := wdLe (by simpa using unslashed)
        exact UInt64.toNat_inj.mp (by
          have := epoch.toNat_lt
          rw [sum, wdFar, farNat]; omega)
    · -- The cap bounds the withdrawable epoch of the unslashed validator it lowered.
      show (if v.slashed = true then _ else _ : Epoch).toNat ≤ _
      split
      · rename_i slashed
        exact absurd (slashed.symm.trans unslashed) (by decide)
      · rw [wdLe unslashed, ← due]
        omega
  · -- The exit stays, and an unslashed validator can withdraw no later than before.
    have kept : min v.exitEpoch epoch = v.exitEpoch := by
      rw [UInt64.min_def] at lowered ⊢
      split <;> simp_all
    have earlier : v.exitEpoch.toNat ≤ epoch.toNat := by
      have := congrArg UInt64.toNat kept; rw [minNat] at this; omega
    rw [kept]
    have off {u : Validator} : ¬ Unq config .hegota u := noUnq early
    refine ⟨fun h => .inl (h.resolve_right off), fun fits h => .inl fun assigned => ?_,
      fun h => .inl (h.resolve_right off),
      fun _ => id,
      fun ⟨first, second⟩ => ⟨fun exited => ?_, fun unslashed assigned => ?_⟩,
      fun h => .inl (h.resolve_right off)⟩
    · have old := (h.resolve_right off) assigned
      dsimp only
      show _ ≤ (if v.slashed = true then _ else _ : Epoch).toNat
      split
      · exact old
      · rename_i unslashed
        rw [wdLe (by simpa using unslashed)]
        have := fits.delay
        omega
    · have wdFar := first exited
      show (if v.slashed = true then _ else _) = _
      split
      · exact wdFar
      · rename_i unslashed
        have sum := wdLe (by simpa using unslashed)
        exact UInt64.toNat_inj.mp (by
          have := epoch.toNat_lt
          have exitedNat := congrArg UInt64.toNat exited
          dsimp only at exitedNat
          rw [sum, wdFar, farNat]; rw [farNat] at exitedNat; omega)
    · have old := (second unslashed assigned).resolve_right fun c => off c.1
      refine .inl ?_
      dsimp only
      show (if v.slashed = true then _ else _ : Epoch).toNat ≤ _
      split
      · exact old
      · rw [wdLe unslashed]; omega

/-- The upgrade to PQ keeps each validator pinned.

It leaves a registered validator's epochs unchanged, including an assigned exit later than the fork.

Before Izar such an exit already follows the activation.

It caps the exit of every unregistered validator at the upgrade epoch, the Izar fork epoch.

That cap lowers the exit to the epoch, or keeps an exit already earlier.

The activation precedes such an earlier exit before Izar. -/
private theorem upgradePqOne_pin {epoch : Epoch} {registered : Bool} {v w : Validator}
    (due : epoch = config.IZAR_FORK_EPOCH)
    (ok : upgradePqValidator epoch config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY
      registered v = .ok w)
    (ordered : v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ v.exitEpoch) :
    Pin config epoch w := by
  have eq := upgradePqValidator_eq ok
  intro assigned before
  cases registered
  case true =>
    simp only [↓reduceIte] at eq
    subst eq
    exact absurd (ordered assigned) (UInt64.not_le.mpr before)
  simp only [Bool.false_eq_true, ↓reduceIte] at eq
  subst eq
  change min v.exitEpoch epoch ≠ FAR_FUTURE_EPOCH at assigned
  change min v.exitEpoch epoch < v.activationEpoch at before
  change min v.exitEpoch epoch ≤ epoch ∧ (min v.exitEpoch epoch = config.IZAR_FORK_EPOCH ∨ _)
  by_cases lowered : min v.exitEpoch epoch = epoch
  · rw [lowered]
    exact ⟨UInt64.le_refl _, .inl due⟩
  · -- The exit stays: an exit already earlier than the fork epoch.
    have kept : min v.exitEpoch epoch = v.exitEpoch := by
      rw [UInt64.min_def] at lowered ⊢
      split <;> simp_all
    rw [kept] at assigned before
    exact absurd (ordered assigned) (UInt64.not_le.mpr before)

private theorem mergeKept_eq {e : Epoch} {v m : Validator}
    (keep : MergeKeep (preset := preset) e v m)
    (exits : m.exitEpoch = v.exitEpoch ∧ m.withdrawableEpoch = v.withdrawableEpoch) :
    m = ⟨v.pubkey, m.withdrawalCredentials, m.effectiveBalance, v.slashed,
      v.activationEligibilityEpoch, v.activationEpoch, v.exitEpoch, v.withdrawableEpoch,
      m.xmssPubkey, m.vrfRoot⟩ := by
  obtain ⟨key, slashed, activation, eligibility, -, -, -⟩ := keep
  obtain ⟨exit, withdrawable⟩ := exits
  cases m
  cases v
  simp only at key slashed activation eligibility exit withdrawable
  subst key slashed activation eligibility exit withdrawable
  rfl

/-- The upgrade to PQ at its fork epoch keeps the properties, up to the exits it lowers.

It first filters the registrations.

Each position keeps its epochs; the source case has no instance since pq-orbit dcf80de99.

Such a source then exits at the Izar fork epoch, an exit PQ assigned outside the queue. -/
private theorem upgradePq {pre : BeaconState preset .hegota} {post : BeaconState preset .izar}
    (due : getCurrentEpoch pre = config.IZAR_FORK_EPOCH)
    (frame : UpgradeFrame config pre post) (ok : upgradeToIzar config pre = .ok post) :
    Kept config pre post := by
  obtain ⟨merged, -, merge, -, -⟩ := upgradeToIzar_merged ok
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToIzar_validators ok merge)
  obtain ⟨mergedSize, -, positions⟩ := removeUnfinalizedPqRegistrations_positions merge
  have mergedEpoch := removeUnfinalizedPqRegistrations_epoch merge
  have mergedFinalized : merged.finalizedCheckpoint = pre.finalizedCheckpoint := by
    obtain ⟨_, _, _, _, _, _, rfl⟩ := removeUnfinalizedPqRegistrations_shape merge
    rfl
  have epochEq : getCurrentEpoch post = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, frame.slot]
  -- Each validator after the upgrade comes from one of `pre`, through the filter.
  have pull : ∀ w ∈ post.validators.data, ∃ v ∈ pre.validators.data, ∃ m,
      MergeKeep (preset := preset) (getCurrentEpoch pre) v m ∧
      ∃ registered data u, upgradePqValidator (getCurrentEpoch pre)
        config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY registered m = .ok u ∧
        w = upgradePqKeys data u := by
    intro w member
    obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
    have insideMerged : i < merged.validators.data.size := size ▸ inside
    have insidePre : i < pre.validators.data.size := mergedSize ▸ insideMerged
    obtain ⟨m, found, keep⟩ := positions i _ (Array.getElem?_eq_getElem insidePre)
    have read : merged.validators.data[i] = m :=
      Option.some.inj ((Array.getElem?_eq_getElem insideMerged).symm.trans found)
    -- The keys the upgrade places are fields that no property here reads.
    obtain ⟨u, role, keys⟩ := each i insideMerged inside
    rw [mergedEpoch, read] at role
    exact ⟨_, Array.getElem_mem insidePre, m, keep, _, _, u, role, keys⟩
  -- The source case: an exit at the upgrade epoch, outside the queue; no position takes it.
  have sourceUnq : ∀ {m w : Validator} {registered : Bool},
      m.exitEpoch = getCurrentEpoch pre →
      upgradePqValidator (getCurrentEpoch pre)
        config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY registered m = .ok w →
      Unq config .izar w := by
    intro m w registered exit one
    refine ⟨Nat.le_refl _, .inr (.inl ?_)⟩
    rcases upgradePqValidator_exit one with same | lowered
    · rw [same, exit, due]
    · rw [lowered, exit, Std.min_self, due]
  -- Its exit is the Izar fork epoch, the current one, so it is pinned.
  have sourcePin : ∀ {m w : Validator} {registered : Bool},
      m.exitEpoch = getCurrentEpoch pre →
      upgradePqValidator (getCurrentEpoch pre)
        config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY registered m = .ok w →
      Pin config (getCurrentEpoch post) w := by
    intro m w registered exit one _ _
    have fork : w.exitEpoch = getCurrentEpoch pre := by
      rcases upgradePqValidator_exit one with same | lowered
      · rw [same, exit]
      · rw [lowered, exit, Std.min_self]
    exact ⟨by rw [epochEq, fork]; exact UInt64.le_refl _, .inl (fork.trans due)⟩
  -- The source case is withdrawable when it exits, so it meets the upper bound of Izar.
  have sourceUpper : ∀ {m : Validator}, m.exitEpoch = getCurrentEpoch pre →
      m.withdrawableEpoch = getCurrentEpoch pre → Upper config .hegota m := by
    intro m exit withdrawable
    refine ⟨fun far => by rw [withdrawable, ← exit, far], fun _ _ => .inl ?_⟩
    rw [withdrawable, exit]
    exact Nat.le_add_right _ _
  refine ⟨fun _ h w member => ?_, fun fits _ h w member => ?_, fun _ h w member => ?_,
    by rw [frame.finalized]; exact UInt64.le_refl _,
    fun _ _ => by rw [epochEq, due]; exact UInt64.le_refl _,
    fun _ h w member => ?_, fun _ h w member => ?_, fun g h w member => ?_⟩ <;>
    obtain ⟨v, old, m, keep, _, _, _, one, rfl⟩ := pull w member <;>
    rcases keep.2.2.2.2.2.1 with kept | ⟨exit, withdrawable⟩
  · rw [mergeKept_eq keep kept] at one
    exact (upgradePqOne (preset := preset) due one).1 (h v old)
  · exact .inr (sourceUnq exit one :)
  · rw [mergeKept_eq keep kept] at one
    exact (upgradePqOne (preset := preset) due one).2.1
      (fits (by decide) (Nat.le_refl _)) (h v old)
  · exact .inr (sourceUnq exit one :)
  · rw [mergeKept_eq keep kept] at one
    exact (upgradePqOne (preset := preset) due one).2.2.1 (h v old)
  · exact .inr (sourceUnq exit one :)
  -- The eligibility reads the activation epochs, which the filter keeps.
  · rw [frame.finalized]
    refine (upgradePqOne (preset := preset) due one).2.2.2.1 _ ?_
    obtain ⟨-, -, activation, eligibility, -⟩ := keep
    intro assigned
    rw [eligibility]
    exact h v old (activation ▸ assigned)
  · rw [frame.finalized]
    refine (upgradePqOne (preset := preset) due one).2.2.2.1 _ ?_
    obtain ⟨-, -, activation, eligibility, -⟩ := keep
    intro assigned
    rw [eligibility]
    exact h v old (activation ▸ assigned)
  · rw [mergeKept_eq keep kept] at one
    exact (upgradePqOne (preset := preset) due one).2.2.2.2.1 (h v old)
  · exact (upgradePqOne (preset := preset) due one).2.2.2.2.1 (sourceUpper exit withdrawable)
  · rw [mergeKept_eq keep kept] at one
    refine ⟨?_, fun _ => ?_⟩
    · rw [epochEq]
      exact (upgradePqOne (preset := preset) due one).2.2.2.2.2 (h v old).1
    · -- An exit already before the fork epoch stays, after the activation by the pre-PQ gap.
      rw [epochEq]
      exact (upgradePqOne_pin due one fun assigned => by
        have gap := ((g v old).resolve_right (noUnq (by decide))) assigned
        apply UInt64.le_iff_toNat_le.mpr
        dsimp only at gap ⊢
        omega :)
  · exact ⟨.inr (sourceUnq exit one :), fun _ => (sourcePin exit one :)⟩

private theorem upgradeNext {pre : ForkedBeaconState preset}
    {post : {post : ForkedBeaconState preset // pre.fork < post.fork}}
    (due : upgradeDue config pre = true)
    (ok : Consensus.upgradeNext config checks pre = .ok post) :
    Kept config pre.state post.val.state := by
  have frame := upgradeFrame_upgradeNext ok
  obtain ⟨fork, state⟩ := pre
  cases fork <;>
    simp only [Consensus.upgradeNext, bind_ok_iff, pure, Except.pure, Except.ok.injEq, throw,
      throwThe, MonadExceptOf.throw, reduceCtorEq] at ok
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact of_data (upgradeToAltair_spec upgraded).1
      (upgradeFrame_upgradeToAltair upgraded).finalized
      (upgradeFrame_upgradeToAltair upgraded).slot
  · subst ok; exact of_data
  · subst ok; exact of_data
  · subst ok; exact of_data
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeToElectra, bind_ok_iff] at upgraded
    obtain ⟨_, _, _, _, _, _, _, _, _, queued, compounded⟩ := upgraded
    have tail := foldlM (config := config) (fun _ _ _ ok => by
      unfold queueCompoundingExcess at ok
      split at ok
      · split at ok
        · exact queueExcessActiveBalance (liftAccessor_ok.mp ok)
        · cases ok; exact refl _
      · cases ok; exact refl _) compounded
    have head := foldQueuePreActivation (config := config) (electra := by decide)
      (fun _ member _ found => by
        obtain ⟨w, read, far⟩ := preActivation_waiting
          (BeaconState.RegistryWithinLimit.indexable
            (by exact Serialization.Ssz.RootedForkListWith.bound _ (by decide))) member
        simp only [getValidator, read, Except.ok.injEq] at found
        subst found
        exact far) queued
    refine (of_data (state := state) ?_ ?_ ?_ ?_ ?_).trans (head.trans tail)
    all_goals first | rfl | decide
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact of_data (upgradeToFulu_spec upgraded).1 (upgradeFrame_upgradeToFulu upgraded).finalized
      (upgradeFrame_upgradeToFulu upgraded).slot
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact of_data (upgradeToGloas_spec upgraded).1 (upgradeFrame_upgradeToGloas upgraded).finalized
      (upgradeFrame_upgradeToGloas upgraded).slot
  · obtain ⟨_, upgraded, rfl⟩ := ok
    obtain rfl := upgradeToHeze_ok_iff.mp upgraded
    exact of_data (upgradeHezeFields_lists _).1
  · obtain ⟨_, upgraded, rfl⟩ := ok
    simp only [upgradeDue, Config.nextFork, Option.any_some, Bool.and_eq_true, beq_iff_eq]
      at due
    exact upgradePq due.2 frame upgraded
  · obtain ⟨_, upgraded, rfl⟩ := ok
    exact of_data (upgradeToPq_carry upgraded).1 frame.finalized frame.slot
      (reach := fun _ => Nat.le_refl _)

private theorem processEffectiveBalanceUpdates
    (ok : Consensus.processEffectiveBalanceUpdates state = .ok after) :
    Kept config state after := by
  refine Consensus.processEffectiveBalanceUpdates_induction (Kept config state)
    (fun _ _ _ before ok => before.trans ?_) (refl state) ok
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  -- From Izar the cap comes from the seat, which changes no epoch.
  obtain ⟨_, found, _, _, _, _, set⟩ := ok
  exact setValidatorAt found set id id id (fun held => held)

/-- The pending consolidations move balances only. -/
private theorem processPendingConsolidations {electra : .pectra ≤ fork}
    (ok : Consensus.processPendingConsolidations state electra = .ok after) :
    Kept config state after := by
  unfold Consensus.processPendingConsolidations at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' (split at ok <;> try cases ok)
  refine trans (passPendingConsolidations_of (Kept config) refl (fun one two => one.trans two)
    (fun _ => True) (fun _ _ _ lowered raised => ?_) (fun _ _ => trivial) ‹_›).2 of_data
  obtain ⟨_, rfl⟩ := decreaseBalance_eq_ok_iff.mp lowered
  obtain ⟨_, _, rfl⟩ := increaseBalance_eq_ok_iff.mp raised
  exact of_data

/-- Only three epoch stages change the validators, and each of them keeps the order.

Justification is the one stage that can move the finalized epoch, so it is left out. -/
private theorem edge {stage : EpochStage} (later : stage ≠ .justification)
    (edge : EpochStage.Edge config checks stage state after) : Kept config state after := by
  have frame := EpochStage.Edge.frame edge later
  cases stage
  case registry => exact processRegistryUpdates edge
  case pendingDeposits =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingDeposits edge
    · exact edge ▸ refl _
  case effectiveBalances => exact processEffectiveBalanceUpdates edge
  case justification => exact absurd rfl later
  case pendingConsolidations =>
    simp only [EpochStage.Edge] at edge
    split at edge
    · exact processPendingConsolidations edge
    · exact edge ▸ refl _
  all_goals
    exact of_data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩))
      frame.finalized frame.slot

/-- Justification keeps the validators.

From a valid state it does not lower the finalized epoch. -/
private theorem justification (valid : Invariant state)
    (ok : EpochStage.Edge config checks .justification state after) : Kept config state after := by
  obtain ⟨_, finalized, _, _, validators, _⟩ :=
    processJustificationAndFinalization_invariant valid.ordered valid.settled ok
  exact of_data_le (congrArg (·.data) validators) finalized
    (by simp only [getCurrentEpoch, processJustificationAndFinalization_slot ok]
        exact UInt64.le_refl _)

/-- An epoch keeps the order from a valid state: justification first, then the other stages. -/
private theorem processEpoch (valid : Invariant state)
    (ok : Consensus.processEpoch config checks state = .ok after) : Kept config state after := by
  have trace : EpochTrace (EpochStage.action config checks)
      (EpochStage.justification :: EpochStage.epochStages.tail) state after :=
    EpochTrace.run_ok_iff.mp ((processEpoch_eq_run config checks state).symm.trans ok)
  cases trace with
  | cons first rest =>
    have later : ∀ k ∈ EpochStage.epochStages.tail, k ≠ .justification := by
      intro k member
      cases k
      case justification =>
        simp [EpochStage.epochStages, EpochStage.prefixStages, EpochStage.middleStages,
          EpochStage.tailStages] at member
      all_goals nofun
    refine (justification valid (EpochStage.action_cases.mp first)).trans ?_
    refine rest.transport (Kept config) refl (fun a b => a.trans b) fun k member _ _ computed => ?_
    exact edge (later k member) (EpochStage.action_cases.mp computed)

private theorem advanceSlot (valid : Invariant state)
    (ok : Consensus.advanceSlot config checks state = .ok after) :
    Kept config state after := by
  obtain ⟨run, rfl⟩ := advanceSlot_steps ok
  obtain ⟨_, cachedEq⟩ := processSlot_ok run.cachedOk
  have frame := frame_processSlot run.cachedOk
  have first : Kept config state run.cached := of_data (by rw [cachedEq]) frame.finalized frame.slot
  -- The epoch step keeps the invariant and the slot; the last step moves the slot on by one.
  obtain ⟨second, kept⟩ : Kept config run.cached run.epoched ∧ run.epoched.slot = state.slot := by
    obtain ⟨_, epochedOk⟩ | ⟨_, same⟩ := epochIfLast_cases run.epochedOk
    · obtain ⟨_, justifiedOk, later⟩ := processEpoch_frame epochedOk
      refine ⟨processEpoch (frame.invariant valid) epochedOk, ?_⟩
      rw [later.toFrame.slot, processJustificationAndFinalization_slot justifiedOk, frame.slot]
    · rw [same]
      exact ⟨refl _, frame.slot⟩
  exact first.trans (second.trans (of_data_le (t := run.result) rfl
    (UInt64.le_refl _) (by
      rw [UInt64.le_iff_toNat_le, getCurrentEpoch_toNat, getCurrentEpoch_toNat]
      exact Nat.div_le_div_right (by rw [kept, run.next_toNat]; omega))))

private theorem blockHeader {block : BeaconBlock preset fork}
    (ok : processBlockHeader state block = .ok after) : Kept config state after := by
  obtain ⟨_, _, rfl⟩ := processBlockHeader_eq ok
  exact of_data

private theorem randao {body : BeaconBlockBody preset fork}
    (ok : processRandao config checks state body = .ok after) : Kept config state after := by
  obtain ⟨_, rfl⟩ := processRandao_eq ok
  exact of_data

private theorem eth1Data {before : fork < .hegota} {body : BeaconBlockBody preset fork}
    (ok : processEth1Data before state body = .ok after) : Kept config state after := by
  obtain ⟨_, _, rest⟩ := processEth1Data_eq ok
  exact of_data (by rw [← rest]) (by rw [← rest]) (by rw [← rest])

/-- A block keeps the order, step by step of the block.

Each step that keeps the validators keeps the order, and so does each validator write. -/
private theorem processBlock {block : BeaconBlock preset fork}
    (ok : Consensus.processBlock config checks engine state block = .ok after) :
    Kept config state after := by
  have keep {a b : BeaconState preset fork} (frame : BlockFrame a b)
      (same : b.validators = a.validators) : Kept config a b :=
    of_data (congrArg (·.data) same) frame.finalized frame.slot
  obtain ⟨input, last, started, operated, -, synced⟩ := processBlock_operationsInput ok
  have head : Kept config state input :=
    OperationsInput.step_of (Kept config) refl (fun one two => one.trans two)
      (fun _ paid => processParentExecutionPayload_step_of (Kept config) refl
        (fun one two => one.trans two)
        keep processWithdrawalRequest processConsolidationRequest processVoluntaryExitRequest paid)
      blockHeader
      (fun _ executed => of_data (congrArg (·.data) (processBlockExecution_validators executed))
        (frame_processBlockExecution executed).finalized
        (frame_processBlockExecution executed).slot)
      randao (fun _ voted => eth1Data voted) started
  obtain ⟨_, _, _, proposersOk, slashingsOk, attestedOk, rest⟩ :=
    processOperations_folds_of (Kept config) refl (fun one two => one.trans two) processDeposit
      processVoluntaryExit processBlsToExecutionChange processExecutionRequests operated
  have tail : Kept config last after := by
    split at synced
    · obtain ⟨_, rfl⟩ := processSyncAggregate_eq synced
      exact of_data
    · cases synced
      exact refl _
  exact head.trans <| (foldlM (fun _ _ _ ok => processProposerSlashing ok) proposersOk).trans <|
    (foldlM (fun _ _ _ ok => processAttesterSlashing ok) slashingsOk).trans <|
    (foldlM (fun _ _ _ ok => of_data (congrArg (·.data) (processAttestation_registry ok).1)
      (frame_processAttestation ok).finalized (frame_processAttestation ok).slot)
      attestedOk).trans <| rest.trans tail

end Kept

/-- All the properties that the walk carries.

The delay needs the delays of the upgrade, unless the state is before Izar. -/
private def Holds (config : Config) (s : BeaconState preset fork) : Prop :=
  ExitGap config s ∧ OrderW config s ∧
    (config.UpgradeDelayFits ∨ fork < .izar → ExitDelay config s) ∧
    Eligible s ∧ ExitUpper config s ∧ Activated config s ∧ ForkReached config s

private theorem Holds.keep {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (kept : Kept config s t) (holds : Holds config s) (le : f ≤ g) : Holds config t :=
  have ctx : Ctx config g s := fun _ => ⟨holds.1, holds.2.2.2.2.2.1⟩
  ⟨kept.gap (fun _ => holds.2.2.2.2.2.1) holds.1, kept.order ctx holds.2.1,
    fun fits => kept.delay
      (fun _ pq => fits.resolve_right (Nat.not_lt_of_le pq)) ctx
      (holds.2.2.1 (fits.imp id (Nat.lt_of_le_of_lt le))),
    kept.eligible holds.2.2.2.2.2.2 holds.2.2.2.1,
    kept.upper ctx holds.2.2.2.2.1,
    kept.activated holds.1 holds.2.2.2.2.2.1, kept.reached holds.2.2.2.2.2.2⟩

/-- A bound that holds unless an exception holds, for each assigned exit. -/
private theorem or_of_imp {p q r : Prop} (held : p → q ∨ r) : (p → q) ∨ r := by
  by_cases exception : r
  · exact .inr exception
  · exact .inl fun hp => (held hp).resolve_right exception

private theorem imp_of_or {p q r : Prop} (held : (p → q) ∨ r) : p → q ∨ r :=
  fun hp => held.imp (· hp) id

private theorem genesis {g : ForkedBeaconState preset}
    (genesis : Genesis (config := config) (checks := checks) g) :
    Holds config g.state := by
  obtain ⟨hash, time, deposits, phase0, ok⟩ := genesis
  obtain ⟨genesisTime, root, deposited, activated, finalRoot, depositedOk, activatedOk,
    equal⟩ := initializeBeaconStateFromEth1_ok ok
  have first := Kept.foldlM (config := config) (fun _ _ _ ok => Kept.genesisDeposit ok) depositedOk
  have second := Kept.foldlM (config := config)
    (fun _ _ _ ok => Kept.activateAtGenesis (by rw [phase0]; decide) ok)
    activatedOk
  have both := first.trans second
  rw [equal]
  -- The empty state before the deposits has no validator, and genesis is before Izar.
  have off : Fork.izar ≤ g.fork → False := fun pq => absurd (phase0 ▸ pq) (by decide)
  exact ⟨both.gap (fun pq => (off pq).elim)
      (by intro v member; simp [emptyGenesisState] at member),
    both.order (fun pq => (off pq).elim)
      (by intro v member; simp [emptyGenesisState] at member),
    fun _ => both.delay (fun early pq => absurd pq (Nat.not_le_of_lt early))
      (fun pq => (off pq).elim)
      (by intro v member; simp [emptyGenesisState] at member),
    both.eligible (fun pq => absurd (phase0 ▸ pq) (by decide))
      (by intro v member; simp [emptyGenesisState] at member),
    both.upper (fun pq => (off pq).elim)
      (by intro v member; simp [emptyGenesisState] at member),
    both.activated (by intro v member; simp [emptyGenesisState] at member)
      (by intro v member; simp [emptyGenesisState] at member),
    fun pq => absurd (phase0 ▸ pq) (by decide)⟩

private theorem chainStep {first last : ForkedBeaconState preset}
    (valid : Invariant first.state) (holds : Holds config first.state)
    (step : ChainStep config checks first last) : Holds config last.state := by
  cases step with
  | slot ok =>
    obtain ⟨advanced, slotOk, upgrades⟩ := bind_ok_iff.mp ok
    exact processUpgrades_induction_due
      (property := fun post => Holds config post.state)
      (fun {_ post} due before ok =>
        Holds.keep (Kept.upgradeNext due ok) before (Nat.le_of_lt post.2))
      (show Holds config (⟨first.fork, advanced⟩ : ForkedBeaconState preset).state from
        Holds.keep (Kept.advanceSlot valid slotOk) holds (Nat.le_refl _))
      upgrades
  | block engine signed validate ok =>
    obtain ⟨run, rfl⟩ := applySignedBlock_steps ok
    exact Holds.keep (Kept.processBlock run.processedOk) holds (Nat.le_refl _)

/-- Before Izar, every epoch stage keeps the order.

From Izar one stage alone does not.

From Izar the registry pass may activate a validator whose exit came at once.

Only the pins of a run bound that exit.

PQ-FORK.md describes the case in "An exit before entry is a named PQ exception". -/
theorem _root_.EthLib.Consensus.EpochStage.Edge.activationExitOrder {k : EpochStage}
    {s t : BeaconState preset fork} (before : fork < .izar)
    (edge : EpochStage.Edge config checks k s t)
    (holds : ∀ v ∈ s.validators.data,
      v.activationEpoch ≤ v.exitEpoch ∨ (.izar ≤ fork ∧ PqUnqueuedExit config v)) :
    ∀ v ∈ t.validators.data,
      v.activationEpoch ≤ v.exitEpoch ∨ (.izar ≤ fork ∧ PqUnqueuedExit config v) := by
  by_cases justification : k = .justification
  · subst justification
    intro v member
    exact holds v
      ((congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩)) ▸ member)
  · exact (Kept.edge justification edge).1 (fun pq => absurd pq (Nat.not_le_of_lt before)) holds

/-- Before Izar, an epoch stage preserves the withdrawal delay of every assigned exit.

From Izar one stage alone does not, for the reason of `EpochStage.Edge.activationExitOrder`. -/
theorem _root_.EthLib.Consensus.EpochStage.Edge.exit_withdrawable_delay {k : EpochStage}
    {s t : BeaconState preset fork} (early : fork < .izar)
    (edge : EpochStage.Edge config checks k s t)
    (holds : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat ∨ (.izar ≤ fork ∧ PqUnqueuedExit config v)) :
    ∀ (i : Nat) (v : Validator), t.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat ∨ (.izar ≤ fork ∧ PqUnqueuedExit config v) := by
  have before : ExitDelay config s := by
    intro v member
    obtain ⟨i, inside, equal⟩ := Array.mem_iff_getElem.mp member
    exact or_of_imp (holds i v (by simp [← equal, inside]))
  intro i v found
  refine imp_of_or ?_
  by_cases justification : k = .justification
  · subst justification
    exact before v ((congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun, fun _ => nofun⟩)) ▸
      Array.mem_of_getElem? found)
  · exact (Kept.edge justification edge).delay
      (fun early pq => absurd pq (Nat.not_le_of_lt early))
      (fun pq => absurd pq (Nat.not_le_of_lt early)) before v (Array.mem_of_getElem? found)

/-- Before Izar, a pending deposit keeps the order.

It credits a balance or adds a validator with no activation and no exit. -/
theorem applyPendingDeposit {deposit : PendingDeposit} (before : fork < .izar)
    (holds : ActivationExitOrder state)
    (ok : Consensus.applyPendingDeposit config checks state deposit = .ok after) :
    ActivationExitOrder after := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, ok⟩ | ⟨-, added, ok, registered⟩
  · exact holds
  · intro v member
    exact holds v (by rwa [increaseBalance_validators ok] at member)
  · intro v member
    -- Before Izar the deposit only adds the validator: exiting at once is a PQ step.
    have same : after.validators = added.validators := by
      rcases registered with rfl | ⟨_, _, _, pq, -⟩
      · rfl
      · exact absurd pq (Nat.not_le_of_lt before)
    rw [same, addValidatorToRegistry_validators_eq_push ok] at member
    rcases Array.mem_push.mp member with member | rfl
    · exact holds v member
    · exact UInt64.le_refl FAR_FUTURE_EPOCH

end ActivationExitOrder

/-- Every validator in a run from genesis activates no later than it exits.

Each one with an assigned exit can withdraw only the withdrawal delay after that exit.

PQ exits outside the exit queue are the exception. -/
private theorem Run.activationExitDelay {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ActivationExitOrder.Holds config last.state := by
  have valid := Genesis.invariant genesis
  induction run with
  | nil => exact ActivationExitOrder.genesis genesis
  | snoc pre step ih => exact ActivationExitOrder.chainStep (pre.invariant valid) ih step.chainStep

/-- Every validator in a run from genesis activates no later than it exits.

From Izar, a validator may instead have an exit that PQ assigned outside the exit queue. -/
theorem Run.activationExitOrder {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ v ∈ last.state.validators.data,
      v.activationEpoch ≤ v.exitEpoch ∨ (.izar ≤ last.fork ∧ PqUnqueuedExit config v) :=
  (run.activationExitDelay genesis).2.1

/-- From genesis, an assigned exit comes one epoch and the seed lookahead after the activation.

From Izar, the exit may instead be one that PQ assigned outside the exit queue. -/
theorem Run.exit_activation_gap {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.activationEpoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ v.exitEpoch.toNat ∨
          (.izar ≤ last.fork ∧ PqUnqueuedExit config v) := by
  intro i v found
  exact ActivationExitOrder.imp_of_or
    ((run.activationExitDelay genesis).1 v (Array.mem_of_getElem? found))

/-- Each assigned exit reached from genesis waits the withdrawal delay.

From Izar, the exit may instead be one that PQ assigned outside the exit queue. -/
theorem Run.exit_withdrawable_delay {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first)
    (fits : config.UpgradeDelayFits) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat ∨ (.izar ≤ last.fork ∧ PqUnqueuedExit config v) := by
  intro i v found
  exact ActivationExitOrder.imp_of_or
    ((run.activationExitDelay genesis).2.2.1 (.inl fits) v (Array.mem_of_getElem? found))

/-- From genesis, a validator that is not slashed has the withdrawal delay exactly after its exit.

Before its exit is assigned it has no withdrawable epoch either.

From Izar, the exit may instead be one that PQ assigned outside the exit queue. -/
theorem Run.withdrawable_eq_exit_delay {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first)
    (fits : config.UpgradeDelayFits) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v → v.slashed = false →
      (v.exitEpoch = FAR_FUTURE_EPOCH ∧ v.withdrawableEpoch = FAR_FUTURE_EPOCH) ∨
        v.withdrawableEpoch.toNat =
          v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∨
        (.izar ≤ last.fork ∧ PqUnqueuedExit config v) := by
  intro i v found unslashed
  have held := run.activationExitDelay genesis
  have member := Array.mem_of_getElem? found
  by_cases exited : v.exitEpoch = FAR_FUTURE_EPOCH
  · exact .inl ⟨exited, (held.2.2.2.2.1 v member).1 exited⟩
  · rcases (held.2.2.2.2.1 v member).2 unslashed exited with upper | ⟨unq, -⟩
    · rcases held.2.2.1 (.inl fits) v member with lower | unq
      · exact .inr (.inl (by have := lower exited; omega))
      · exact .inr (.inr unq)
    · exact .inr (.inr unq)

-- The Izar rewrite lowers an exit outside the queue and caps its withdrawable epoch there.
--
-- The refund record of a legacy deposit exits at once and waits the usual delay.
-- Every later step keeps an assigned exit and, unless it slashes, the withdrawable epoch.
/-- **From genesis, an unslashed validator withdraws by the delay after its exit, or by the cap.**

The cap is `UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY` after the Izar fork epoch.

It applies only from Izar, to an exit outside the exit queue (`PqUnqueuedExit`). -/
theorem Run.withdrawable_le_of_exit {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v → v.slashed = false →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.withdrawableEpoch.toNat ≤
            v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∨
          (.izar ≤ last.fork ∧ PqUnqueuedExit config v ∧
            v.withdrawableEpoch.toNat ≤ config.IZAR_FORK_EPOCH.toNat +
              config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) := by
  intro i v found unslashed exited
  exact (((run.activationExitDelay genesis).2.2.2.2.1 v (Array.mem_of_getElem? found)).2
    unslashed exited).imp id fun ⟨⟨izar, unqueued⟩, capped⟩ => ⟨izar, unqueued, capped⟩

/-- From Izar, the current epoch of a state reached from genesis has reached the Izar fork epoch. -/
theorem Run.izarForkEpoch_le {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    .izar ≤ last.fork → config.IZAR_FORK_EPOCH ≤ getCurrentEpoch last.state :=
  (run.activationExitDelay genesis).2.2.2.2.2.2

/-- From genesis, an unslashed exit not at the Izar fork epoch waits exactly the withdrawal delay.

An exit outside the queue is at the Izar fork epoch, or comes before the validator entered.

An exit before an activation that has not been assigned is pinned to one of those two cases. -/
theorem Run.withdrawable_eq_exit_delay_of_ne_fork {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first)
    (fits : config.UpgradeDelayFits) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v → v.slashed = false →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.exitEpoch ≠ config.IZAR_FORK_EPOCH →
        v.withdrawableEpoch.toNat =
          v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  intro i v found unslashed exited off
  rcases run.withdrawable_eq_exit_delay genesis fits i v found unslashed with
    ⟨far, -⟩ | equal | ⟨pq, unq⟩
  · exact absurd far exited
  · exact equal
  · rcases unq with unset | atFork | entry
    · -- An assigned exit is before an unassigned activation, so its pin applies.
      have early : v.exitEpoch < v.activationEpoch := by
        rw [unset]
        refine UInt64.lt_iff_toNat_lt.mpr ?_
        have bounded := v.exitEpoch.toNat_lt
        have notFar : v.exitEpoch.toNat ≠ 2 ^ 64 - 1 := fun same =>
          exited (UInt64.toNat_inj.mp (by rw [same]; rfl))
        change v.exitEpoch.toNat < 2 ^ 64 - 1
        omega
      obtain ⟨-, atFork | entry⟩ :=
        ((run.activationExitDelay genesis).2.2.2.2.2.1 v (Array.mem_of_getElem? found)).2 pq
          exited early
      · exact absurd atFork off
      · exact entry.2.2.1 unslashed
    · exact absurd atFork off
    · exact entry.2.2.1 unslashed

/-- From PQ, the current epoch of a state reached from genesis has reached the PQ fork epoch.

The upgrade to PQ is due only at that epoch, and no step moves the epoch back. -/
theorem Run.pqForkEpoch_le {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    .pq ≤ last.fork → config.PQ_FORK_EPOCH ≤ getCurrentEpoch last.state := by
  induction run with
  | nil =>
    intro late
    rw [genesis.phase0] at late
    exact absurd late (by decide)
  | @snoc middle last pre step ih =>
    intro late
    by_cases earlier : .pq ≤ middle.fork
    · exact UInt64.le_trans (ih earlier) step.chainStep.currentEpoch_le
    cases step with
    | block => exact absurd late earlier
    | slot ok =>
      obtain ⟨advanced, -, upgrades⟩ := bind_ok_iff.mp ok
      refine processUpgrades_induction_due (forked := ⟨middle.fork, advanced⟩)
        (property := fun u => .pq ≤ u.fork → config.PQ_FORK_EPOCH ≤ getCurrentEpoch u.state)
        (fun {pre post} due held stepOk reached => ?_) (fun pq => absurd pq earlier) upgrades late
      by_cases before : .pq ≤ pre.fork
      · exact absurd (fork_lt_pq_of_upgradeNext stepOk) (Nat.not_lt_of_le before)
      obtain ⟨state, -, rfl, -, -⟩ := upgradeNext_toPq stepOk reached
      have epoch := upgradeDue_pq_epoch due
      have slot := (upgradeFrame_upgradeNext stepOk).slot
      rw [show getCurrentEpoch post.val.state = getCurrentEpoch state by
        simp only [getCurrentEpoch, slot], epoch]
      exact UInt64.le_refl _

/-- From PQ, a state reached from genesis shows that the Izar fork epoch is at most the PQ one.

The upgrade to PQ is due only at the PQ fork epoch, and it starts from an Izar state.

An Izar state is at the Izar fork epoch or later. -/
theorem Run.izarForkEpoch_le_pq {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    .pq ≤ last.fork → config.IZAR_FORK_EPOCH ≤ config.PQ_FORK_EPOCH := by
  induction run with
  | nil =>
    intro late
    rw [genesis.phase0] at late
    exact absurd late (by decide)
  | @snoc middle last pre step ih =>
    intro late
    by_cases earlier : .pq ≤ middle.fork
    · exact ih earlier
    have stepLe := step.chainStep.currentEpoch_le
    cases step with
    | block => exact absurd late earlier
    | slot ok =>
      obtain ⟨advanced, -, upgrades⟩ := bind_ok_iff.mp ok
      -- The slot keeps its epoch through the upgrades, and it is at least the epoch of `middle`.
      have lastSlot : last.state.slot = advanced.slot := processUpgrades_slot upgrades
      have start : middle.fork = .izar → config.IZAR_FORK_EPOCH ≤ getCurrentEpoch advanced :=
        fun izar => by
          have reached := pre.izarForkEpoch_le genesis (by rw [izar]; decide)
          have same : getCurrentEpoch advanced = getCurrentEpoch last.state := by
            simp only [getCurrentEpoch, lastSlot]
          rw [same]
          exact UInt64.le_trans reached stepLe
      refine (processUpgrades_induction_due (forked := ⟨middle.fork, advanced⟩)
        (property := fun u => (u.fork = .izar → config.IZAR_FORK_EPOCH ≤ getCurrentEpoch u.state) ∧
          (.pq ≤ u.fork → config.IZAR_FORK_EPOCH ≤ config.PQ_FORK_EPOCH))
        (fun {pre post} due held stepOk => ?_) ⟨start, fun pq => absurd pq earlier⟩ upgrades).2 late
      have slot := (upgradeFrame_upgradeNext stepOk).slot
      have epochEq : getCurrentEpoch post.val.state = getCurrentEpoch pre.state := by
        simp only [getCurrentEpoch, slot]
      refine ⟨fun izar => ?_, fun reached => ?_⟩
      · by_cases started : .izar ≤ pre.fork
        · have later := Nat.lt_of_le_of_lt started post.property
          rw [izar] at later
          exact absurd later (Nat.lt_irrefl _)
        obtain ⟨state, -, rfl, -, -⟩ := upgradeNext_toIzar stepOk izar
        rw [epochEq, upgradeDue_izar_epoch due]
        exact UInt64.le_refl _
      · by_cases before : .pq ≤ pre.fork
        · exact absurd (fork_lt_pq_of_upgradeNext stepOk) (Nat.not_lt_of_le before)
        obtain ⟨state, -, rfl, -, -⟩ := upgradeNext_toPq stepOk reached
        rw [← upgradeDue_pq_epoch due]
        exact held.1 rfl

/-- With the Izar and PQ fork epochs equal, the upgrades of a slot end outside Izar.

The slot must start outside Izar, or at an Izar state whose upgrade to PQ is due.

A slot that reaches Izar reaches it at the PQ fork epoch, so the upgrade to PQ is due there too. -/
theorem processUpgrades_fork_ne_izar (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    {forked after : ForkedBeaconState preset}
    (start : forked.fork = .izar → upgradeDue config forked = true)
    (computed : processUpgrades config checks forked = .ok after) : after.fork ≠ .izar := by
  fun_induction processUpgrades config checks forked generalizing after with
  | case1 forked due more =>
    obtain ⟨next, nextOk, rest⟩ := bind_ok_iff.mp computed
    refine more next (fun izar => ?_) rest
    -- The upgrade to Izar keeps the slot, which is at the Izar fork epoch, so the PQ one.
    obtain ⟨heze, upgraded, rfl, reached, upgradeOk⟩ := upgradeNext_toIzar nextOk izar
    rw [reached]
    have slot := upgradeToIzar_slot upgradeOk
    simp only [upgradeDue, Config.nextFork, Option.any_some, Bool.and_eq_true, beq_iff_eq]
      at due ⊢
    rw [slot, ← schedule]
    exact due
  | case2 forked notDue =>
    cases computed
    exact fun izar => notDue (start izar)

/-- **With the Izar and PQ fork epochs equal, no state of a run from genesis is at Izar.**

The slot that reaches Izar reaches PQ too. -/
theorem Run.fork_ne_izar (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    {g x : ForkedBeaconState preset} (genesis : Genesis (config := config) (checks := checks) g)
    (run : Run config checks g x) : x.fork ≠ .izar := by
  induction run with
  | nil =>
    rw [genesis.phase0]
    decide
  | snoc _ step before =>
    cases step with
    | slot computed =>
      obtain ⟨advanced, -, upgraded⟩ := bind_ok_iff.mp computed
      exact processUpgrades_fork_ne_izar (forked := ⟨_, advanced⟩) schedule
        (fun izar => absurd izar before) upgraded
    | block => exact before

/-- Take the Izar and PQ fork epochs equal.

Then a state of a run from genesis at Izar or later is at PQ or later. -/
theorem Run.pq_le_of_izar_le (schedule : config.IZAR_FORK_EPOCH = config.PQ_FORK_EPOCH)
    {g x : ForkedBeaconState preset} (genesis : Genesis (config := config) (checks := checks) g)
    (run : Run config checks g x) (izar : .izar ≤ x.fork) : .pq ≤ x.fork := by
  have outside := run.fork_ne_izar schedule genesis
  revert izar outside
  generalize x.fork = f
  cases f <;> decide

/-- From genesis, every validator exits no later than it can withdraw. -/
theorem Run.exitWithdrawableOrder {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ v ∈ last.state.validators.data, v.exitEpoch ≤ v.withdrawableEpoch :=
  (run.invariant genesis.invariant).exitsOrdered

/-- From genesis, a validator with no assigned exit has no withdrawable epoch, at every fork. -/
theorem Run.withdrawable_far_of_exit_far {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ v ∈ last.state.validators.data, v.exitEpoch = FAR_FUTURE_EPOCH →
      v.withdrawableEpoch = FAR_FUTURE_EPOCH :=
  fun v member => ((run.activationExitDelay genesis).2.2.2.2.1 v member).1

/-- From genesis, a validator with an assigned exit has reached its activation epoch.

From Izar, the exit may instead be one that PQ assigned outside the exit queue. -/
theorem Run.exit_activated {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.activationEpoch ≤ getCurrentEpoch last.state ∨
          (.izar ≤ last.fork ∧ PqUnqueuedExit config v) := by
  intro i v found
  exact ActivationExitOrder.imp_of_or
    ((run.activationExitDelay genesis).2.2.2.2.2.1 v (Array.mem_of_getElem? found)).1

/-- From genesis, a validator with an assigned activation was eligible by the finalized epoch.

This holds at every fork. -/
theorem Run.eligibility_le_finalized {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH →
        v.activationEligibilityEpoch ≤ last.state.finalizedCheckpoint.epoch := by
  intro i v found
  exact (run.activationExitDelay genesis).2.2.2.1 v (Array.mem_of_getElem? found)

/-- **From genesis, a validator that exits after an epoch withdraws more than the delay after it.**

The epoch is at or after the Izar fork epoch once the state is at Izar.

Then the validator's withdrawable epoch waits the delay after its exit, so after the epoch.

Of the exits outside the queue, one at the Izar fork epoch is not after the epoch.

One before entry still waits the delay (`ExitBeforeEntry`).

So does a validator with no activation, such as a legacy deposit's refund record.

Its exit comes before its activation, so the exit is the Izar fork epoch or comes before entry.

Without an assigned exit the withdrawable epoch is `FAR_FUTURE_EPOCH`. -/
theorem Run.withdrawable_gt_of_exit_after {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first)
    (fits : config.UpgradeDelayFits) {epoch : Epoch}
    (late : .izar ≤ last.fork → config.IZAR_FORK_EPOCH ≤ epoch)
    (i : Nat) (v : Validator) (found : last.state.validators.data[i]? = some v)
    (before : epoch < v.exitEpoch) :
    epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < v.withdrawableEpoch.toNat ∨
      v.withdrawableEpoch = FAR_FUTURE_EPOCH := by
  by_cases far : v.exitEpoch = FAR_FUTURE_EPOCH
  · exact .inr (run.withdrawable_far_of_exit_far genesis v (Array.mem_of_getElem? found) far)
  have exitAfter := UInt64.lt_iff_toNat_lt.mp before
  -- An exit before entry waits the delay.
  have ofEntry : ExitBeforeEntry config v →
      epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat <
        v.withdrawableEpoch.toNat := by
    intro entry
    obtain ⟨-, -, unslashedEq, slashedLe⟩ := entry
    cases slashed : v.slashed
    · have := unslashedEq slashed
      omega
    · have := slashedLe slashed
      omega
  -- An exit at the Izar fork epoch is not after the epoch.
  have atForkFalse : ∀ izar : .izar ≤ last.fork, v.exitEpoch = config.IZAR_FORK_EPOCH → False := by
    intro izar atFork
    rw [atFork] at before
    exact absurd (UInt64.lt_of_lt_of_le before (late izar)) (UInt64.lt_irrefl _)
  rcases run.exit_withdrawable_delay genesis fits i v found far with delayed | ⟨pq, unq⟩
  · exact .inl (by omega)
  · refine .inl ?_
    rcases unq with unset | atFork | entry
    · -- No activation: the exit comes before it, so it is at the Izar fork epoch or before entry.
      have early : v.exitEpoch < v.activationEpoch := by
        rw [unset]
        refine UInt64.lt_iff_toNat_lt.mpr ?_
        have bounded := v.exitEpoch.toNat_lt
        have notFar : v.exitEpoch.toNat ≠ 2 ^ 64 - 1 := fun same =>
          far (UInt64.toNat_inj.mp (by rw [same]; rfl))
        change v.exitEpoch.toNat < 2 ^ 64 - 1
        omega
      obtain ⟨-, atFork | entry⟩ :=
        ((run.activationExitDelay genesis).2.2.2.2.2.1 v (Array.mem_of_getElem? found)).2 pq
          far early
      · exact (atForkFalse pq atFork).elim
      · exact ofEntry entry
    · exact (atForkFalse pq atFork).elim
    · exact ofEntry entry

/-- **From genesis, a validator active at an epoch withdraws more than the delay after it.**

It is `Run.withdrawable_gt_of_exit_after`, since an active validator exits after the epoch. -/
theorem Run.withdrawable_gt_of_active {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first)
    (fits : config.UpgradeDelayFits) {epoch : Epoch}
    (late : .izar ≤ last.fork → config.IZAR_FORK_EPOCH ≤ epoch)
    (i : Nat) (v : Validator) (found : last.state.validators.data[i]? = some v)
    (active : isActiveValidator v epoch = true) :
    epoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat < v.withdrawableEpoch.toNat ∨
      v.withdrawableEpoch = FAR_FUTURE_EPOCH := by
  simp only [isActiveValidator, Bool.and_eq_true, decide_eq_true_eq] at active
  obtain ⟨entered, before⟩ := active
  exact run.withdrawable_gt_of_exit_after genesis fits late i v found before

/-- Before Izar, each assigned exit reached from genesis waits the withdrawal delay.

The delays of the upgrade to PQ are not needed before Izar. -/
theorem Run.exit_withdrawable_delay_of_lt_pq {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first)
    (beforePq : last.fork < .izar) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat := by
  intro i v found
  exact ((run.activationExitDelay genesis).2.2.1 (.inr beforePq) v
    (Array.mem_of_getElem? found)).resolve_right (ActivationExitOrder.noUnq beforePq)

/-- Before Izar an unslashed validator from genesis has the withdrawal delay exactly after its exit.

Before its exit is assigned it has no withdrawable epoch either. -/
theorem Run.withdrawable_eq_exit_delay_of_lt_pq {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first)
    (beforePq : last.fork < .izar) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v → v.slashed = false →
      (v.exitEpoch = FAR_FUTURE_EPOCH ∧ v.withdrawableEpoch = FAR_FUTURE_EPOCH) ∨
        v.withdrawableEpoch.toNat =
          v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  intro i v found unslashed
  have upper := (run.activationExitDelay genesis).2.2.2.2.1 v (Array.mem_of_getElem? found)
  by_cases exited : v.exitEpoch = FAR_FUTURE_EPOCH
  · exact .inl ⟨exited, upper.1 exited⟩
  · have above := (upper.2 unslashed exited).resolve_right fun capped =>
      ActivationExitOrder.noUnq beforePq capped.1
    have below := run.exit_withdrawable_delay_of_lt_pq genesis beforePq i v found exited
    exact .inr (by omega)

end EthLib.Consensus
