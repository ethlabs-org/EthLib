module

public import EthLib.Consensus.Proofs.Transition.Committees
import EthLib.Consensus.Proofs.Transition.ChainRoots
public import EthLib.Consensus.Proofs.Transition.Genesis
public import EthLib.Consensus.Proofs.Transition.PqUnqueuedExit
public import EthLib.Consensus.Proofs.Transition.RegistryLifecycle
import EthLib.Consensus.Proofs.Transition.EpochPending
import EthLib.Consensus.Proofs.Transition.PqDeposits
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

/-- From PQ, a validator whose exit PQ assigned outside the exit queue. -/
private abbrev Unq (config : Config) (f : Base.Fork) (v : Validator) : Prop :=
  .pq ≤ f ∧ PqUnqueuedExit config v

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

/-- A validator has no withdrawable epoch before its exit is assigned.

After that, if it is not slashed, it can withdraw at most the withdrawal delay after its exit.

The PQ exits outside the queue are the exception. -/
private def Upper (config : Config) (f : Base.Fork) (v : Validator) : Prop :=
  (v.exitEpoch = FAR_FUTURE_EPOCH → v.withdrawableEpoch = FAR_FUTURE_EPOCH) ∧
    (v.slashed = false → v.exitEpoch ≠ FAR_FUTURE_EPOCH →
      v.withdrawableEpoch.toNat ≤
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∨ Unq config f v)

/-- Every validator has no withdrawable epoch before its exit is assigned.

After that, every validator that is not slashed meets the delay bound, up to the PQ exits. -/
private def ExitUpper (config : Config) (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, Upper config fork v

/-- An assigned exit comes from a validator whose activation epoch the epoch has reached. -/
private def Reached (epoch : Epoch) (v : Validator) : Prop :=
  v.exitEpoch ≠ FAR_FUTURE_EPOCH → v.activationEpoch ≤ epoch

/-- Every validator with an assigned exit has reached its activation epoch, up to the PQ exits. -/
private def Activated (config : Config) (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data, Reached (getCurrentEpoch s) v ∨ Unq config fork v

/-- A validator with an assigned activation was eligible by an epoch.

From PQ its eligibility may instead come with its activation already scheduled.

Then an unassigned eligibility comes only with an activation that the epoch has reached. -/
private def Elig (f : Base.Fork) (bound epoch : Epoch) (v : Validator) : Prop :=
  (v.activationEpoch ≠ FAR_FUTURE_EPOCH → v.activationEligibilityEpoch ≤ bound) ∨
    (.pq ≤ f ∧ PqScheduled preset v ∧
      (v.activationEligibilityEpoch = FAR_FUTURE_EPOCH → v.activationEpoch ≤ epoch))

/-- Every validator with an assigned activation was eligible by the finalized epoch, up to PQ. -/
private def Eligible (s : BeaconState preset fork) : Prop :=
  ∀ v ∈ s.validators.data,
    Elig (preset := preset) fork s.finalizedCheckpoint.epoch (getCurrentEpoch s) v

/-- From PQ, the current epoch has reached the PQ fork epoch. -/
private def ForkReached (config : Config) (s : BeaconState preset fork) : Prop :=
  .pq ≤ fork → config.PQ_FORK_EPOCH ≤ getCurrentEpoch s

/-- A write of one validator keeps its eligibility below the bound, if it was below it. -/
private abbrev EligibleStep (bound epoch : Epoch) (old v : Validator) : Prop :=
  Elig (preset := preset) fork bound epoch old → Elig (preset := preset) fork bound epoch v

/-- A step after which the properties hold.

Each holds after it whenever it held before, and the step never lowers the finalized epoch.

Some fields need more: the gap, the PQ fork epoch reached, or the delays of PQ before the end.
-/
private structure Kept (config : Config) {f g : Fork} (s : BeaconState preset f)
    (t : BeaconState preset g) : Prop where
  order : OrderW config s → OrderW config t
  delay : config.UpgradeDelayFits ∨ g < .pq → ExitDelay config s → ExitDelay config t
  gap : ExitGap config s → ExitGap config t
  fin : s.finalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch
  reached : ForkReached config s → ForkReached config t
  eligible : ForkReached config s → Eligible s → Eligible t
  upper : ExitUpper config s → ExitUpper config t
  activated : ExitGap config s → Activated config s → Activated config t

/-- A weak property is kept when the plain one is, and the PQ exception carries over. -/
private theorem keepW {P : Validator → Prop} {f : Base.Fork} {old v : Validator}
    (plain : P old → P v) (unq : Unq config f old → Unq config f v) :
    P old ∨ Unq config f old → P v ∨ Unq config f v :=
  Or.imp plain unq

/-- Before PQ no exit is assigned outside the queue. -/
private theorem noUnq {f : Base.Fork} {v : Validator} (early : f < .pq) : ¬ Unq config f v :=
  fun ⟨pq, _⟩ => absurd pq (Nat.not_le_of_lt early)

/-- An epoch that a checked increment returns is after the epoch. -/
private theorem lt_of_next {e next : Epoch}
    (ok : liftAccessor (liftArith (addChecked e 1)) = (.ok next : Except TransitionError Epoch)) :
    e < next := by
  have lifted := liftAccessor_ok.mp ok
  simp only [liftArith, mapError_ok_iff] at lifted
  have sum := (Uint64.addChecked_ok_iff.mp lifted).2
  rw [UInt64.lt_iff_toNat_lt, sum, UInt64.toNat_one]
  omega

private theorem eligibleStep_queue {bound epoch : Epoch} {old : Validator} (next : Epoch)
    (queued : old.activationEligibilityEpoch = FAR_FUTURE_EPOCH) (later : epoch < next) :
    EligibleStep (preset := preset) (fork := fork) bound epoch old
      { old with activationEligibilityEpoch := next } := by
  rintro (held | ⟨pq, -, reached⟩)
  · refine .inl fun assigned => ?_
    have below := held assigned
    rw [queued] at below
    exact UInt64.le_trans (far_max next) below
  · -- A scheduled activation with no eligibility is reached, so the new eligibility follows it.
    have le := reached queued
    exact .inr ⟨pq, .inl (UInt64.lt_of_le_of_lt le later), fun _ => le⟩

private theorem addValidator_keeps {pubkey : BLSPubkey} {withdrawalCredentials : Bytes32}
    {amount : Gwei}
    (ok : addValidatorToRegistry state pubkey withdrawalCredentials amount = .ok after) :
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
  ⟨id, fun _ => id, id, UInt64.le_refl _, id, fun _ => id, id, fun _ h => h⟩

private theorem trans {f g h : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    {u : BeaconState preset h} (one : Kept config s t) (two : Kept config t u)
    (le : g ≤ h := by first | exact Nat.le_refl _ | decide) :
    Kept config s u := ⟨two.1 ∘ one.1,
      fun fits => two.2 fits ∘ one.2 (fits.imp id (Nat.lt_of_le_of_lt le)), two.3 ∘ one.3,
      UInt64.le_trans one.fin two.fin, two.reached ∘ one.reached,
      fun r e => two.eligible (one.reached r) (one.eligible r e), two.upper ∘ one.upper,
      fun g h => two.activated (one.gap g) (one.activated g h)⟩

/-- The PQ exception at one fork holds at a later fork. -/
private theorem unq_mono {f g : Fork} {v : Validator} (le : f ≤ g) :
    Unq config f v → Unq config g v :=
  fun ⟨pq, unqueued⟩ => ⟨Nat.le_trans pq le, unqueued⟩

private theorem of_data_le {g : Fork} {t : BeaconState preset g}
    (same : t.validators.data = state.validators.data)
    (finalized : state.finalizedCheckpoint.epoch ≤ t.finalizedCheckpoint.epoch)
    (epoch : getCurrentEpoch state ≤ getCurrentEpoch t)
    (forkLe : fork ≤ g := by first | exact Nat.le_refl _ | (dsimp only; decide))
    (reach : .pq ≤ g → .pq ≤ fork := by
      first | exact id | (intro pq; dsimp only at pq; exact absurd pq (by decide))) :
    Kept config state t :=
  ⟨fun h v member => (h v (same ▸ member)).imp id (unq_mono forkLe),
    fun _ h v member => (h v (same ▸ member)).imp id (unq_mono forkLe),
    fun h v member => (h v (same ▸ member)).imp id (unq_mono forkLe), finalized,
    fun r pq => UInt64.le_trans (r (reach pq)) epoch,
    fun _ h v member => (h v (same ▸ member)).imp
      (fun held assigned => UInt64.le_trans (held assigned) finalized)
      (fun ⟨pq, scheduled, reached⟩ => ⟨Nat.le_trans pq forkLe, scheduled,
        fun far => UInt64.le_trans (reached far) epoch⟩),
    fun h v member => ⟨(h v (same ▸ member)).1,
      fun unslashed assigned => ((h v (same ▸ member)).2 unslashed assigned).imp id
        (unq_mono forkLe)⟩,
    fun _ h v member => (h v (same ▸ member)).imp
      (fun held assigned => UInt64.le_trans (held assigned) epoch) (unq_mono forkLe)⟩

private theorem of_data {g : Fork} {t : BeaconState preset g}
    (same : t.validators.data = state.validators.data := by rfl)
    (finalized : t.finalizedCheckpoint = state.finalizedCheckpoint := by rfl)
    (slot : t.slot = state.slot := by rfl)
    (forkLe : fork ≤ g := by first | exact Nat.le_refl _ | (dsimp only; decide))
    (reach : .pq ≤ g → .pq ≤ fork := by
      first | exact id | (intro pq; dsimp only at pq; exact absurd pq (by decide))) :
    Kept config state t :=
  of_data_le same (by rw [finalized]; exact UInt64.le_refl _)
    (by simp only [getCurrentEpoch, slot]; exact UInt64.le_refl _) forkLe reach

private theorem foldlM {α ε : Type} {step : BeaconState preset fork → α → Except ε _}
    (keeps : ∀ s a t, step s a = .ok t → Kept config s t) {xs : List α}
    (ok : xs.foldlM step state = .ok after) : Kept config state after :=
  foldlM_ok_rel (Kept config) refl trans keeps ok

/-- A write of one validator, whose new value keeps each property of the old one. -/
private theorem setValidatorAt {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old)
    (set : state.setValidatorAt i v = .ok after)
    (keeps : Ord config fork old → Ord config fork v)
    (delays : Delayed config old ∨ Unq config fork old → Delayed config v ∨ Unq config fork v)
    (gaps : Gap preset old ∨ Unq config fork old → Gap preset v ∨ Unq config fork v)
    (eligibles : EligibleStep (preset := preset) (fork := fork) state.finalizedCheckpoint.epoch
      (getCurrentEpoch state) old v)
    (uppers : Upper config fork old → Upper config fork v := by exact id)
    (reaches : Gap preset old ∨ Unq config fork old →
      Reached (getCurrentEpoch state) old ∨ Unq config fork old →
      Reached (getCurrentEpoch state) v ∨ Unq config fork v := by exact fun _ h => h) :
    Kept config state after := by
  obtain ⟨inside, rfl⟩ := setValidatorAt_ok set
  have oldEq : state.validators.data[i] = old := by simpa [getValidatorAt, inside] using found
  have mem := oldEq ▸ Array.getElem_mem inside
  refine ⟨fun h w member => ?_, fun _ h w member => ?_, fun h w member => ?_, UInt64.le_refl _,
    id, fun _ h w member => ?_, fun h w member => ?_, fun g h w member => ?_⟩ <;>
    simp only [BeaconState.putValidator, RootedForkList.data_set] at member <;>
    rcases Array.mem_or_eq_of_mem_set member with member | rfl
  · exact h w member
  · exact keeps (h old mem)
  · exact h w member
  · exact delays (h old mem)
  · exact h w member
  · exact gaps (h old mem)
  · exact h w member
  · exact eligibles (h old mem)
  · exact h w member
  · exact uppers (h old mem)
  · exact h w member
  · exact reaches (g old mem) (h old mem)

private theorem setValidator {i : ValidatorIndex} {old v : Validator}
    (found : getValidator state i = .ok old)
    (set : state.setValidator i v = .ok after)
    (keeps : Ord config fork old → Ord config fork v)
    (delays : Delayed config old ∨ Unq config fork old → Delayed config v ∨ Unq config fork v)
    (gaps : Gap preset old ∨ Unq config fork old → Gap preset v ∨ Unq config fork v)
    (eligibles : EligibleStep (preset := preset) (fork := fork) state.finalizedCheckpoint.epoch
      (getCurrentEpoch state) old v)
    (uppers : Upper config fork old → Upper config fork v := by exact id)
    (reaches : Gap preset old ∨ Unq config fork old →
      Reached (getCurrentEpoch state) old ∨ Unq config fork old →
      Reached (getCurrentEpoch state) v ∨ Unq config fork v := by exact fun _ h => h) :
    Kept config state after :=
  setValidatorAt (by rwa [← getValidator_eq_getValidatorAt])
    (by rwa [← setValidator_eq_setValidatorAt]) keeps delays gaps eligibles uppers reaches

/-- A write that keeps the activation, exit and withdrawable epochs and the slashing. -/
private theorem setValidatorAt_epochs {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old)
    (set : state.setValidatorAt i v = .ok after)
    (epochs : v.activationEpoch = old.activationEpoch ∧ v.exitEpoch = old.exitEpoch ∧
      v.withdrawableEpoch = old.withdrawableEpoch ∧ v.slashed = old.slashed)
    (eligibles : EligibleStep (preset := preset) (fork := fork) state.finalizedCheckpoint.epoch
      (getCurrentEpoch state) old v) :
    Kept config state after := by
  obtain ⟨a, e, w, s⟩ := epochs
  apply setValidatorAt found set _ _ _ eligibles _ (fun _ h => ?_) <;>
    simp only [Ord, Delayed, Gap, Upper, Reached, Unq, PqUnqueuedExit, a, e, w, s] at * <;>
    first | exact id | exact h

/-- A write that keeps every epoch and the slashing keeps each property. -/
private theorem setValidatorAt_same {i : Nat} {old v : Validator}
    (found : getValidatorAt state i = .ok old)
    (set : state.setValidatorAt i v = .ok after)
    (epochs : v.activationEpoch = old.activationEpoch ∧ v.exitEpoch = old.exitEpoch ∧
      v.withdrawableEpoch = old.withdrawableEpoch ∧ v.slashed = old.slashed ∧
      v.activationEligibilityEpoch = old.activationEligibilityEpoch) :
    Kept config state after := by
  obtain ⟨a, e, w, s, l⟩ := epochs
  apply setValidatorAt_epochs found set ⟨a, e, w, s⟩
  intro held
  simp only [Elig, PqScheduled, a, l] at held ⊢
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
      Elig (preset := preset) fork state.finalizedCheckpoint.epoch (getCurrentEpoch state) w)
    (up : ExitUpper config state → ∀ w, N w → Upper config fork w)
    (reach : ExitGap config state → Activated config state → ∀ w, N w →
      Reached (getCurrentEpoch state) w ∨ Unq config fork w) :
    Kept config state t := by
  have epochEq : getCurrentEpoch t = getCurrentEpoch state := by
    simp only [getCurrentEpoch, slot]
  refine ⟨fun h x member => ?_, fun _ h x member => ?_, fun h x member => ?_,
    by rw [finalized]; exact UInt64.le_refl _, fun r pq => epochEq ▸ r pq,
    fun r h x member => ?_, fun h x member => ?_, fun g h x member => ?_⟩ <;>
    rcases members x member with member | new
  · exact h x member
  · exact ord h x new
  · exact h x member
  · exact del h x new
  · exact h x member
  · exact gap h x new
  · rw [finalized, epochEq]; exact h x member
  · rw [finalized, epochEq]; exact elig r h x new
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
      Elig (preset := preset) fork state.finalizedCheckpoint.epoch (getCurrentEpoch state) w)
    (up : ExitUpper config state → Upper config fork w)
    (reach : ExitGap config state → Activated config state →
      Reached (getCurrentEpoch state) w ∨ Unq config fork w) :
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
  refine ⟨fun h w member => ?_, fun _ h w member => ?_, fun h w member => ?_,
    by rw [finalized]; exact UInt64.le_refl _, fun r pq => epochEq ▸ r pq,
    fun _ h w member => ?_, fun h w member => ?_, fun _ h w member => ?_⟩ <;>
    rw [added] at member <;> rcases Array.mem_push.mp member with member | rfl
  · exact h w member
  · exact .inl (by rw [pending]; exact far_max _)
  · exact h w member
  · exact .inl fun assigned => absurd pending assigned
  · exact h w member
  · exact .inl fun assigned => absurd pending assigned
  · rw [finalized, epochEq]; exact h w member
  · exact .inl fun assigned => absurd unassigned assigned
  · exact h w member
  · exact ⟨fun _ => unwithdrawable, fun _ assigned => absurd pending assigned⟩
  · rw [epochEq]; exact h w member
  · exact .inl fun assigned => absurd pending assigned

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
        -- The new exit starts from a validator that the epoch has reached.
        (fun _ _ => .inl fun _ => by
          subst equal
          simp only [getCurrentEpoch, (frame_exitQueue queue).slot]
          exact assigned)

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

private theorem slashValidator {i : ValidatorIndex} {v : Validator}
    {whistleblower : Option ValidatorIndex}
    (found : getValidator state i = .ok v)
    (assigned : v.activationEpoch ≤ getCurrentEpoch state)
    (ok : Consensus.slashValidator config state i whistleblower = .ok after) :
    Kept config state after := by
  obtain ⟨run, rfl⟩ := slashValidator_ok ok
  have first := (initiateValidatorExit found assigned run.exitedOk).trans
    (setValidator (config := config) run.validatorOk run.markedOk (fun h => h)
      (keepW (fun h assigned => by
      -- Slashing only raises the withdrawable epoch.
      refine Nat.le_trans (h assigned) (UInt64.le_iff_toNat_le.mp ?_)
      rw [UInt64.max_def]
      split
      · assumption
      · exact UInt64.le_refl _) id) (fun g => g) (fun held => held)
      (fun held => ⟨fun far => by
        -- An unassigned exit keeps the largest withdrawable epoch.
        rw [held.1 far, UInt64.max_def]
        split
        · exact UInt64.le_antisymm (far_max _) (by assumption)
        · rfl,
        -- The slashed validator is out of reach of the bound.
        fun unslashed => by simp at unslashed⟩))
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
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, ok⟩ | ⟨_, ok⟩
  · exact refl _
  · exact increaseBalance ok
  · exact append (addValidatorToRegistry_validators_eq_push ok) rfl rfl
      (addValidator_keeps ok).2 (addValidator_keeps ok).1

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
  obtain ⟨run, rfl⟩ := switchToCompoundingValidator_steps ok
  exact (setValidator (config := config) run.validatorOk run.switchedOk id id id
    (fun held => held)).trans (queueExcessActiveBalance run.queuedOk)

/-- From PQ, a full exit from the reserve assigns the exit outside the exit queue.

Its guard admits only a validator with no activation epoch. -/
private theorem initiateReserveExit {forkEpoch : Epoch} {index : ValidatorIndex}
    (pq : .pq ≤ fork)
    (ok : PqDeposits.initiateReserveExit forkEpoch state index = .ok (after, true)) :
    Kept config state after := by
  unfold PqDeposits.initiateReserveExit at ok
  obtain ⟨v, found, ok⟩ := bind_ok_iff.mp ok
  dsimp only at ok
  split at ok
  · rename_i guard
    simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at ok
    obtain ⟨_, _, _, set, rfl, _⟩ := ok
    have far := PqDeposits.activationEpoch_of_reserveExit guard
    have unq : ∀ {next : Epoch}, Unq config fork
        { v with exitEpoch := next, withdrawableEpoch := next } := ⟨pq, .inl far⟩
    exact setValidator found set (fun _ => .inr unq) (fun _ => .inr unq) (fun _ => .inr unq)
      (fun _ => .inl fun assigned => absurd far assigned)
      (fun _ => ⟨fun same => same, fun _ _ => .inr unq⟩) (fun _ _ => .inr unq)
  · simp [pure, Except.pure] at ok

/-- A withdrawal request keeps the state, exits from the reserve from PQ, or runs the rules. -/
private theorem withdrawalRequest_cases_atFork {s t : BeaconState preset fork}
    {electra : .pectra ≤ fork} {request : WithdrawalRequest}
    (ok : Consensus.processWithdrawalRequest config s electra request = .ok t) :
    t = s ∨ (.pq ≤ fork ∧
        ∃ i, PqDeposits.initiateReserveExit config.PQ_FORK_EPOCH s i = .ok (t, true)) ∨
      (∃ index validator, WithdrawalAccepted config s request index validator ∧
        Consensus.initiateValidatorExit config s index = .ok t) ∨
      ∃ index validator owed, WithdrawalAccepted config s request index validator ∧
        requestPartialWithdrawal config s electra index validator request.amount owed = .ok t := by
  have accepted {position : Fin s.validators.data.size} {index : ValidatorIndex}
      (located : findValidatorByPubkey s request.validatorPubkey = some position)
      (checked : liftAccessor (liftArith (ofNatChecked position.val)) = .ok index)
      (credentials : (hasExecutionWithdrawalCredential s.validators.data[position] &&
        credentialAddress s.validators.data[position].withdrawalCredentials ==
          request.sourceAddress) = true)
      (allowed : canRequest config s s.validators.data[position] = .ok true) :
      WithdrawalAccepted config s request index s.validators.data[position] := by
    have value := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp (liftAccessor_ok.mp checked))).2
    simp only [Bool.and_eq_true, beq_iff_eq] at credentials
    exact ⟨by simp [located, value], getElem?_toNat_of_ofNatChecked checked, credentials.1,
      credentials.2, allowed⟩
  -- Before PQ the cases are those of the request rules.
  by_cases before : fork < .pq
  · rcases withdrawalRequest_cases before ok with rfl | exit | withdrawal
    · exact .inl rfl
    · exact .inr (.inr (.inl exit))
    · exact .inr (.inr (.inr withdrawal))
  have pq : .pq ≤ fork := Nat.le_of_not_lt before
  unfold Consensus.processWithdrawalRequest at ok
  simp only [pq, decide_true, Bool.true_and, bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals try first
    | (cases ok; exact .inl rfl)
    | (cases ok; done)
  -- From PQ, a full exit request of a reserve validator exits it at once.
  · cases ok
    rename_i ran exited
    exact .inr (.inl ⟨pq, _, (liftAccessor_ok.mp ran).trans
      (congrArg Except.ok (Prod.ext rfl exited))⟩)
  all_goals
    subst_vars
    have acceptedHere := accepted ‹findValidatorByPubkey _ _ = some _›
      ‹liftAccessor (liftArith (ofNatChecked _)) = _›
      (by assumption) (by assumption)
    first
      | guard_hyp ok : liftAccessor (Consensus.initiateValidatorExit _ _ _) = _
        exact .inr (.inr (.inl ⟨_, _, acceptedHere, liftAccessor_ok.mp ok⟩))
      | exact .inr (.inr (.inr ⟨_, _, _, acceptedHere, ok⟩))

/-- A request that may exit its validator was activated by the current epoch, at every fork.

It has been active for `SHARD_COMMITTEE_PERIOD` epochs, with no overflow. -/
private theorem activationLe_of_canRequest {v : Validator}
    (allowed : canRequest config state v = .ok true) : v.activationEpoch ≤ getCurrentEpoch state := by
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
  rcases withdrawalRequest_cases_atFork ok with rfl | ⟨pq, _, reserve⟩ |
    ⟨_, _, accepted, exited⟩ | ⟨_, _, _, requested, withdrawn⟩
  · exact refl _
  · exact initiateReserveExit pq reserve
  · exact initiateValidatorExit (config := config) (getValidator_eq_ok_iff.mpr accepted.found)
      (activationLe_of_canRequest accepted.allowed) exited
  · have inside := requested.lt_size
    exact of_data (congrArg (·.data) (requestPartialWithdrawal_kept withdrawn).1)
      (frame_requestPartialWithdrawal inside withdrawn).finalized
      (frame_requestPartialWithdrawal inside withdrawn).slot

/-- From PQ, an exit request keyed by a registered PQ key. -/
private theorem processVoluntaryExitRequest {pq : .pq ≤ fork} {request : VoluntaryExitRequest}
    (ok : Consensus.processVoluntaryExitRequest config state pq request = .ok after) :
    Kept config state after := by
  unfold Consensus.processVoluntaryExitRequest at ok
  simp only [bind, Except.bind, pure, Except.pure] at ok
  repeat' split at ok
  all_goals try first
    | (cases ok; done)
    | (cases ok; exact refl _)
  -- A reserve exit is outside the exit queue.
  · rename_i _ _ _ _ _ _ _ _ ran exited
    cases ok
    exact initiateReserveExit pq ((liftAccessor_ok.mp ran).trans
      (congrArg Except.ok (Prod.ext rfl exited)))
  -- An ordinary exit of a validator that may request it.
  · rename_i _ _ _ _ v read _ _ _ _ _ _ canOk allowed _ _ _ _
    subst allowed
    exact initiateValidatorExit (liftAccessor_ok.mp read) (activationLe_of_canRequest canOk)
      (liftAccessor_ok.mp ok)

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
      (fun _ _ => .inl fun _ => assigned)).trans of_data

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

private theorem activateAtGenesis {index : Nat} (early : fork < .pq)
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
  · exact fun _ => .inl fun _ => by change (0 : UInt64) ≤ _; exact UInt64.zero_le
  · exact fun w => .inl (w.resolve_right fun ⟨pq, _⟩ => absurd pq (Nat.not_le_of_lt early))
  · exact fun ⟨one, two⟩ => ⟨one, fun u a => .inl ((two u a).resolve_right none)⟩
  · exact fun ⟨one, two⟩ => ⟨one, fun u a => .inl ((two u a).resolve_right none)⟩
  · exact fun _ _ => .inl fun _ => by change (0 : UInt64) ≤ _; exact UInt64.zero_le
  · exact fun _ w => .inl (w.resolve_right none)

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
  have eligibles : EligibleStep (preset := preset) (fork := fork)
      state.finalizedCheckpoint.epoch (getCurrentEpoch state) v queued := by
    unfold queueForActivation at queuedOk
    split at queuedOk
    · rename_i queue
      simp only [bind_ok_iff, pure, Except.pure] at queuedOk
      obtain ⟨_, next, queuedOk⟩ := queuedOk
      cases queuedOk
      simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at queue
      exact eligibleStep_queue _ queue.1 (lt_of_next next)
    · cases queuedOk; exact fun held => held
  have first := setValidatorAt_epochs (config := config) found markedOk epochs eligibles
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

private theorem updateRegistryEntryElectra {epoch : Epoch} {index : Nat}
    (ok : Consensus.updateRegistryEntryElectra config epoch state index = .ok after) :
    Kept config state after := by
  simp only [Consensus.updateRegistryEntryElectra, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨v, found, ok⟩ := ok
  split at ok
  · rename_i queue
    simp only [bind_ok_iff] at ok
    obtain ⟨_, next, set⟩ := ok
    simp only [isEligibleForActivationQueue, Bool.and_eq_true, beq_iff_eq] at queue
    exact setValidatorAt_epochs found (liftAccessor_ok.mp set) ⟨rfl, rfl, rfl, rfl⟩
      (eligibleStep_queue _ queue.1 (lt_of_next next))
  split at ok
  · rename_i active
    simp only [bind_ok_iff, liftAccessor_ok] at ok
    obtain ⟨i, converted, exited⟩ := ok
    have indexEq : i.toNat = index := (ofNatChecked_ok_iff.mp (mapError_ok_iff.mp converted)).2
    apply initiateValidatorExit
      (by simpa [getValidator_eq_getValidatorAt, indexEq] using found) ?_ exited
    simp only [Bool.and_eq_true] at active
    -- At every fork the active-index test implies ordinary activity.
    have ordinary : isActiveValidator v (getCurrentEpoch state) = true := by
      have fork := active.1
      unfold isActiveValidatorAtFork at fork
      split at fork
      · simp only [Bool.and_eq_true] at fork
        exact fork.2
      · exact fork
    exact activationLe_of_active ordinary
  split at ok
  · rename_i eligible
    simp only [Bool.and_eq_true, decide_eq_true_eq] at eligible
    obtain ⟨early, eligible⟩ := eligible
    have none : ∀ {w : Validator}, ¬ Unq config fork w := noUnq early
    have far := activationEpoch_of_isEligibleForActivation eligible
    refine setValidatorAt found (liftAccessor_ok.mp ok) (fun w => .inl ?_)
      (fun w => .inl (w.resolve_right none))
      (fun w => .inl fun assigned => absurd (gap_far (w.resolve_right none) far) assigned)
      (fun _ => .inl fun _ => ?_)
      (fun ⟨one, two⟩ => ⟨one, fun u a => .inl ((two u a).resolve_right none)⟩)
      (fun g _ => .inl fun assigned => absurd (gap_far (g.resolve_right none) far) assigned)
    · change epoch ≤ v.exitEpoch
      rw [exit_pending (w.resolve_right none) far]
      exact far_max _
    · simp only [isEligibleForActivation, Bool.and_eq_true, decide_eq_true_eq] at eligible
      exact eligible.1
  · cases ok; exact refl _

private theorem foldActivateValidator (early : fork < .pq) :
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
      (fun _ => .inl fun _ => by subst equal; exact low)
      (fun ⟨one, two⟩ => ⟨one, fun u a => .inl ((two u a).resolve_right none)⟩)
      (fun g _ => .inl fun assigned => absurd (gap_far (g.resolve_right none) farOld) assigned)
    refine kept.trans (foldActivateValidator early restUnique (fun other member => ?_) tail)
    have distinct : other ≠ index := fun same => absent (same ▸ member)
    obtain ⟨w, read, pending, lower⟩ := eligible other (List.mem_cons_of_mem _ member)
    exact ⟨w, (getValidator_setValidator_of_ne set distinct).trans read, pending,
      UInt64.le_trans lower kept.fin⟩

/-- From PQ, refill activates a candidate with no exit, at least the seed lookahead ahead.

A replaced candidate gets the PQ fork epoch as eligibility, which the current epoch has reached.

Another candidate keeps its eligibility, which the finalized epoch has reached. -/
private theorem moveToActive {churn amount : Gwei} {booked : Epoch} {idx : ValidatorIndex}
    {electra : .pectra ≤ fork} {v : Validator} (pq : .pq ≤ fork)
    (read : state.validators.data[idx.toNat]? = some v)
    (eligible : PqDeposits.refillCandidate config.PQ_FORK_EPOCH state v = true)
    (moved : PqDeposits.moveToActiveValidator churn state electra idx amount
      config.PQ_FORK_EPOCH = .ok (after, booked)) :
    Kept config state after := by
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at moved
  obtain ⟨first, firstOk, ⟨e, left⟩, queue, old, found, _, set, rfl, rfl⟩ := moved
  have found' := getValidator_eq_ok_iff.mp found
  change state.validators.data[idx.toNat]? = some old at found'
  cases Option.some.inj (read.symm.trans found')
  have member : v ∈ state.validators.data := Array.mem_of_getElem? read
  have firstValue := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  have later := (churnQueue_spend queue).1
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at later
  have exitFar : v.exitEpoch = FAR_FUTURE_EPOCH := by
    unfold PqDeposits.refillCandidate at eligible
    split at eligible
    · simpa using (Bool.and_eq_true_iff.mp eligible).1
    · simp only [isRefillCandidate] at eligible
      split at eligible
      · contradiction
      · simpa using ‹¬ (v.exitEpoch != FAR_FUTURE_EPOCH) = true›
  obtain ⟨inside, rfl⟩ := setValidator_ok set
  refine ofMembers (w := { v with
      activationEpoch := e
      activationEligibilityEpoch := (if PqDeposits.replaced v = true then config.PQ_FORK_EPOCH
        else v.activationEligibilityEpoch) })
    (fun x hx => ?_) rfl rfl (fun _ => .inl ?_)
    (fun _ => .inl fun assigned => absurd exitFar assigned)
    (fun _ => .inl fun assigned => absurd exitFar assigned) (fun reached _ => ?_)
    (fun up => ⟨(up v member).1, fun _ assigned => absurd exitFar assigned⟩)
    (fun _ _ => .inl fun assigned => absurd exitFar assigned)
  · simp only [BeaconState.putValidator, RootedForkList.data_set] at hx
    exact mem_set_or hx
  · change _ ≤ v.exitEpoch
    rw [exitFar]
    exact far_max _
  · -- The eligibility of the candidate, by the two kinds of candidate.
    unfold PqDeposits.refillCandidate at eligible
    split at eligible
    · rename_i handed
      have fork := reached pq
      have forkNat := UInt64.le_iff_toNat_le.mp fork
      refine .inr ⟨pq, .inr ?_, fun far => ?_⟩
      · simp only [handed, ↓reduceIte]
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]
        dsimp only at *
        omega
      · simp only [handed, ↓reduceIte] at far
        have farNat := congrArg UInt64.toNat far
        change config.PQ_FORK_EPOCH.toNat = 2 ^ 64 - 1 at farNat
        have := first.toNat_lt
        omega
    · rename_i notHanded
      simp only [isRefillCandidate] at eligible
      split at eligible
      · contradiction
      simp only [isEligibleForActivation, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] at eligible
      refine .inl fun _ => ?_
      simp only [notHanded, Bool.false_eq_true, ↓reduceIte]
      exact eligible.1.1

/-- From PQ, refill activates candidates one by one. -/
private theorem refill {churn : Gwei} {electra : .pectra ≤ fork} (pq : .pq ≤ fork)
    (filled : PqDeposits.refill config churn state electra = .ok after) :
    Kept config state after := by
  unfold PqDeposits.refill at filled
  split at filled
  · cases filled; exact refl _
  apply foldlM_ok_invariant_of_visits (Kept config state) _ (refl _) filled
  intro s entry next visit kept step
  obtain ⟨v, i⟩ := entry
  obtain ⟨read, eligible⟩ := PqDeposits.refill_candidate_at_visit config visit
  simp only [bind_ok_iff, liftArith, mapError_ok_iff, pure, Except.pure, Except.ok.injEq] at step
  obtain ⟨idx, converted, ⟨_, _⟩, moved, rfl⟩ := step
  exact kept.trans (moveToActive pq (by rwa [(ofNatChecked_ok_iff.mp converted).2]) eligible moved)

private theorem processRegistryUpdates
    (ok : Consensus.processRegistryUpdates config state = .ok after) :
    Kept config state after := by
  by_cases electra : .pectra ≤ fork
  · by_cases beforePq : fork < .pq
    · exact processRegistryUpdates_invariant_of_electra electra beforePq (Kept config state)
        (fun _ _ _ _ _ before ok => before.trans (updateRegistryEntryElectra ok)) (refl state) ok
    -- From PQ the pass runs with no activation, then refill fills the open seats.
    have pq : .pq ≤ fork := Nat.le_of_not_lt beforePq
    obtain ⟨_, _, pass, _, filled⟩ := processRegistryUpdates_ok_of_pq pq ok
    exact (foldlM (fun _ _ _ ok => updateRegistryEntryElectra ok) pass).trans (refill pq filled)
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

/-- The validator that replacement picks is a member of the registry that may be replaced. -/
private theorem replacementTarget_spec {validators : Array Validator} {epoch : Epoch}
    {amount : Gwei} {old : Validator} {i : Nat}
    (found : PqDeposits.replacementTarget validators epoch amount = some (old, i)) :
    old ∈ validators ∧ PqDeposits.replaceable epoch old = true := by
  unfold PqDeposits.replacementTarget at found
  cases smallest : PqDeposits.getSmallestActiveValidatorIndex validators epoch with
  | none => simp [smallest] at found
  | some pair =>
  simp only [smallest, Option.bind_eq_bind, Option.bind_some] at found
  split at found
  · cases found
    unfold PqDeposits.getSmallestActiveValidatorIndex at smallest
    have inside : ∀ e ∈ validators.toList.zipIdx, e.1 ∈ validators := by
      rintro ⟨x, j⟩ member
      obtain ⟨_, _, eq⟩ := List.mem_zipIdx member
      rw [eq]
      exact Array.mem_toList_iff.mp (List.getElem_mem _)
    have key : ∀ (l : List (Validator × Nat)) (b : Option (Validator × Nat)),
        (∀ e ∈ l, e.1 ∈ validators) →
        (∀ p, b = some p → p.1 ∈ validators ∧ PqDeposits.replaceable epoch p.1 = true) →
        ∀ p, l.foldl (fun best entry =>
          if PqDeposits.replaceable epoch entry.1 then
            match best with
            | none => some entry
            | some (old, _) =>
              if entry.1.effectiveBalance ≤ old.effectiveBalance then some entry else best
          else best) b = some p →
        p.1 ∈ validators ∧ PqDeposits.replaceable epoch p.1 = true := by
      intro l
      induction l with
      | nil => exact fun b _ held p found => held p found
      | cons e rest ih =>
        intro b members held p found
        simp only [List.foldl_cons] at found
        refine ih _ (fun x m => members x (List.mem_cons_of_mem _ m)) ?_ p found
        intro q chosen
        split at chosen
        · rename_i able
          split at chosen
          · cases chosen; exact ⟨members e List.mem_cons_self, able⟩
          · split at chosen
            · cases chosen; exact ⟨members e List.mem_cons_self, able⟩
            · exact held q chosen
        · exact held q chosen
    exact key _ none inside (by simp) _ smallest
  · cases found

/-- From PQ, replacement activates the entrant and hands over the seat of a smaller signer.

The entrant is a new validator with no exit, or a reserve candidate for refill. -/
private theorem replaceSmallest {perEpoch amount : Gwei} {idx : ValidatorIndex}
    {path : PqDeposits.Admission} {electra : .pectra ≤ fork} {v : Validator} {won : Bool}
    (pq : .pq ≤ fork)
    (read : state.validators.data[idx.toNat]? = some v)
    (entrant : match path with
      | .newValidator => v.exitEpoch = FAR_FUTURE_EPOCH ∧ v.withdrawableEpoch = FAR_FUTURE_EPOCH
      | .fromReserve => PqDeposits.refillCandidate config.PQ_FORK_EPOCH state v = true)
    (ok : PqDeposits.replaceSmallest perEpoch state electra idx amount path
      config.PQ_FORK_EPOCH = .ok (after, won)) :
    Kept config state after := by
  unfold PqDeposits.replaceSmallest at ok
  split at ok
  · cases ok; exact refl _
  cases target : PqDeposits.replacementTarget state.validators.data (getCurrentEpoch state) amount
    with
  | none =>
    simp only [target, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, -⟩ := ok
    exact refl _
  | some pair =>
  obtain ⟨old, i⟩ := pair
  simp only [target, bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
  obtain ⟨⟨entered, epoch⟩, scheduled, final, set, rfl, -⟩ := ok
  obtain ⟨oldMember, able⟩ := replacementTarget_spec target
  unfold PqDeposits.schedule at scheduled
  obtain ⟨⟨moved, e⟩, movedOk, rest⟩ := bind_ok_iff.mp scheduled
  simp only [PqDeposits.moveToActiveValidator, bind_ok_iff, liftArith, mapError_ok_iff, pure,
    Except.pure, Except.ok.injEq, Prod.mk.injEq] at movedOk
  obtain ⟨first, firstOk, ⟨e', left⟩, queue, entrantV, found, _, set1, rfl, rfl⟩ := movedOk
  have found' := getValidator_eq_ok_iff.mp found
  change state.validators.data[idx.toNat]? = some entrantV at found'
  cases Option.some.inj (read.symm.trans found')
  have firstValue := (computeActivationExitEpoch_ok_iff.mp firstOk).2
  have later := (churnQueue_spend queue).1
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_max] at later
  have firstBound := (computeActivationExitEpoch_ok_iff.mp firstOk).1
  have afterFirst : first.toNat ≤ e'.toNat := Nat.le_trans (Nat.le_max_right _ _) later
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have vMember : v ∈ state.validators.data := Array.mem_of_getElem? read
  -- The replaced signer is active and has no exit.
  simp only [PqDeposits.replaceable, PqDeposits.active, Bool.and_eq_true, Bool.not_eq_true',
    beq_iff_eq] at able
  obtain ⟨⟨⟨-, oldActive⟩, oldExit⟩, -⟩ := able
  have oldLe := UInt64.le_iff_toNat_le.mp (activationLe_of_active oldActive)
  -- The entrant has no exit.
  have vExit : v.exitEpoch = FAR_FUTURE_EPOCH := by
    cases path with
    | newValidator => exact entrant.1
    | fromReserve =>
      dsimp only at entrant
      unfold PqDeposits.refillCandidate at entrant
      split at entrant
      · simpa using (Bool.and_eq_true_iff.mp entrant).1
      · simp only [isRefillCandidate] at entrant
        split at entrant
        · contradiction
        · simpa using ‹¬ (v.exitEpoch != FAR_FUTURE_EPOCH) = true›
  -- The signer hands over at the activation epoch of the entrant.
  have signerElig : ∀ (reached : ForkReached config state),
      Elig (preset := preset) fork state.finalizedCheckpoint.epoch (getCurrentEpoch state)
        { old with activationEligibilityEpoch := e' } := fun _ => by
    refine .inr ⟨pq, .inl ?_, fun _ => activationLe_of_active oldActive⟩
    rw [UInt64.lt_iff_toNat_lt]
    dsimp only
    omega
  have signerUpper : ExitUpper config state → Upper config fork
      { old with activationEligibilityEpoch := e' } := fun up =>
    ⟨(up old oldMember).1, fun _ assigned => absurd oldExit assigned⟩
  obtain ⟨insideI, rfl⟩ := setValidatorAt_ok set
  cases path with
  | fromReserve =>
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨rfl, rfl⟩ := rest
    obtain ⟨insideIdx, rfl⟩ := setValidator_ok set1
    refine ofNew (N := fun x => x = { v with
        activationEpoch := e'
        activationEligibilityEpoch := (if PqDeposits.replaced v = true then config.PQ_FORK_EPOCH
          else v.activationEligibilityEpoch) } ∨ x = { old with activationEligibilityEpoch := e' })
      (fun x hx => ?_) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [BeaconState.putValidator, RootedForkList.data_set] at hx
      rcases mem_set_or hx with hx | rfl
      · rcases mem_set_or hx with hx | rfl
        · exact .inl hx
        · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · rintro - w (rfl | rfl)
      · exact .inl (by dsimp only; rw [vExit]; exact far_max _)
      · exact .inl (by dsimp only; rw [oldExit]; exact far_max _)
    · rintro - w (rfl | rfl)
      · exact .inl fun assigned => absurd vExit assigned
      · exact .inl fun assigned => absurd oldExit assigned
    · rintro - w (rfl | rfl)
      · exact .inl fun assigned => absurd vExit assigned
      · exact .inl fun assigned => absurd oldExit assigned
    · rintro reached - w (rfl | rfl)
      · -- The eligibility of the candidate, by the two kinds of candidate.
        dsimp only at entrant
        unfold PqDeposits.refillCandidate at entrant
        split at entrant
        · rename_i handed
          have forkNat := UInt64.le_iff_toNat_le.mp (reached pq)
          refine .inr ⟨pq, .inr ?_, fun far => ?_⟩
          · simp only [handed, ↓reduceIte]
            rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]
            dsimp only at *
            omega
          · simp only [handed, ↓reduceIte] at far
            have far' := congrArg UInt64.toNat far
            rw [farNat] at far'
            omega
        · rename_i notHanded
          simp only [isRefillCandidate] at entrant
          split at entrant
          · contradiction
          simp only [isEligibleForActivation, Bool.and_eq_true, beq_iff_eq,
            decide_eq_true_eq] at entrant
          refine .inl fun _ => ?_
          simp only [notHanded, Bool.false_eq_true, ↓reduceIte]
          exact entrant.1.1
      · exact signerElig reached
    · rintro up w (rfl | rfl)
      · exact ⟨(up v vMember).1, fun _ assigned => absurd vExit assigned⟩
      · exact signerUpper up
    · rintro - - w (rfl | rfl)
      · exact .inl fun assigned => absurd vExit assigned
      · exact .inl fun assigned => absurd oldExit assigned
  | newValidator =>
    have self := getValidator_setValidator_self set1
    obtain ⟨insideIdx, rfl⟩ := setValidator_ok set1
    simp only [bind_ok_iff, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at rest
    obtain ⟨v2, read2, marker, markerOk, lifted, set2, rfl, rfl⟩ := rest
    obtain rfl := Except.ok.inj (self.symm.trans read2)
    have markerNat := (Uint64.addChecked_ok_iff.mp (by simpa only [liftArith, mapError_ok_iff]
      using markerOk)).2
    rw [UInt64.toNat_one] at markerNat
    obtain ⟨insideIdx2, rfl⟩ := setValidator_ok set2
    refine ofNew (N := fun x => x = { v with
        activationEpoch := e'
        activationEligibilityEpoch := marker } ∨ x = { old with activationEligibilityEpoch := e' })
      (fun x hx => ?_) rfl rfl ?_ ?_ ?_ ?_ ?_ ?_
    · simp only [BeaconState.putValidator, RootedForkList.data_set, Array.set_set] at hx
      rcases mem_set_or hx with hx | rfl
      · rcases mem_set_or hx with hx | rfl
        · exact .inl hx
        · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · rintro - w (rfl | rfl)
      · exact .inl (by dsimp only; rw [entrant.1]; exact far_max _)
      · exact .inl (by dsimp only; rw [oldExit]; exact far_max _)
    · rintro - w (rfl | rfl)
      · exact .inl fun assigned => absurd entrant.1 assigned
      · exact .inl fun assigned => absurd oldExit assigned
    · rintro - w (rfl | rfl)
      · exact .inl fun assigned => absurd entrant.1 assigned
      · exact .inl fun assigned => absurd oldExit assigned
    · rintro reached - w (rfl | rfl)
      · -- The entrant is eligible from the next epoch, a seed lookahead before its activation.
        by_cases far : e' = FAR_FUTURE_EPOCH
        · exact .inl fun assigned => absurd far assigned
        refine .inr ⟨pq, .inr ?_, fun markerFar => absurd ?_ far⟩
        · rw [UInt64.le_iff_toNat_le, UInt64.toNat_add]
          dsimp only
          omega
        · have markerFar' := congrArg UInt64.toNat markerFar
          dsimp only at markerFar'
          rw [farNat] at markerFar'
          apply UInt64.toNat_inj.mp
          rw [farNat]
          have := e'.toNat_lt
          omega
      · exact signerElig reached
    · rintro up w (rfl | rfl)
      · exact ⟨fun _ => entrant.2, fun _ assigned => absurd entrant.1 assigned⟩
      · exact signerUpper up
    · rintro - - w (rfl | rfl)
      · exact .inl fun assigned => absurd entrant.1 assigned
      · exact .inl fun assigned => absurd oldExit assigned

/-- From PQ, a top-up credits the balance, and may return a candidate from the reserve. -/
private theorem applyTopUp {churn : BeaconState preset fork → Except AccessorError Gwei}
    {electra : .pectra ≤ fork} {index : ValidatorIndex} {amount : Gwei} (pq : .pq ≤ fork)
    (ok : PqDeposits.applyTopUp config.PQ_FORK_EPOCH churn state electra index amount =
      .ok after) :
    Kept config state after := by
  unfold PqDeposits.applyTopUp at ok
  obtain ⟨credited, creditedOk, ok⟩ := bind_ok_iff.mp ok
  obtain ⟨v, found, ok⟩ := bind_ok_iff.mp ok
  have first := increaseBalance (config := config) creditedOk
  split at ok
  · rename_i candidate
    obtain ⟨_, _, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨_, _, ok⟩ := bind_ok_iff.mp ok
    obtain ⟨⟨result, won⟩, replaced, ok⟩ := bind_ok_iff.mp ok
    cases ok
    have read : credited.validators.data[index.toNat]? = some v :=
      getValidator_eq_ok_iff.mp found
    exact first.trans (replaceSmallest (path := .fromReserve) pq read
      (by simpa using candidate) replaced)
  · cases ok; exact first

/-- From PQ, a pending deposit tops up a validator, or adds one that enters or exits at once.

A new validator enters by replacing a smaller signer.

Otherwise it exits at the current epoch with no activation, an exit outside the exit queue. -/
private theorem applyPendingDepositPq {deposit : PendingDeposit} (pq : .pq ≤ fork)
    (ok : Consensus.applyPendingDepositPq config checks state pq deposit = .ok after) :
    Kept config state after := by
  unfold Consensus.applyPendingDepositPq at ok
  split at ok
  · simp only [liftAccessor, bind_ok_iff, mapError_ok_iff] at ok
    obtain ⟨_, _, topped⟩ := ok
    exact applyTopUp pq topped
  obtain ⟨creates, _, rest⟩ := bind_ok_iff.mp ok
  cases creates
  · cases rest; exact refl _
  simp only [↓reduceIte, bind_ok_iff, liftAccessor_ok] at rest
  obtain ⟨index, indexOk, added, add, newV, readNew, branch⟩ := rest
  have pushed := addValidatorToRegistry_validators_eq_push add
  have appended : Kept config state added :=
    append pushed rfl rfl (addValidator_keeps add).2 (addValidator_keeps add).1
  have readAt : added.validators.data[index.toNat]? = some newV :=
    getValidator_eq_ok_iff.mp readNew
  rw [pushed, (getIndexForNewValidator_ok_iff.mp indexOk).2, Array.getElem?_push_size] at readAt
  cases Option.some.inj readAt
  -- The losing new validator exits at once, with no activation: an exit outside the queue.
  have exits {t : BeaconState preset fork} (exit : (do
      let w ← liftAccessor (liftArith (addChecked (getCurrentEpoch state)
        config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY))
      liftAccessor (added.setValidator index
        { getValidatorFromDeposit preset fork deposit.pubkey deposit.withdrawalCredentials
            deposit.amount with
          exitEpoch := getCurrentEpoch state, withdrawableEpoch := w })) = .ok t) :
      Kept config state t := by
    simp only [bind_ok_iff, liftAccessor_ok, liftArith, mapError_ok_iff] at exit
    obtain ⟨w, sum, set⟩ := exit
    have sumNat := (Uint64.addChecked_ok_iff.mp sum).2
    have unq : Unq config fork { getValidatorFromDeposit preset fork deposit.pubkey
        deposit.withdrawalCredentials deposit.amount with
        exitEpoch := getCurrentEpoch state, withdrawableEpoch := w } := ⟨pq, .inl rfl⟩
    refine appended.trans (setValidator readNew set (fun _ => .inr unq) (fun _ => .inr unq)
      (fun _ => .inr unq) (fun _ => .inl fun assigned => absurd rfl assigned) ?_
      (fun _ _ => .inr unq))
    refine fun _ => ⟨fun far => ?_, fun _ _ => .inr unq⟩
    -- An exit at the largest epoch leaves no room for a delay, so the withdrawable is it too.
    have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
    have := w.toNat_lt
    have epochFar : (getCurrentEpoch state).toNat = 2 ^ 64 - 1 := by
      rw [← farNat]; exact congrArg UInt64.toNat far
    show w = FAR_FUTURE_EPOCH
    exact UInt64.toNat_inj.mp (by rw [farNat]; omega)
  split at branch
  · simp only [bind_ok_iff, liftAccessor_ok] at branch
    obtain ⟨_, _, ⟨scheduled, won⟩, replace, finish⟩ := branch
    cases won
    · exact exits finish
    cases finish
    have entered := replaceSmallest (config := config) (path := .newValidator) pq
      (getValidator_eq_ok_iff.mp readNew) ⟨rfl, rfl⟩ replace
    exact appended.trans (entered.trans of_data)
  · exact exits branch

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
  exact (of_data (state := state)).trans <|
    (setValidator (config := config) (old := v) (by exact found) set₂ id id id
      (fun _ => .inl fun assigned => absurd (waiting v found) assigned)).trans of_data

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

/-- An upgrade to PQ that lowers no withdrawable epoch computed its late epoch without overflow.
-/
private theorem upgradePq_fit {epoch delay : Epoch} {v w : Validator}
    (ok : upgradePqValidator epoch delay false false v = .ok w)
    (plain : (isActiveValidator v epoch && v.exitEpoch == FAR_FUTURE_EPOCH &&
      hasExecutionWithdrawalCredential v) = false)
    (unslashed : v.slashed = false) : epoch.toNat + delay.toNat < 2 ^ 64 := by
  refine Classical.byContradiction fun fit => ?_
  have fit : ¬ epoch.toNat + delay.toNat < 18446744073709551616 := fit
  simp [upgradePqValidator, plain, unslashed, liftAccessor, liftArith, addChecked, fit,
    Except.mapError, bind, Except.bind] at ok

/-- The upgrade to PQ keeps each property of one validator, up to the exits it lowers. -/
private theorem upgradePqOne {epoch bound : Epoch} {signer registered : Bool} {v w : Validator}
    (due : epoch = config.PQ_FORK_EPOCH)
    (ok : upgradePqValidator epoch config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY signer
      registered v = .ok w) :
    (Ord config .hegota v → Ord config .pq w) ∧
    (config.UpgradeDelayFits → Delayed config v ∨ Unq config .hegota v →
      Delayed config w ∨ Unq config .pq w) ∧
    (Gap preset v ∨ Unq config .hegota v → Gap preset w ∨ Unq config .pq w) ∧
    (Elig (preset := preset) .hegota bound epoch v → Elig (preset := preset) .pq bound epoch w) ∧
    (Upper config .hegota v → Upper config .pq w) ∧
    (Reached epoch v ∨ Unq config .hegota v → Reached epoch w ∨ Unq config .pq w) := by
  have early : Fork.hegota < .pq := by decide
  have pq : Fork.pq ≤ .pq := Nat.le_refl _
  have eq := upgradePqValidator_eq ok
  -- A validator whose activation the upgrade removes has an exit outside the queue.
  have unassigned {u : Validator} (far : u.activationEpoch = FAR_FUTURE_EPOCH)
      (same : u.exitEpoch = v.exitEpoch ∧ u.withdrawableEpoch = v.withdrawableEpoch) :
      (Ord config .hegota v → Ord config .pq u) ∧
      (config.UpgradeDelayFits → Delayed config v ∨ Unq config .hegota v →
        Delayed config u ∨ Unq config .pq u) ∧
      (Gap preset v ∨ Unq config .hegota v → Gap preset u ∨ Unq config .pq u) ∧
      (Elig (preset := preset) .hegota bound epoch v →
        Elig (preset := preset) .pq bound epoch u) ∧
      (Upper config .hegota v → Upper config .pq u) ∧
      (Reached epoch v ∨ Unq config .hegota v → Reached epoch u ∨ Unq config .pq u) :=
    ⟨fun _ => .inr ⟨pq, .inl far⟩, fun _ _ => .inr ⟨pq, .inl far⟩,
      fun _ => .inr ⟨pq, .inl far⟩, fun _ => .inl fun assigned => absurd far assigned,
      fun ⟨first, _⟩ => ⟨fun exited => same.2 ▸ first (same.1 ▸ exited),
        fun _ _ => .inr ⟨pq, .inl far⟩⟩, fun _ => .inr ⟨pq, .inl far⟩⟩
  cases signer
  case true =>
    subst eq
    have off {u : Validator} : ¬ Unq config .hegota u := noUnq early
    exact ⟨fun h => .inl (h.resolve_right off), fun _ h => .inl (h.resolve_right off),
      fun h => .inl (h.resolve_right off),
      fun h => .inl (h.resolve_right fun ⟨p, _⟩ => absurd p (by decide)),
      fun ⟨a, b⟩ => ⟨a, fun u e => .inl ((b u e).resolve_right off)⟩,
      fun h => .inl (h.resolve_right off)⟩
  cases registered
  case true => rw [eq]; exact unassigned rfl ⟨rfl, rfl⟩
  simp only [Bool.false_eq_true, ↓reduceIte] at eq
  split at eq
  · rw [eq]; exact unassigned rfl ⟨rfl, rfl⟩
  rename_i special
  subst eq
  -- The exit becomes the earlier of the old exit and the fork epoch.
  have farNat : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have minNat : (min v.exitEpoch epoch).toNat = min v.exitEpoch.toNat epoch.toNat :=
    UInt64.toNat_min _ _
  have wdLe : ∀ unslashed : v.slashed = false,
      (min (epoch + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY) v.withdrawableEpoch).toNat
        = min (epoch.toNat + config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
          v.withdrawableEpoch.toNat := fun unslashed => by
    have fit := upgradePq_fit ok (by simpa using special) unslashed
    rw [UInt64.toNat_min, UInt64.toNat_add, Nat.mod_eq_of_lt fit]
  by_cases lowered : min v.exitEpoch epoch = epoch
  · -- The upgrade lowered the exit to the fork epoch: an exit outside the queue.
    have unq {u : Validator} (exit : u.exitEpoch = min v.exitEpoch epoch) :
        Unq config .pq u := ⟨pq, .inr (exit.trans (lowered.trans due))⟩
    refine ⟨fun _ => .inr (unq rfl), fun _ _ => .inr (unq rfl), fun _ => .inr (unq rfl),
      fun h => .inl (h.resolve_right fun ⟨p, _⟩ => absurd p (by decide)),
      fun ⟨first, _⟩ => ⟨fun exited => ?_, fun _ _ => .inr (unq rfl)⟩,
      fun _ => .inr (unq rfl)⟩
    have exitedNat := congrArg UInt64.toNat exited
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
      fun h => .inl (h.resolve_right fun ⟨p, _⟩ => absurd p (by decide)),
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
    · have old := (second unslashed assigned).resolve_right off
      refine .inl ?_
      dsimp only
      show (if v.slashed = true then _ else _ : Epoch).toNat ≤ _
      split
      · exact old
      · rw [wdLe unslashed]; omega

/-- The upgrade to PQ at its fork epoch keeps the properties, up to the exits it lowers. -/
private theorem upgradePq {pre : BeaconState preset .hegota} {post : BeaconState preset .pq}
    (due : getCurrentEpoch pre = config.PQ_FORK_EPOCH)
    (frame : UpgradeFrame config pre post) (ok : upgradeToPq config pre = .ok post) :
    Kept config pre post := by
  obtain ⟨size, each⟩ := computeValidators_spec (upgradeToPq_validators ok)
  have epochEq : getCurrentEpoch post = getCurrentEpoch pre := by
    simp only [getCurrentEpoch, frame.slot]
  have pull : ∀ w ∈ post.validators.data, ∃ v ∈ pre.validators.data,
      ∃ signer registered, upgradePqValidator (getCurrentEpoch pre)
        config.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY signer registered v = .ok w := by
    intro w member
    obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
    exact ⟨_, Array.getElem_mem (size ▸ inside), _, _, each i (size ▸ inside) inside⟩
  refine ⟨fun h w member => ?_, fun fits h w member => ?_, fun h w member => ?_,
    by rw [frame.finalized]; exact UInt64.le_refl _,
    fun _ _ => by rw [epochEq, due]; exact UInt64.le_refl _,
    fun _ h w member => ?_, fun h w member => ?_, fun g h w member => ?_⟩ <;>
    obtain ⟨v, old, _, _, one⟩ := pull w member
  · exact (upgradePqOne (preset := preset) (bound := 0) due one).1 (h v old)
  · exact (upgradePqOne (preset := preset) (bound := 0) due one).2.1
      (fits.resolve_right (by decide)) (h v old)
  · exact (upgradePqOne (preset := preset) (bound := 0) due one).2.2.1 (h v old)
  · rw [frame.finalized, epochEq]; exact (upgradePqOne (preset := preset) due one).2.2.2.1 (h v old)
  · exact (upgradePqOne (preset := preset) (bound := 0) due one).2.2.2.2.1 (h v old)
  · rw [epochEq]; exact (upgradePqOne (preset := preset) (bound := 0) due one).2.2.2.2.2 (h v old)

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
            (by exact Serialization.Ssz.RootedForkList.bound _ (by decide))) member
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

private theorem processEffectiveBalanceUpdates
    (ok : Consensus.processEffectiveBalanceUpdates state = .ok after) :
    Kept config state after := by
  refine Consensus.processEffectiveBalanceUpdates_induction (Kept config state)
    (fun _ _ _ before ok => before.trans ?_) (refl state) ok
  simp only [updateEffectiveBalance, bind_ok_iff, liftAccessor_ok] at ok
  obtain ⟨_, found, _, _, _, _, set⟩ := ok
  exact setValidatorAt found set id id id (fun held => held)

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
    · rename_i electra
      by_cases beforePq : fork < .pq
      · rw [processPendingDepositsAtFork_of_before _ _ _ electra beforePq] at edge
        exact processPendingDeposits edge
      · have pq : .pq ≤ fork := Nat.le_of_not_lt beforePq
        simp only [processPendingDepositsAtFork, pq, ↓reduceDIte] at edge
        exact processPendingDeposits_of (Kept config) refl (fun one two => one.trans two)
          (fun ok => applyPendingDepositPq pq ok) (fun _ _ _ => of_data) edge
    · exact edge ▸ refl _
  case effectiveBalances => exact processEffectiveBalanceUpdates edge
  case justification => exact absurd rfl later
  all_goals
    exact of_data (congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩)) frame.finalized
      frame.slot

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

The delay needs the delays of the upgrade, unless the state is before PQ. -/
private def Holds (config : Config) (s : BeaconState preset fork) : Prop :=
  ExitGap config s ∧ OrderW config s ∧
    (config.UpgradeDelayFits ∨ fork < .pq → ExitDelay config s) ∧
    Eligible s ∧ ExitUpper config s ∧ Activated config s ∧ ForkReached config s

private theorem Holds.keep {f g : Fork} {s : BeaconState preset f} {t : BeaconState preset g}
    (kept : Kept config s t) (holds : Holds config s) (le : f ≤ g) : Holds config t :=
  ⟨kept.gap holds.1, kept.order holds.2.1,
    fun fits => kept.delay fits (holds.2.2.1 (fits.imp id (Nat.lt_of_le_of_lt le))),
    kept.eligible holds.2.2.2.2.2.2 holds.2.2.2.1, kept.upper holds.2.2.2.2.1,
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
  -- The empty state before the deposits has no validator.
  exact ⟨both.gap (by intro v member; simp [emptyGenesisState] at member),
    both.order (by intro v member; simp [emptyGenesisState] at member),
    fun fits => both.delay fits (by intro v member; simp [emptyGenesisState] at member),
    both.eligible (fun pq => absurd (phase0 ▸ pq) (by decide))
      (by intro v member; simp [emptyGenesisState] at member),
    both.upper (by intro v member; simp [emptyGenesisState] at member),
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

/-- Every epoch stage keeps the order, up to the exits that PQ assigns outside the exit queue. -/
theorem _root_.EthLib.Consensus.EpochStage.Edge.activationExitOrder {k : EpochStage}
    {s t : BeaconState preset fork} (edge : EpochStage.Edge config checks k s t)
    (holds : ∀ v ∈ s.validators.data,
      v.activationEpoch ≤ v.exitEpoch ∨ (.pq ≤ fork ∧ PqUnqueuedExit config v)) :
    ∀ v ∈ t.validators.data,
      v.activationEpoch ≤ v.exitEpoch ∨ (.pq ≤ fork ∧ PqUnqueuedExit config v) := by
  by_cases justification : k = .justification
  · subst justification
    intro v member
    exact holds v ((congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩)) ▸ member)
  · exact (Kept.edge justification edge).1 holds

/-- An epoch stage preserves the withdrawal delay of every assigned exit.

The exits that PQ assigns outside the exit queue are the exception. -/
theorem _root_.EthLib.Consensus.EpochStage.Edge.exit_withdrawable_delay {k : EpochStage}
    {s t : BeaconState preset fork} (edge : EpochStage.Edge config checks k s t)
    (fits : config.UpgradeDelayFits)
    (holds : ∀ (i : Nat) (v : Validator), s.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat ∨ (.pq ≤ fork ∧ PqUnqueuedExit config v)) :
    ∀ (i : Nat) (v : Validator), t.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat ∨ (.pq ≤ fork ∧ PqUnqueuedExit config v) := by
  have before : ExitDelay config s := by
    intro v member
    obtain ⟨i, inside, equal⟩ := Array.mem_iff_getElem.mp member
    exact or_of_imp (holds i v (by simp [← equal, inside]))
  intro i v found
  refine imp_of_or ?_
  by_cases justification : k = .justification
  · subst justification
    exact before v ((congrArg (·.data) (edge.validators_eq ⟨nofun, nofun, nofun⟩)) ▸
      Array.mem_of_getElem? found)
  · exact (Kept.edge justification edge).delay (.inl fits) before v (Array.mem_of_getElem? found)

/-- Before PQ, a pending deposit keeps the order.

It credits a balance or adds a validator with no activation and no exit. -/
theorem applyPendingDeposit {deposit : PendingDeposit} (holds : ActivationExitOrder state)
    (ok : Consensus.applyPendingDeposit config checks state deposit = .ok after) :
    ActivationExitOrder after := by
  rcases applyPendingDeposit_cases ok with rfl | ⟨_, ok⟩ | ⟨_, ok⟩
  · exact holds
  · intro v member
    exact holds v (by rwa [increaseBalance_validators ok] at member)
  · intro v member
    rw [addValidatorToRegistry_validators_eq_push ok] at member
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

From PQ, a validator may instead have an exit that PQ assigned outside the exit queue. -/
theorem Run.activationExitOrder {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ v ∈ last.state.validators.data,
      v.activationEpoch ≤ v.exitEpoch ∨ (.pq ≤ last.fork ∧ PqUnqueuedExit config v) :=
  (run.activationExitDelay genesis).2.1

/-- From genesis, an assigned exit comes one epoch and the seed lookahead after the activation.

From PQ, the exit may instead be one that PQ assigned outside the exit queue. -/
theorem Run.exit_activation_gap {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.activationEpoch.toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat ≤ v.exitEpoch.toNat ∨
          (.pq ≤ last.fork ∧ PqUnqueuedExit config v) := by
  intro i v found
  exact ActivationExitOrder.imp_of_or
    ((run.activationExitDelay genesis).1 v (Array.mem_of_getElem? found))

/-- Each assigned exit reached from genesis waits the withdrawal delay.

From PQ, the exit may instead be one that PQ assigned outside the exit queue. -/
theorem Run.exit_withdrawable_delay {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first)
    (fits : config.UpgradeDelayFits) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat ∨ (.pq ≤ last.fork ∧ PqUnqueuedExit config v) := by
  intro i v found
  exact ActivationExitOrder.imp_of_or
    ((run.activationExitDelay genesis).2.2.1 (.inl fits) v (Array.mem_of_getElem? found))

/-- From genesis, a validator that is not slashed has the withdrawal delay exactly after its exit.

Before its exit is assigned it has no withdrawable epoch either.

From PQ, the exit may instead be one that PQ assigned outside the exit queue. -/
theorem Run.withdrawable_eq_exit_delay {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first)
    (fits : config.UpgradeDelayFits) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v → v.slashed = false →
      (v.exitEpoch = FAR_FUTURE_EPOCH ∧ v.withdrawableEpoch = FAR_FUTURE_EPOCH) ∨
        v.withdrawableEpoch.toNat =
          v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ∨
        (.pq ≤ last.fork ∧ PqUnqueuedExit config v) := by
  intro i v found unslashed
  have held := run.activationExitDelay genesis
  have member := Array.mem_of_getElem? found
  by_cases exited : v.exitEpoch = FAR_FUTURE_EPOCH
  · exact .inl ⟨exited, (held.2.2.2.2.1 v member).1 exited⟩
  · rcases (held.2.2.2.2.1 v member).2 unslashed exited with upper | unq
    · rcases held.2.2.1 (.inl fits) v member with lower | unq
      · exact .inr (.inl (by have := lower exited; omega))
      · exact .inr (.inr unq)
    · exact .inr (.inr unq)

/-- From genesis, every validator exits no later than it can withdraw.

From PQ, the exit may instead be one that PQ assigned outside the exit queue. -/
theorem Run.exitWithdrawableOrder {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first)
    (fits : config.UpgradeDelayFits) :
    ∀ v ∈ last.state.validators.data,
      v.exitEpoch ≤ v.withdrawableEpoch ∨ (.pq ≤ last.fork ∧ PqUnqueuedExit config v) := by
  intro v member
  have held := run.activationExitDelay genesis
  by_cases exited : v.exitEpoch = FAR_FUTURE_EPOCH
  -- An unassigned exit leaves the withdrawable epoch unassigned too.
  · rw [(held.2.2.2.2.1 v member).1 exited]
    exact .inl (ActivationExitOrder.far_max _)
  -- An assigned exit waits the withdrawal delay.
  · rcases held.2.2.1 (.inl fits) v member with delayed | unq
    · have delayed := delayed exited
      rw [UInt64.le_iff_toNat_le]
      exact .inl (by omega)
    · exact .inr unq

/-- From genesis, a validator with an assigned exit has reached its activation epoch.

From PQ, the exit may instead be one that PQ assigned outside the exit queue. -/
theorem Run.exit_activated {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.activationEpoch ≤ getCurrentEpoch last.state ∨
          (.pq ≤ last.fork ∧ PqUnqueuedExit config v) := by
  intro i v found
  exact ActivationExitOrder.imp_of_or
    ((run.activationExitDelay genesis).2.2.2.2.2.1 v (Array.mem_of_getElem? found))

/-- From genesis, a validator with an assigned activation was eligible by the finalized epoch.

From PQ, its eligibility may instead come with its activation already scheduled. -/
theorem Run.eligibility_le_finalized {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.activationEpoch ≠ FAR_FUTURE_EPOCH →
        v.activationEligibilityEpoch ≤ last.state.finalizedCheckpoint.epoch ∨
          (.pq ≤ last.fork ∧ PqScheduled preset v) := by
  intro i v found assigned
  rcases (run.activationExitDelay genesis).2.2.2.1 v (Array.mem_of_getElem? found) with
    eligible | ⟨pq, scheduled, _⟩
  · exact .inl (eligible assigned)
  · exact .inr ⟨pq, scheduled⟩

/-- Before PQ, each assigned exit reached from genesis waits the withdrawal delay.

The delays of the upgrade to PQ are not needed before PQ. -/
theorem Run.exit_withdrawable_delay_of_lt_pq {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first)
    (beforePq : last.fork < .pq) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v →
      v.exitEpoch ≠ FAR_FUTURE_EPOCH →
        v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat ≤
          v.withdrawableEpoch.toNat := by
  intro i v found
  exact ((run.activationExitDelay genesis).2.2.1 (.inr beforePq) v
    (Array.mem_of_getElem? found)).resolve_right (ActivationExitOrder.noUnq beforePq)

/-- Before PQ, an unslashed validator from genesis has the withdrawal delay exactly after its exit.

Before its exit is assigned it has no withdrawable epoch either. -/
theorem Run.withdrawable_eq_exit_delay_of_lt_pq {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first)
    (beforePq : last.fork < .pq) :
    ∀ (i : Nat) (v : Validator), last.state.validators.data[i]? = some v → v.slashed = false →
      (v.exitEpoch = FAR_FUTURE_EPOCH ∧ v.withdrawableEpoch = FAR_FUTURE_EPOCH) ∨
        v.withdrawableEpoch.toNat =
          v.exitEpoch.toNat + config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat := by
  intro i v found unslashed
  have upper := (run.activationExitDelay genesis).2.2.2.2.1 v (Array.mem_of_getElem? found)
  by_cases exited : v.exitEpoch = FAR_FUTURE_EPOCH
  · exact .inl ⟨exited, upper.1 exited⟩
  · have above := (upper.2 unslashed exited).resolve_right (ActivationExitOrder.noUnq beforePq)
    have below := run.exit_withdrawable_delay_of_lt_pq genesis beforePq i v found exited
    exact .inr (by omega)

/-- Before PQ, every validator from genesis exits no later than it can withdraw. -/
theorem Run.exitWithdrawableOrder_of_lt_pq {first last : ForkedBeaconState preset}
    (run : Run config checks first last)
    (genesis : Genesis (config := config) (checks := checks) first)
    (beforePq : last.fork < .pq) :
    ∀ v ∈ last.state.validators.data, v.exitEpoch ≤ v.withdrawableEpoch := by
  intro v member
  obtain ⟨i, inside, rfl⟩ := Array.mem_iff_getElem.mp member
  by_cases exited : last.state.validators.data[i].exitEpoch = FAR_FUTURE_EPOCH
  -- An unassigned exit leaves the withdrawable epoch unassigned too.
  · rw [((run.activationExitDelay genesis).2.2.2.2.1 _ member).1 exited]
    exact ActivationExitOrder.far_max _
  -- An assigned exit waits the withdrawal delay.
  · have delayed := run.exit_withdrawable_delay_of_lt_pq genesis beforePq i _
      (Array.getElem?_eq_getElem inside) exited
    rw [UInt64.le_iff_toNat_le]
    omega

end EthLib.Consensus
