import PqRing.Model
import EthLib.Consensus.Proofs.Transition.EpochUpdates
import EthLib.Consensus.Proofs.Transition.EpochRewards
import EthLib.Consensus.Proofs.Transition.BalanceNotRaised

namespace EthLib.Consensus.Ring

/-- Raw and effective balances of one validator through successive effective-balance updates. -/
structure DepartureTrace (preset : Preset) (n : Nat) where
  raw : Nat → Gwei
  effective : Nat → Gwei
  cap : Nat → Gwei
  updated : ∀ t < n, updatedEffectiveBalance preset (cap t) (raw (t+1)) (effective t) =
    .ok (effective (t+1))

namespace DepartureTrace

variable {preset : Preset} {n : Nat} (d : DepartureTrace preset n)

open Base Uint64

/-- A measured ledger in the epoch order of fa80959a1. The registry pass uses the ring.
The slashing and pending-deposit passes are b002504af stand-ins: their active total reads
attester records, so penalty and churn amounts need not match the ring. `deltas` records
the arrays applied; nothing here generates the flags, orbit scaling or inactivity deltas. -/
structure EpochCredits (preset : Preset) (config : Config) (checks : SignatureChecks) where
  start : BeaconState preset .pq
  rewarded : RingState preset
  registered : RingState preset
  penalized : BeaconState preset .pq
  deposited : BeaconState preset .pq
  settled : BeaconState preset .pq
  paid : BeaconState preset .pq
  deltas : List (Array Gwei × Array Gwei)
  rewardsOk : deltas.foldlM applyAllDeltas start = .ok rewarded.beacon
  registryOk : Ring.processRegistryUpdates config rewarded = .ok registered
  slashingsOk : processSlashings registered.beacon = .ok penalized
  depositsOk : processPendingDeposits config checks penalized (by decide) = .ok deposited
  consolidationsOk : processPendingConsolidations deposited (by decide) = .ok settled
  paymentsOk : processBuilderPendingPayments settled (by decide) = .ok paid

namespace EpochCredits

variable {config : Config} {checks : SignatureChecks} (e : EpochCredits preset config checks)

private def rawAt (s : BeaconState preset .pq) (i : Nat) : Int :=
  ((s.balances.data[i]?.getD 0).toNat : Int)

/-- Measured block-processing residual. No block run links the opening sample to `start`,
so this term absorbs their entire balance difference, whatever its cause. -/
def blockChange (i : Nat) (opening : Gwei) := rawAt e.start i - (opening.toNat : Int)

/-- Replay the executed reward and penalty arrays for this validator. Each subtraction
saturates separately, so a large early penalty cannot cancel a later reward. -/
def rewardChange (i : Nat) (opening : Gwei) : Int :=
  let last := e.deltas.foldl (fun b delta =>
    saturatingSub (b + delta.1.getD i 0) (delta.2.getD i 0)) opening
  (last.toNat : Int) - opening.toNat

def slashingChange (i : Nat) := rawAt e.penalized i - rawAt e.registered.beacon i
def depositChange (i : Nat) := rawAt e.deposited i - rawAt e.penalized i
def settlementChange (i : Nat) := rawAt e.settled i - rawAt e.deposited i

private theorem exit_balances {u v : RingState preset} {idx : ValidatorIndex}
    (h : Ring.initiateValidatorExit config u idx = .ok v) : v.beacon.balances = u.beacon.balances := by
  unfold Ring.initiateValidatorExit at h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  split at h
  · cases h; rfl
  obtain ⟨⟨mid, _⟩, churn, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, _, h⟩ := bind_ok_iff.mp h
  obtain ⟨_, set, h⟩ := bind_ok_iff.mp h
  cases h
  have set' := mapError_ok_iff.mp set
  rw [setValidator_eq_setValidatorAt] at set'
  obtain ⟨_, rfl⟩ := setValidatorAt_ok set'
  unfold computeExitEpochAndUpdateChurn at churn
  simp only [bind_ok_iff] at churn
  obtain ⟨_, _, _, _, ⟨_, _⟩, _, h⟩ := churn
  cases h; rfl

private theorem registry_balances {u v : RingState preset}
    (h : Ring.processRegistryUpdates config u = .ok v) : v.beacon.balances = u.beacon.balances := by
  unfold Ring.processRegistryUpdates at h
  obtain ⟨_, _, fold⟩ := bind_ok_iff.mp h
  refine foldlM_ok_invariant (fun s : RingState preset => s.beacon.balances = u.beacon.balances)
    (fun s _ out prev step => ?_) rfl fold
  obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
  split at step
  · obtain ⟨_, _, step⟩ := bind_ok_iff.mp step
    obtain ⟨_, set, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨_, rfl⟩ := setValidatorAt_ok (mapError_ok_iff.mp set)
    exact prev
  split at step
  · obtain ⟨_, _, exit⟩ := bind_ok_iff.mp step
    exact (exit_balances exit).trans prev
  split at step
  · obtain ⟨_, set, step⟩ := bind_ok_iff.mp step
    cases step
    obtain ⟨_, rfl⟩ := setValidatorAt_ok (mapError_ok_iff.mp set)
    exact prev
  cases step; exact prev

/-- Telescoping identity for the measured ledger. It records settlement rather than booking
and replays the supplied reward arrays; it gives no independent bound on either or on blocks. -/
theorem classified (i : Nat) (opening before : Gwei) (inside : i < e.start.validators.data.size)
    (read : e.start.balances.data[i]? = some before) :
    (rawAt e.paid i - (opening.toNat : Int)).toNat =
      (e.blockChange i opening + e.rewardChange i before + e.slashingChange i +
        e.depositChange i + e.settlementChange i).toNat := by
  have rewards := (foldlM_applyAllDeltas_balances e.rewardsOk i).1 inside
  rw [read] at rewards
  have registry := registry_balances e.registryOk
  have payments := e.paymentsOk
  simp only [processBuilderPendingPayments, bind_ok_iff, pure, Except.pure, Except.ok.injEq]
    at payments
  obtain ⟨_, _, hp⟩ := payments
  have paid : e.paid.balances = e.settled.balances := by rw [← hp]
  unfold blockChange rewardChange slashingChange depositChange settlementChange rawAt
  simp only [paid, registry, rewards, read, Option.map_some, Option.getD_some]
  congr 1
  omega

#print axioms classified

end EpochCredits

/-- After booking, only positive raw-balance changes can increase the opening maximum. -/
theorem departing_le_plain (m : Nat) (within : m ≤ n) :
    (d.effective m).toNat ≤ max (d.effective 0).toNat (d.raw 0).toNat +
      ((List.range m).map fun t => (d.raw (t+1)).toNat - (d.raw t).toNat).sum := by
  suffices h : max (d.effective m).toNat (d.raw m).toNat ≤ _ from
    Nat.le_trans (Nat.le_max_left ..) h
  induction m with
  | zero => simp
  | succ t ih =>
    have ht : t < n := by omega
    have before := ih (by omega)
    have eb := updatedEffectiveBalance_le_max (d.updated t ht)
    have raw := Nat.le_max_right (d.effective t).toNat (d.raw t).toNat
    have eff := Nat.le_max_left (d.effective t).toNat (d.raw t).toNat
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    omega

#print axioms departing_le_plain

/-- Substitute the measured ledger for every raw gain through departure. `closing` links
the consolidation and builder-payment output to the balance used by the effective update. -/
theorem departing_le_classified {config : Config} {checks : SignatureChecks} (m : Nat)
    (within : m ≤ n) (i : Nat) (epochs : Nat → EpochCredits preset config checks)
    (before : Nat → Gwei) (inside : ∀ t < m, i < (epochs t).start.validators.data.size)
    (read : ∀ t < m, (epochs t).start.balances.data[i]? = some (before t))
    (closing : ∀ t < m, (epochs t).paid.balances.data[i]? = some (d.raw (t+1))) :
    (d.effective m).toNat ≤ max (d.effective 0).toNat (d.raw 0).toNat +
      ((List.range m).map fun t =>
        let e := epochs t
        (e.blockChange i (d.raw t) + e.rewardChange i (before t) + e.slashingChange i +
          e.depositChange i + e.settlementChange i).toNat).sum := by
  apply Nat.le_trans (d.departing_le_plain m within)
  apply Nat.le_of_eq
  congr 2
  apply List.map_congr_left
  intro t ht
  have lt := List.mem_range.mp ht
  simpa only [EpochCredits.rawAt, closing t lt, Option.getD_some, Int.toNat_sub] using
    (epochs t).classified i (d.raw t) (before t) (inside t lt) (read t lt)

#print axioms departing_le_classified

end DepartureTrace
end EthLib.Consensus.Ring
