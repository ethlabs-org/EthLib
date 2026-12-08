module

public import EthLib.Consensus.Proofs.Transition.Totality.UnexitedStake

/-!
# Proofs: the deposit churn bounds what deposits add over a run

Each epoch the pending deposits credit at most the churn of the epoch plus the carry left from the
last one, and leave the rest as the new carry.

Blocks, slots, upgrades and the other epoch stages keep the carry.

So over a run the deposits credit at most the starting carry plus one churn for each epoch.

The churn is at most a cap of the configuration: the activation churn limit from Gloas, and the
activation and exit churn limit before it.
-/

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {fork : Base.Fork}

/-- The largest deposit churn of one epoch, at any fork. -/
def Config.depositChurnCap (config : Config) : Nat :=
  max config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS.toNat
    config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT.toNat

/-- On mainnet the deposit churn cap is 256 ETH. -/
theorem Config.depositChurnCap_mainnet : Config.mainnet.depositChurnCap = 256000000000 := by
  decide

/-- The deposit churn of an epoch is at most the cap of the configuration. -/
theorem depositChurnLimit_le {config : Config} {state : BeaconState preset fork} {churn : Gwei}
    (computed : depositChurnLimit config state = .ok churn) :
    churn.toNat ≤ config.depositChurnCap := by
  unfold depositChurnLimit at computed
  unfold Config.depositChurnCap
  split at computed
  · unfold getActivationChurnLimit at computed
    rw [bind_ok_iff] at computed
    obtain ⟨exit, -, done⟩ := computed
    simp only [pure, Except.pure, Except.ok.injEq] at done
    subst done
    have := UInt64.le_iff_toNat_le.mp (Std.min_le_left (a :=
      config.MAX_PER_EPOCH_ACTIVATION_CHURN_LIMIT_GLOAS) (b := exit))
    omega
  · unfold getActivationExitChurnLimit at computed
    rw [bind_ok_iff] at computed
    obtain ⟨balance, -, done⟩ := computed
    simp only [pure, Except.pure, Except.ok.injEq] at done
    subst done
    have := UInt64.le_iff_toNat_le.mp (Std.min_le_left (a :=
      config.MAX_PER_EPOCH_ACTIVATION_EXIT_CHURN_LIMIT) (b := balance))
    omega

/-- Over a run of epochs, the deposits credit at most the starting carry plus the churns.

`processed k` and `churn k` are the credit and the churn of epoch `k`. `carryIn k` is the carry
that epoch `k` reads, and `carryOut k` the carry it leaves, which the next epoch reads. -/
theorem sum_processed_le (processed churn carryIn carryOut : Nat → Nat)
    (pass : ∀ k, processed k + carryOut k ≤ carryIn k + churn k)
    (kept : ∀ k, carryIn (k + 1) = carryOut k) :
    ∀ n, ((List.range n).map processed).sum + carryIn n ≤
      carryIn 0 + ((List.range n).map churn).sum := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have := pass n
    have := kept n
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil] at ih ⊢
    omega

/-- With each churn at most the cap, the deposits of `n` epochs credit at most the starting carry
plus `n` caps. -/
theorem sum_processed_le_cap {config : Config} (processed churn carryIn carryOut : Nat → Nat)
    (pass : ∀ k, processed k + carryOut k ≤ carryIn k + churn k)
    (kept : ∀ k, carryIn (k + 1) = carryOut k)
    (capped : ∀ k, churn k ≤ config.depositChurnCap) (n : Nat) :
    ((List.range n).map processed).sum ≤ carryIn 0 + n * config.depositChurnCap := by
  have total := sum_processed_le processed churn carryIn carryOut pass kept n
  have each : ((List.range n).map churn).sum ≤
      ((List.range n).map fun _ => config.depositChurnCap).sum :=
    sum_map_le_sum_map fun k _ => capped k
  simp only [List.map_const', List.sum_replicate, List.length_range,
    show ∀ n a : Nat, n • a = n * a from fun _ _ => rfl] at each
  omega

end EthLib.Consensus
