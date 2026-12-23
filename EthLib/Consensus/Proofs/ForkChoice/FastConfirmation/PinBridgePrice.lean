module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinPartialQueue
import EthLib.Consensus.Proofs.Transition.Totality.Bound
import EthLib.Consensus.Proofs.Transition.ActiveKept
import EthLib.Consensus.Proofs.StakeFall.CapFloor
import Batteries.Data.UInt

/-!
# The isolated partial-payment component of the bridge price

The origin maximum and a payment floor bound the effective-price fall across a PQ run.

The payment floor remains an input here; this does not discharge the complete ledger bridge.
-/

@[expose] public section

namespace EthLib.Consensus.Models.Network.PinBridge

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- Without balance increases, the effective balance stays below the origin maximum. -/
theorem effective_le_origin_max {fork : Fork} {fin split : BeaconState preset fork}
    (run : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩) (holds : Invariant fin)
    (i : Nat) (inside : i < fin.validators.data.size)
    (noIncrease : ∀ m (pre : Run config checks ⟨fork, fin⟩ m)
      (post : Run config checks m ⟨fork, split⟩), pre.append post = run →
        actualBalanceAt m i ≤ actualBalanceAt ⟨fork, fin⟩ i) :
    effectiveAt ⟨fork, split⟩ i ≤
      max (effectiveAt ⟨fork, fin⟩ i) (actualBalanceAt ⟨fork, fin⟩ i) := by
  rcases run.effective_origin holds (.inl (Nat.le_refl _)) i inside with same |
    ⟨m, pre, post, joined, same, funded⟩
  · rw [same]
    exact Nat.le_max_left _ _
  · rw [same]
    exact funded.trans ((noIncrease m pre post joined).trans (Nat.le_max_right _ _))

/-- From PQ a cap stays above a floor of the balances, unless it starts below that floor.

An owner can lower a cap, but not below the balance.

Every cap on the path is at least the lesser of the starting cap and the balance floor. -/
theorem min_cap_floor_on_balance_path {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) {i : Nat}
    (inside : i < x.state.validators.data.size) {floor : Nat}
    (funded : ∀ p ∈ run.balancePath, floor ≤ actualBalanceAt p i) :
    ∀ p ∈ run.balancePath, min (capAt x i) floor ≤ capAt p i := by
  intro p member
  -- From PQ a slot step runs no upgrade, so every state of the path is a state of the run.
  obtain ⟨pre, post, joined⟩ : ∃ (pre : Run config checks x p) (post : Run config checks p y),
      run = pre.append post := by
    rcases run.mem_balancePath_split member with
      split | ⟨q, n, rq, ok, rest, adv, joined, -, rfl, upgraded⟩
    · exact split
    · have late : .pq ≤ q.fork := Nat.le_trans pq (fork_le_of_chainSteps rq.chainSteps)
      have same := processUpgrades_eq_of_pq (forked := ⟨q.fork, adv⟩) late upgraded
      subst same
      exact ⟨rq.snoc (.slot ok), rest, joined⟩
  refine pre.min_cap_floor_le pq inside fun m before after cut => funded m ?_
  rw [joined, ← cut, Run.balancePath_append, Run.balancePath_append]
  exact List.mem_append_left _
    (List.mem_append_left _ (List.mem_of_getLast? before.balancePath_ends.2))

/-- A funded PQ run loses at most payment, origin deficit and one increment minus one Gwei. -/
theorem effective_loss_le_of_payment_floor {fork : Fork} {split last : BeaconState preset fork}
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (pq : .pq ≤ fork) (i : Nat)
    -- The effective balance is within the cap at the split.
    --
    -- From Izar an owner can break this, by lowering the cap before the split.
    (capped : effectiveAt ⟨fork, split⟩ i ≤ capAt ⟨fork, split⟩ i)
    (v : Validator) (found : split.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (originEffective originBalance payment : Nat)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (upper : effectiveAt ⟨fork, split⟩ i ≤ max originEffective originBalance)
    (funded : ∀ p ∈ run.balancePath, originBalance - payment ≤ actualBalanceAt p i) :
    effectiveAt ⟨fork, split⟩ i - effectiveAt ⟨fork, last⟩ i ≤
      payment + (originEffective - originBalance) +
        (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) := by
  -- Round a reference below both the split price and the remaining payment balance.
  let amount := min (effectiveAt ⟨fork, split⟩ i) (originBalance - payment)
  let rounded := amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT.toNat
  have inside : i < split.validators.data.size := (Array.getElem?_eq_some_iff.mp found).1
  have effective : effectiveAt ⟨fork, split⟩ i = v.effectiveBalance.toNat := by
    simp [effectiveAt, found]
  have small : rounded < 2 ^ 64 := by
    have := v.effectiveBalance.toNat_lt
    dsimp [rounded, amount]
    omega
  let reference : Gwei := rounded.toUInt64
  have value : reference.toNat = rounded := by
    dsimp [reference]
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' small]
  have aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by
    rw [value]
    dsimp [rounded]
    have division := Nat.mod_add_div amount preset.EFFECTIVE_BALANCE_INCREMENT.toNat
    have eq : amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT.toNat =
        preset.EFFECTIVE_BALANCE_INCREMENT.toNat *
          (amount / preset.EFFECTIVE_BALANCE_INCREMENT.toNat) := by omega
    rw [eq, Nat.mul_mod_right]
  have bound := run.effectiveAt_ge_of_balanceFloor i v found activated reference aligned
    (fun p hp => by
      have floor := funded p hp
      rw [value]
      dsimp [rounded, amount]
      omega)
    (by rw [value]; dsimp [rounded, amount]; omega)
  -- A cap on the path stays above the balances that the payment leaves.
  have lower : reference.toNat ≤ effectiveAt ⟨fork, last⟩ i := by
    rcases bound with low | ⟨p, member, low⟩
    · exact low
    · have kept := min_cap_floor_on_balance_path run pq inside funded p member
      rw [value]
      dsimp [rounded, amount]
      omega
  rw [value] at lower
  have remainder := Nat.mod_lt amount increment
  dsimp [rounded, amount] at lower remainder
  clear bound aligned value reference small effective funded run found activated capped pq inside
  clear rounded amount
  omega

/-- With no payment or above-band deficit, a constant actual balance cannot lower the price. -/
theorem effective_kept_of_constant_balance {fork : Fork} {split last : BeaconState preset fork}
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (pq : .pq ≤ fork) (holds : Invariant split) (i : Nat)
    (capped : effectiveAt ⟨fork, split⟩ i ≤ capAt ⟨fork, split⟩ i)
    (v : Validator) (found : split.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (aligned : effectiveAt ⟨fork, split⟩ i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (originEffective originBalance : Nat)
    (upper : effectiveAt ⟨fork, split⟩ i ≤ max originEffective originBalance)
    (deficit : originEffective - originBalance ≤ preset.downwardBand)
    (constant : ∀ p ∈ run.balancePath, actualBalanceAt p i = originBalance)
    -- The downward band is less than an increment, and each cap is a whole number of increments.
    --
    -- So a cap lowered to the balance is still at least the effective balance.
    (band : preset.downwardBand < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (whole : ∀ p ∈ run.balancePath,
      capAt p i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0) :
    effectiveAt ⟨fork, split⟩ i ≤ effectiveAt ⟨fork, last⟩ i := by
  have result := run.effectiveAt_ge_of_noEscape holds i v found activated aligned
    (fun p hp => by rw [constant p hp]; omega)
    (fun p q sub high _ => by
      have hp : p ∈ run.balancePath := sub.subset (by simp)
      have hq : q ∈ run.balancePath := sub.subset (by simp)
      rw [constant p hp] at high
      rw [constant q hq]
      omega)
  rcases result with lower | ⟨p, member, low⟩
  · exact lower
  · have kept := min_cap_floor_on_balance_path run pq (Array.getElem?_eq_some_iff.mp found).1
      (fun q hq => (constant q hq).ge) p member
    -- The cap and the effective balance differ by a whole number of increments.
    have divides := Nat.dvd_sub (Nat.dvd_of_mod_eq_zero aligned)
      (Nat.dvd_of_mod_eq_zero (whole p member))
    have step := Nat.le_of_dvd (Nat.sub_pos_of_lt low) divides
    omega

/-- The isolated payment-floor bound can read the due amount from the finalized queue. -/
theorem effective_loss_le_due_of_payment_floor {fork : Fork}
    {fin split last : BeaconState preset fork}
    (toSplit : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (pq : .pq ≤ fork) (i : ValidatorIndex)
    (capped : effectiveAt ⟨fork, split⟩ i.toNat ≤ capAt ⟨fork, split⟩ i.toNat)
    (v : Validator) (found : split.validators.data[i.toNat]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (cutoff : Nat)
    (short : cutoff < (getCurrentEpoch fin).toNat +
      config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (endpoint : (getCurrentEpoch last).toNat ≤ cutoff)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (upper : effectiveAt ⟨fork, split⟩ i.toNat ≤
      max (effectiveAt ⟨fork, fin⟩ i.toNat) (actualBalanceAt ⟨fork, fin⟩ i.toNat))
    (funded : ∀ p ∈ run.balancePath,
      actualBalanceAt ⟨fork, fin⟩ i.toNat - (toSplit.append run).pinPartialPaid i ≤
        actualBalanceAt p i.toNat) :
    effectiveAt ⟨fork, split⟩ i.toNat - effectiveAt ⟨fork, last⟩ i.toNat ≤
      PinPartialQueue.dueAmount cutoff i
        (fin.pendingPartialWithdrawals (Nat.le_trans (by decide) pq)).data.toList +
        (effectiveAt ⟨fork, fin⟩ i.toNat - actualBalanceAt ⟨fork, fin⟩ i.toNat) +
        (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) := by
  have paid := (toSplit.append run).pinPartialPaid_le_due_of_pq pq cutoff short endpoint i
  have loss := effective_loss_le_of_payment_floor run pq i.toNat capped v found activated
    (effectiveAt ⟨fork, fin⟩ i.toNat) (actualBalanceAt ⟨fork, fin⟩ i.toNat)
    ((toSplit.append run).pinPartialPaid i) increment upper funded
  exact loss.trans (Nat.add_le_add_right (Nat.add_le_add_right paid _) _)

end EthLib.Consensus.Models.Network.PinBridge
