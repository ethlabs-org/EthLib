module

public import EthLib.Consensus.Proofs.Transition.EffectiveKept
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinPartialQueue
import EthLib.Consensus.Proofs.Transition.Totality.Bound
import EthLib.Consensus.Proofs.Transition.ValidatorCaps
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

/-- From PQ the cap cannot fall, including at the state inside a slot step before its upgrades.

The sweep thresholds at the start must be floored. -/
theorem cap_le_on_balance_path {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (caps : CapOrder preset) (pq : .pq ≤ x.fork)
    (floored : SweepThresholdsFloored x.state) {i : Nat} {v : Validator}
    (found : x.state.validators.data[i]? = some v) :
    ∀ p ∈ run.balancePath, (withdrawalMaxEffectiveBalance preset x.fork v).toNat ≤ capAt p i := by
  intro p member
  rcases run.mem_balancePath_split member with
    ⟨rp, rest, _⟩ | ⟨q, n, rq, ok, rest, adv, _, advanced, rfl, _⟩
  · obtain ⟨w, read, mono⟩ := rp.withdrawalMax_mono_of_pq caps pq floored i v found
    simpa [capAt, read] using UInt64.le_iff_toNat_le.mp mono
  · obtain ⟨w, read, mono⟩ := rq.withdrawalMax_mono_of_pq caps pq floored i v found
    obtain ⟨z, readZ, mono'⟩ :=
      Internal.withdrawalMaxEffectiveBalance_advanceSlot caps
        (rq.sweepThresholdsFloored_of_pq caps pq floored) advanced i w read
    simpa [capAt, readZ] using UInt64.le_iff_toNat_le.mp (UInt64.le_trans mono mono')

private theorem reach_fork_le {x y : ForkedBeaconState preset}
    (reach : UpgradesReach config checks x y) : x.fork ≤ y.fork := by
  induction reach with
  | refl => exact Nat.le_refl _
  | @step start last next _ _ _ ih => exact Nat.le_trans (Nat.le_of_lt next.property) ih

/-- A run starting at PQ cannot cross the earlier reserve-merge upgrade. -/
private theorem not_reserve_on {x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) (i : Nat) : ¬ run.ReserveOn i := by
  rintro ⟨m, n, head, _, _, _, advanced, _, heze, reached, _, _⟩
  have low := Nat.le_trans pq (fork_le_of_chainSteps head.chainSteps)
  have high := reach_fork_le reached
  dsimp only at high
  have impossible : ¬ Fork.pq ≤ Fork.hegota := by decide
  exact impossible (Nat.le_trans low high)

-- Even an exited validator starts within its own cap, and that cap cannot fall.
private theorem effective_le_path_cap {g x y : ForkedBeaconState preset}
    (run : Run config checks x y) (pq : .pq ≤ x.fork) (caps : CapOrder preset)
    (genesis : Genesis config checks g) (history : Run config checks g x)
    {i : Nat} {v : Validator} (found : x.state.validators.data[i]? = some v)
    {p : ForkedBeaconState preset} (member : p ∈ run.balancePath) :
    effectiveAt x i ≤ capAt p i := by
  have cap := effectiveWithinThreshold history genesis caps pq v (Array.mem_of_getElem? found)
  have mono := cap_le_on_balance_path run caps pq
    (history.sweepThresholdsFloored genesis caps) found p member
  simpa [effectiveAt, found] using (UInt64.le_iff_toNat_le.mp cap).trans mono

/-- Start at a PQ state reached from genesis.

An aligned floor on the initial effective balance and all actual balances holds at the end. -/
theorem _root_.EthLib.Consensus.Run.effectiveAt_ge_of_balanceFloor_of_pq
    {g x y : ForkedBeaconState preset} (run : Run config checks x y)
    (pq : .pq ≤ x.fork) (caps : CapOrder preset) (genesis : Genesis config checks g)
    (history : Run config checks g x)
    (i : Nat) (v : Validator) (found : x.state.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH) (reference : Gwei)
    (aligned : reference.toNat % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (floor : ∀ p ∈ run.balancePath, reference.toNat ≤ actualBalanceAt p i)
    (previous : reference.toNat ≤ effectiveAt x i) :
    reference.toNat ≤ effectiveAt y i := by
  rcases run.effectiveAt_ge_of_balanceFloor i v found activated reference aligned floor previous
    (not_reserve_on run pq i) with reached | ⟨p, member, low⟩
  · exact reached
  · have cap := effective_le_path_cap run pq caps genesis history found member
    exact previous.trans (cap.trans low)

/-- A funded PQ run loses at most payment, origin deficit and one increment minus one Gwei. -/
theorem effective_loss_le_of_payment_floor_of_pq {fork : Fork}
    {split last : BeaconState preset fork}
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (pq : .pq ≤ fork) (caps : CapOrder preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (history : Run config checks g ⟨fork, split⟩)
    (i : Nat) (v : Validator) (found : split.validators.data[i]? = some v)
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
  have lower := run.effectiveAt_ge_of_balanceFloor_of_pq pq caps genesis history i v found
    activated reference aligned
    (fun p hp => by
      have floor := funded p hp
      rw [value]
      dsimp [rounded, amount]
      omega)
    (by rw [value]; dsimp [rounded, amount]; omega)
  rw [value] at lower
  have remainder := Nat.mod_lt amount increment
  dsimp [rounded, amount] at lower remainder
  clear aligned value reference small effective funded run found activated history caps pq
  clear rounded amount
  omega

/-- With no payment or above-band deficit, a constant actual balance cannot lower the price. -/
theorem effective_kept_of_constant_balance_of_pq {fork : Fork}
    {split last : BeaconState preset fork}
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (pq : .pq ≤ fork) (caps : CapOrder preset) (holds : Invariant split)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (history : Run config checks g ⟨fork, split⟩)
    (i : Nat) (v : Validator) (found : split.validators.data[i]? = some v)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (aligned : effectiveAt ⟨fork, split⟩ i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (originEffective originBalance : Nat)
    (upper : effectiveAt ⟨fork, split⟩ i ≤ max originEffective originBalance)
    (deficit : originEffective - originBalance ≤ preset.downwardBand)
    (constant : ∀ p ∈ run.balancePath, actualBalanceAt p i = originBalance) :
    effectiveAt ⟨fork, split⟩ i ≤ effectiveAt ⟨fork, last⟩ i := by
  have result := run.effectiveAt_ge_of_noEscape holds i v found activated aligned
    (fun p hp => by rw [constant p hp]; omega)
    (fun p q sub high _ => by
      have hp : p ∈ run.balancePath := sub.subset (by simp)
      have hq : q ∈ run.balancePath := sub.subset (by simp)
      rw [constant p hp] at high
      rw [constant q hq]
      omega)
  rcases result with lower | reserve | ⟨p, member, low⟩
  · exact lower
  · exact (not_reserve_on run pq i reserve).elim
  · have cap := effective_le_path_cap run pq caps genesis history found member
    exact absurd low (Nat.not_lt_of_le cap)

/-- The isolated payment-floor bound can read the due amount from the finalized queue. -/
theorem effective_loss_le_due_of_payment_floor_of_pq {fork : Fork}
    {fin split last : BeaconState preset fork}
    (toSplit : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (pq : .pq ≤ fork) (caps : CapOrder preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g ⟨fork, fin⟩)
    (i : ValidatorIndex) (v : Validator) (found : split.validators.data[i.toNat]? = some v)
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
  have loss := effective_loss_le_of_payment_floor_of_pq run pq caps genesis (history.append toSplit)
    i.toNat v found activated
    (effectiveAt ⟨fork, fin⟩ i.toNat) (actualBalanceAt ⟨fork, fin⟩ i.toNat)
    ((toSplit.append run).pinPartialPaid i) increment upper funded
  exact loss.trans (Nat.add_le_add_right (Nat.add_le_add_right paid _) _)

/-! ## The original statements for validators that have not exited -/

-- Keep the unused names `capsAligned` and `live` for callers that supply named arguments.
set_option linter.unusedVariables false in
/-- The payment bound with the original cap alignment and exit premises. -/
theorem effective_loss_le_of_payment_floor {fork : Fork} {split last : BeaconState preset fork}
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (pq : .pq ≤ fork) (caps : CapOrder preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g)
    (history : Run config checks g ⟨fork, split⟩)
    (capsAligned : MaxEffectiveBalancesAligned preset)
    (i : Nat) (v : Validator) (found : split.validators.data[i]? = some v)
    (live : v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch split < v.exitEpoch)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (originEffective originBalance payment : Nat)
    (increment : 0 < preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    (upper : effectiveAt ⟨fork, split⟩ i ≤ max originEffective originBalance)
    (funded : ∀ p ∈ run.balancePath, originBalance - payment ≤ actualBalanceAt p i) :
    effectiveAt ⟨fork, split⟩ i - effectiveAt ⟨fork, last⟩ i ≤
      payment + (originEffective - originBalance) +
        (preset.EFFECTIVE_BALANCE_INCREMENT.toNat - 1) := by
  exact effective_loss_le_of_payment_floor_of_pq run pq caps genesis history i v found activated
    originEffective originBalance payment increment upper funded

set_option linter.unusedVariables false in
/-- The constant-balance bound with the original cap alignment and exit premises. -/
theorem effective_kept_of_constant_balance {fork : Fork} {split last : BeaconState preset fork}
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (pq : .pq ≤ fork) (caps : CapOrder preset) (holds : Invariant split)
    {g : ForkedBeaconState preset} (genesis : Genesis config checks g)
    (history : Run config checks g ⟨fork, split⟩)
    (capsAligned : MaxEffectiveBalancesAligned preset)
    (i : Nat) (v : Validator) (found : split.validators.data[i]? = some v)
    (live : v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch split < v.exitEpoch)
    (activated : v.activationEpoch ≠ FAR_FUTURE_EPOCH)
    (aligned : effectiveAt ⟨fork, split⟩ i % preset.EFFECTIVE_BALANCE_INCREMENT.toNat = 0)
    (originEffective originBalance : Nat)
    (upper : effectiveAt ⟨fork, split⟩ i ≤ max originEffective originBalance)
    (deficit : originEffective - originBalance ≤ preset.downwardBand)
    (constant : ∀ p ∈ run.balancePath, actualBalanceAt p i = originBalance) :
    effectiveAt ⟨fork, split⟩ i ≤ effectiveAt ⟨fork, last⟩ i := by
  exact effective_kept_of_constant_balance_of_pq run pq caps holds genesis history i v found
    activated aligned originEffective originBalance upper deficit constant

set_option linter.unusedVariables false in
/-- The queue bound with the original cap alignment and exit premises. -/
theorem effective_loss_le_due_of_payment_floor {fork : Fork}
    {fin split last : BeaconState preset fork}
    (toSplit : Run config checks ⟨fork, fin⟩ ⟨fork, split⟩)
    (run : Run config checks ⟨fork, split⟩ ⟨fork, last⟩)
    (pq : .pq ≤ fork) (caps : CapOrder preset) {g : ForkedBeaconState preset}
    (genesis : Genesis config checks g) (history : Run config checks g ⟨fork, fin⟩)
    (capsAligned : MaxEffectiveBalancesAligned preset)
    (i : ValidatorIndex) (v : Validator) (found : split.validators.data[i.toNat]? = some v)
    (live : v.exitEpoch = FAR_FUTURE_EPOCH ∨ getCurrentEpoch split < v.exitEpoch)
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
  exact effective_loss_le_due_of_payment_floor_of_pq toSplit run pq caps genesis history i v
    found activated cutoff short endpoint increment upper funded

end EthLib.Consensus.Models.Network.PinBridge
