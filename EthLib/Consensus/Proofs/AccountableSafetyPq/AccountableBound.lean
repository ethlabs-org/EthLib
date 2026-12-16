module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowExits
public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalance
import EthLib.Consensus.Proofs.Transition.FinalizedEpoch

/-!
# Direct accountable safety at PQ with an a priori core drift

It reduces the bound to the per-tail core membership law and a core balance law.

`accountableDriftBoundPq` then proves it at `coreBalanceBudget`, since both laws are proved.

pq-orbit-swarm task 374 restates it on the drift-weighted membership budget of task 380.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The per-tail core membership law for a membership budget.

`CoreMembershipLawPq` is it at `coreMembershipBudgetPq`; `CoreMembershipLawPqNet`, at the net. -/
def CoreMembershipLawPqWith (budget : ForkedBeaconState preset → Nat → Nat) : Prop :=
  ∀ {g x u : ForkedBeaconState preset}
  (shared : Run config checks g x) (tail : Run config checks x u) (high : Nat),
  Genesis (config := config) (checks := checks) g → CapOrder preset → RingWindow preset →
  ExitChurnOrder config → RingStakeFits config preset → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  ¬ LegacyKeyCollision shared.legacyKeys → PqInSharedPrefix x →
  (getCurrentEpoch u.state).toNat ≤ high + 1 →
    coreMembershipDrift tail ≤
      budget x high + openingRotation x + 2 * pinCarryExcess (config := config) x.state

/-- The a priori core drift of a window for a membership budget and a balance budget. -/
noncomputable def coreDriftWith (budget balance : ForkedBeaconState preset → Nat → Nat)
    (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  budget x high + balance x high

/-- The a priori accountable-safety statement from PQ, for a membership and a balance budget.

`AccountableDriftBoundPq` is it at `coreMembershipBudgetPq`. -/
def AccountableDriftBoundPqWith (budget balance : ForkedBeaconState preset → Nat → Nat) : Prop :=
  ∀ {g x a b : ForkedBeaconState preset}
  -- Two runs extend a common run from a genesis state `g` to `x`.
  (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b),
  -- The preset meets the parameters of the source bound, and `g` is a genesis state.
  Parameters preset → Genesis (config := config) (checks := checks) g →
  -- The preset orders its caps, and from PQ its ring window holds.
  CapOrder preset → RingWindow preset →
  -- The departure queues obey their churn order, and the stake fits.
  ExitChurnOrder config → RingStakeFits config preset →
  -- The band, the withdrawal delays and two slots an epoch, as every concrete form discharges.
  preset.IncrementWithinUpwardBand → config.UpgradeDelayFits →
  1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  -- The registry at `x` has room up to one epoch past the finalized epoch of `b`.
  AnchorRegistryRoom preset x.state (b.state.finalizedCheckpoint.epoch + 1) →
  -- The upgrade to PQ is in the shared prefix.
  PqInSharedPrefix x →
  -- `x` is at most one epoch past the finalized epoch of `b`.
  (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
  -- Both runs keep enough stake to the finalized epoch of `b`.
  EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat →
  EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat →
  -- The finalized epoch of `a` is at most that of `b`, and the two checkpoints conflict.
  a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch →
  Conflict (shared.append left) (shared.append right)
    a.state.finalizedCheckpoint b.state.finalizedCheckpoint →
    (Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          2 * coreDriftWith budget balance x b.state.finalizedCheckpoint.epoch.toNat +
          -- The opening rotation at `x` is observed: slashings before `x` can fund it.
          2 * openingRotation x +
          -- What `x`'s queues carry above the PQ churns, at the law's weight 2, doubled.
          4 * pinCarryExcess (config := config) x.state +
          -- The balance charges each tail observes, until task 459 prices them a priori.
          2 * max (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat left)
            (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat right) ∨
      -- Otherwise the hash objects of the two runs contain hash evidence.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    -- Or two keys of the prefix derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision shared.legacyKeys

/-- The a priori core drift of a window: the membership budget and a balance budget. -/
noncomputable def coreDrift (balance : ForkedBeaconState preset → Nat → Nat)
    (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  coreMembershipBudgetPq (config := config) x high + balance x high

/-- The a priori accountable-safety statement from PQ, for a balance budget.

The unslashed core stake at `x` is at most three times the accountable stake, plus four terms.

They are the core drift, and the opening rotation observed at `x`.

The third is what `x`'s queues carry above the PQ churns, at twice the membership weight 2.

The fourth is the balance charges each tail observes, until pq-orbit-swarm task 459 prices them. -/
def AccountableDriftBoundPq (balance : ForkedBeaconState preset → Nat → Nat) : Prop :=
  ∀ {g x a b : ForkedBeaconState preset}
  -- Two runs extend a common run from a genesis state `g` to `x`.
  (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b),
  -- The preset meets the parameters of the source bound, and `g` is a genesis state.
  Parameters preset → Genesis (config := config) (checks := checks) g →
  -- The preset orders its caps, and from PQ its ring window holds.
  CapOrder preset → RingWindow preset →
  -- The departure queues obey their churn order, and the stake fits.
  ExitChurnOrder config → RingStakeFits config preset →
  -- The band, the withdrawal delays and two slots an epoch, as every concrete form discharges.
  preset.IncrementWithinUpwardBand → config.UpgradeDelayFits →
  1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  -- The registry at `x` has room up to one epoch past the finalized epoch of `b`.
  AnchorRegistryRoom preset x.state (b.state.finalizedCheckpoint.epoch + 1) →
  -- The upgrade to PQ is in the shared prefix.
  PqInSharedPrefix x →
  -- `x` is at most one epoch past the finalized epoch of `b`.
  (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1 →
  -- Both runs keep enough stake to the finalized epoch of `b`.
  EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat →
  EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat →
  -- The finalized epoch of `a` is at most that of `b`, and the two checkpoints conflict.
  a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch →
  Conflict (shared.append left) (shared.append right)
    a.state.finalizedCheckpoint b.state.finalizedCheckpoint →
    (Models.stake (effectiveWeight x.state) (refKeys x.state) ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          2 * coreDrift (config := config) balance x b.state.finalizedCheckpoint.epoch.toNat +
          -- The opening rotation at `x` is observed: slashings before `x` can fund it.
          2 * openingRotation x +
          -- What `x`'s queues carry above the PQ churns, at the law's weight 2, doubled.
          4 * pinCarryExcess (config := config) x.state +
          -- The balance charges each tail observes, until task 459 prices them a priori.
          2 * max (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat left)
            (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat right) ∨
      -- Otherwise the hash objects of the two runs contain hash evidence.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    -- Or two keys of the prefix derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision shared.legacyKeys

/-- A tail's observed drift is at most the core drift, the opening, the carry and its charges.

The core drift is read at any membership budget whose law holds. -/
theorem derivedDrift_le_coreDriftWith {budget balance : ForkedBeaconState preset → Nat → Nat}
    (membership : CoreMembershipLawPqWith (preset := preset) (config := config) (checks := checks)
      budget)
    (balances : CoreBalanceLaw (config := config) (checks := checks) balance)
    {g x y : ForkedBeaconState preset} (shared : Run config checks g x)
    (tail : Run config checks x y) (high : Nat)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (ring : RingWindow preset) (order : ExitChurnOrder config) (fits : RingStakeFits config preset)
    (bands : preset.IncrementWithinUpwardBand) (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {horizon : Epoch}
    (room : AnchorRegistryRoom preset x.state horizon) (inHorizon : high + 1 ≤ horizon.toNat)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (upgraded : PqInSharedPrefix x) (start : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    derivedDrift high tail ≤
      coreDriftWith budget balance x high + openingRotation x +
        2 * pinCarryExcess (config := config) x.state + derivedBalanceCharges high tail := by
  refine derivedDrift_le_of_prefixes high start
    (fun pre => coreDriftWith budget balance x high + openingRotation x +
      2 * pinCarryExcess (config := config) x.state + derivedBalanceCharges high pre)
    (fun pre step _ => Nat.add_le_add_left (derivedBalanceCharges_le_snoc high pre step) _)
    (fun pre _ within => ?_) tail
  -- Each prefix splits into its membership and balance parts, and each fits its law.
  have split := stateDrift_le_coreMembershipDrift_add pre
  have member :=
    membership shared pre high genesis caps ring order fits twoSlots keys upgraded within
  have balanced := balances shared pre high genesis caps ring bands delays withdrawDelay twoSlots
    horizon room inHorizon keys upgraded within
  have charged := balanceChargesAt_le_derived high pre within
  unfold coreDriftWith
  omega

/-- The a priori bound from PQ follows from a membership law and a balance law. -/
theorem accountableDriftBoundPqWith_of_laws {budget balance : ForkedBeaconState preset → Nat → Nat}
    (membership : CoreMembershipLawPqWith (preset := preset) (config := config) (checks := checks)
      budget)
    (balances : CoreBalanceLaw (config := config) (checks := checks) balance) :
    AccountableDriftBoundPqWith (config := config) (checks := checks) budget balance := by
  intro g x a b shared left right parameters genesis caps window order fits bands delays
    withdrawDelay twoSlots room upgraded start enoughA enoughB ordered conflict
  -- A collision of the prefix's legacy keys is the bound's last alternative.
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases accountable_safety shared left right parameters genesis (fun _ => upgraded) enoughA
    enoughB ordered conflict with evidence | collision
  · rcases evidence with bound | hashes
    · -- The horizon `fin(b) + 1` does not overflow: `fin(b)` is at most `b`'s current epoch.
      have finLe := UInt64.le_iff_toNat_le.mp
        ((shared.append right).finalized_le_currentEpoch genesis.invariant)
      have notFar := getCurrentEpoch_succ_lt_farFuture twoSlots b.state
      have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
      have inHorizon : b.state.finalizedCheckpoint.epoch.toNat + 1 ≤
          (b.state.finalizedCheckpoint.epoch + 1).toNat := by
        rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
      -- Each tail's observed drift fits the core drift, the opening, the carry and its charges.
      have onLeft := derivedDrift_le_coreDriftWith membership balances shared left _ genesis caps
        window order fits bands delays withdrawDelay twoSlots room inHorizon keys upgraded start
      have onRight := derivedDrift_le_coreDriftWith membership balances shared right _ genesis caps
        window order fits bands delays withdrawDelay twoSlots room inHorizon keys upgraded start
      have chargesLe := le_max_left
        (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat right)
      have chargesRe := le_max_right
        (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat right)
      have both : max (derivedDrift b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedDrift b.state.finalizedCheckpoint.epoch.toNat right) ≤
          coreDriftWith budget balance x b.state.finalizedCheckpoint.epoch.toNat +
            openingRotation x + 2 * pinCarryExcess (config := config) x.state +
            max (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat left)
              (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat right) :=
        max_le (by omega) (by omega)
      exact .inl (.inl (by omega))
    · exact .inl (.inr hashes)
  · exact .inr collision

/-- A tail's observed drift is at most the core drift, the opening, the carry and its charges. -/
theorem derivedDrift_le_coreDrift {balance : ForkedBeaconState preset → Nat → Nat}
    (membership : CoreMembershipLawPq (preset := preset) (config := config) (checks := checks))
    (balances : CoreBalanceLaw (config := config) (checks := checks) balance)
    {g x y : ForkedBeaconState preset} (shared : Run config checks g x)
    (tail : Run config checks x y) (high : Nat)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (ring : RingWindow preset) (order : ExitChurnOrder config) (fits : RingStakeFits config preset)
    (bands : preset.IncrementWithinUpwardBand) (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat) {horizon : Epoch}
    (room : AnchorRegistryRoom preset x.state horizon) (inHorizon : high + 1 ≤ horizon.toNat)
    (keys : ¬ LegacyKeyCollision shared.legacyKeys)
    (upgraded : PqInSharedPrefix x) (start : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    derivedDrift high tail ≤
      coreDrift (config := config) balance x high + openingRotation x +
        2 * pinCarryExcess (config := config) x.state + derivedBalanceCharges high tail :=
  derivedDrift_le_coreDriftWith (budget := coreMembershipBudgetPq (config := config))
    membership balances shared tail high genesis caps ring order fits bands delays withdrawDelay
    twoSlots room inHorizon keys upgraded start

/-- The a priori bound from PQ follows from the membership law and a balance law. -/
theorem accountableDriftBoundPq_of_laws {balance : ForkedBeaconState preset → Nat → Nat}
    (membership : CoreMembershipLawPq (preset := preset) (config := config) (checks := checks))
    (balances : CoreBalanceLaw (config := config) (checks := checks) balance) :
    AccountableDriftBoundPq (config := config) (checks := checks) balance :=
  accountableDriftBoundPqWith_of_laws (budget := coreMembershipBudgetPq (config := config))
    membership balances

/-- The a priori bound from PQ at the observed balance budget, from the membership law alone. -/
theorem accountableDriftBoundPq_of_membership
    (membership : CoreMembershipLawPq (preset := preset) (config := config) (checks := checks)) :
    AccountableDriftBoundPq (preset := preset) (config := config) (checks := checks)
      coreBalanceBudget :=
  accountableDriftBoundPq_of_laws membership coreBalanceLaw

/-- **Direct accountable safety from PQ** at the observed balance budget, with no open law.

Both laws are proved: `coreMembershipLawPq` (pq-orbit-swarm task 380) and `coreBalanceLaw` (381). -/
theorem accountableDriftBoundPq :
    AccountableDriftBoundPq (preset := preset) (config := config) (checks := checks)
      coreBalanceBudget :=
  accountableDriftBoundPq_of_membership coreMembershipLawPq

/-- **Direct accountable safety from PQ at the net membership budget.**

Each departure churn counts from its queue's opening epoch: `coreMembershipLawPqNet`. -/
theorem accountableDriftBoundPqNet :
    AccountableDriftBoundPqWith (preset := preset) (config := config) (checks := checks)
      (coreMembershipBudgetPqNet (config := config)) coreBalanceBudget :=
  accountableDriftBoundPqWith_of_laws coreMembershipLawPqNet coreBalanceLaw

end EthLib.Consensus.DirectSafety
