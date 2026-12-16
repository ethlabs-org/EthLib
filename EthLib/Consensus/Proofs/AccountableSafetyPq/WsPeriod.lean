module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.AccountableBound
public import EthLib.Consensus.Proofs.Transition.FfgStake
public import EthLib.Consensus.Proofs.WeakSubjectivity

/-!
# The weak subjectivity period at PQ under the drift bound

It compares `compute_weak_subjectivity_period` at PQ with `accountableDriftBoundPq`.

This is pq-orbit-swarm task 415.

The reference set is the current core, and the total is the core's stake.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- The stake of the slashed keys of a state's current FFG voters, observed there.

At PQ these are the slashed members of the current core. -/
noncomputable def slashedRefStake {fork : Fork} (s : BeaconState preset fork) : Nat := by
  classical
  exact Models.stake (effectiveWeight s) ((justificationKeys s).filter (SlashedAt s ·))

/-- **The core total is at most the reference stake, the slashed core stake and one increment.**

`getTotalCoreBalance` sums the current core's effective balances, and is at least one increment.

With distinct keys that sum is the stake of the core's keys, unslashed or slashed. -/
theorem totalCore_le_refKeys {fork : Fork} (pq : .pq ≤ fork) {s : BeaconState preset fork}
    (unique : PubkeysDistinct s) {total : Gwei} (computed : getTotalCoreBalance s pq = .ok total) :
    total.toNat ≤ Models.stake (effectiveWeight s) (refKeys s) + slashedRefStake s +
      preset.EFFECTIVE_BALANCE_INCREMENT.toNat := by
  classical
  unfold getTotalCoreBalance at computed
  cases read : getAttestingSet s pq (getCurrentEpoch s) with
  | error e => simp [read, bind, Except.bind] at computed
  | ok current =>
    simp only [read, bind, Except.bind] at computed
    obtain ⟨inside, -, value⟩ := getTotalBalance_ok_iff_stake.mp computed
    -- The current core's keys weigh what its positions do.
    have voters : justificationVoters s (getCurrentEpoch s) = current.core.data.toList := by
      unfold justificationVoters
      simp only [pq, ↓reduceDIte, read]
    have weight := keys_weight s current.core.data.toList unique inside
    have sum :
        Models.stake (fun index => balanceAt s index.toNat) current.core.data.toList.toFinset =
        Models.stake (effectiveWeight s) (justificationKeys s) := by
      unfold justificationKeys
      rw [voters, weight]
      unfold Models.stake balanceAt
      rfl
    -- The core's keys split into the unslashed ones, `refKeys s`, and the slashed ones.
    have split : Models.stake (effectiveWeight s) (justificationKeys s) =
        Models.stake (effectiveWeight s) (refKeys s) + slashedRefStake s := by
      unfold Models.stake refKeys slashedRefStake Models.stake
      rw [add_comm]
      exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    rw [value]
    omega


/-- How far the capped-ring departure rates exceed a checkpoint's weighted churn, six times it.

The drift budget charges `6 · pinExitChurn + 4 · pinConsolidationChurn` per window epoch.

The period pays `6 · churn` per epoch of churn, so the excess is the churn-variation term. -/
def churnShortfall (config : Config) (preset : Preset) (churn : Nat) : Nat :=
  6 * pinExitChurn config preset + 4 * pinConsolidationChurn config preset - 6 * churn

/-- The charges of the PQ weak subjectivity bound, each a named term.

The churn-variation term is the shortfall over the window epochs, at the churn read at `x`.

The opening terms are those of the drift bound.

They are the entry bank, the queue overshoots, the queued core exits and the balance budget.

They add the opening rotation, the carried excess and the tail charges.

The core total adds the slashed core stake at `x` and one increment, by `totalCore_le_refKeys`. -/
noncomputable def wsChargesPq (x : ForkedBeaconState preset) (high churn : Nat)
    {a b : ForkedBeaconState preset} (left : Run config checks x a)
    (right : Run config checks x b) : Nat :=
  windowEpochs x high * churnShortfall config preset churn +
    2 * coreEntryBankAt x + 8 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
    4 * windowQueuedCoreExitStake x high + 2 * coreBalanceBudget x high +
    2 * openingRotation x + 4 * pinCarryExcess (config := config) x.state +
    2 * max (derivedBalanceCharges high left) (derivedBalanceCharges high right) +
    slashedRefStake x.state + preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- **Accountable safety at PQ over the weak subjectivity period's churn epochs.**

Take the drift bound's premises, and the period computed at the shared state `x`.

Let the conflict be finalized within the period's churn epochs past `x`.

Then the decayed share of the core total is at most the accountable stake and `wsChargesPq`. -/
theorem accountable_safety_of_wsPeriodPq {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis (config := config) (checks := checks) g)
    (caps : CapOrder preset) (window : RingWindow preset) (order : ExitChurnOrder config)
    (fits : RingStakeFits config preset) (bands : preset.IncrementWithinUpwardBand)
    (delays : config.UpgradeDelayFits)
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    (room : AnchorRegistryRoom preset x.state (b.state.finalizedCheckpoint.epoch + 1))
    (upgraded : PqInSharedPrefix x)
    (start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {total churn period : UInt64}
    (core : getTotalCoreBalance x.state upgraded = .ok total)
    (rate : gloasWeightedChurn config x.state = .ok churn)
    (computed : computeWeakSubjectivityPeriodGloas config x.state = .ok period)
    (within : windowEpochs x b.state.finalizedCheckpoint.epoch.toNat ≤
      period.toNat - config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat) :
    ((100 - 3 * SAFETY_DECAY.toNat) * total.toNat ≤
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          100 * wsChargesPq (config := config) x b.state.finalizedCheckpoint.epoch.toNat
            churn.toNat left right ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases accountableDriftBoundPq (config := config) (checks := checks) shared left right
    parameters genesis caps window order fits bands delays withdrawDelay twoSlots room upgraded
    start enoughA enoughB ordered conflict with bound | collision
  · rcases bound with drift | hashes
    · refine .inl (.inl ?_)
      -- The core total is the reference stake, the slashed core stake and at most one increment.
      have unique := Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis keys
      have totalLe := totalCore_le_refKeys upgraded unique core
      -- The period's churn epochs pay at most a twentieth of the total, at the churn read at `x`.
      obtain ⟨total', churn', balanceOk, rateOk, periodOk⟩ :=
        computeWeakSubjectivityPeriodGloas_eq_ok_iff.mp computed
      have pq : .pq ≤ x.fork := upgraded
      simp only [wsBalance, pq, ↓reduceDIte, core, Except.ok.injEq] at balanceOk
      rw [rate, Except.ok.injEq] at rateOk
      subst total' churn'
      have decay := churn_le_of_balanceChurnPeriod_eq_ok periodOk
      have ten : SAFETY_DECAY.toNat = 10 := rfl
      rw [ten] at decay ⊢
      unfold coreDrift coreMembershipBudgetPq at drift
      unfold wsChargesPq
      -- The window's churn at `x` is at most the period's.
      set W := windowEpochs x b.state.finalizedCheckpoint.epoch.toNat
      set e := pinExitChurn config preset
      set k := pinConsolidationChurn config preset
      set c := churn.toNat
      have windowChurn := Nat.mul_le_mul_right c within
      -- The capped rates over the window are the checkpoint's churn plus the shortfall.
      have rates : W * (6 * e + 4 * k) ≤ W * churnShortfall config preset c + 6 * (W * c) := by
        have split : 6 * e + 4 * k ≤ churnShortfall config preset c + 6 * c := by
          unfold churnShortfall
          omega
        calc W * (6 * e + 4 * k) ≤ W * (churnShortfall config preset c + 6 * c) :=
              Nat.mul_le_mul_left W split
          _ = W * churnShortfall config preset c + 6 * (W * c) := by ring
      have exitRate : W * (6 * e + 4 * k) = 6 * (W * e) + 4 * (W * k) := by ring
      have pairRate : W * (e + k) = W * e + W * k := by ring
      omega
    · exact .inl (.inr hashes)
  · exact .inr collision

end EthLib.Consensus.DirectSafety
