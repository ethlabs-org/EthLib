module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.AccountableBound
public import EthLib.Consensus.Proofs.AccountableSafetyPq.StakeCeiling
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


/-- From PQ a state with sized attesting sets has at most `CORE_SIZE` reference keys.

The reference keys are keys of the current core's positions. -/
theorem card_refKeys_le {fork : Fork} (pq : .pq ≤ fork) {s : BeaconState preset fork}
    (sized : AttestingSetsSized config s) : (refKeys s).card ≤ config.CORE_SIZE.toNat := by
  classical
  refine (Finset.card_filter_le _ _).trans ?_
  unfold justificationKeys keysAt justificationVoters
  simp only [pq, ↓reduceDIte]
  cases read : getAttestingSet s pq (getCurrentEpoch s) with
  | error e => simp
  | ok current =>
    refine (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans ?_)
    simpa using (sized pq _ current read).1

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
    2 * coreEntryBankAt x + 8 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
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


/-! ## Mainnet figures

The first reference state is a capped ring: a full core and orbit at 2,048 ETH, 16,777,216 ETH.

The second has a full core at 2,048 ETH and an orbit at 32 ETH: 14,712,832 ETH active.

The core total is 14,680,064 ETH in both. -/

/-- At an active total of 16,777,216 ETH the weighted churn is 853.333333332 ETH.

The exit and core entry churn is 512 ETH, activation 256 ETH and consolidation 256 ETH. -/
theorem gloasWeightedChurn_capped {fork : Fork} (pq : .pq ≤ fork)
    {s : BeaconState Preset.mainnet fork}
    (active : getTotalActiveBalance s = .ok (16777216 * 10 ^ 9)) :
    gloasWeightedChurn Config.mainnet s = .ok 853333333332 := by
  unfold gloasWeightedChurn getExitChurnLimit getActivationChurnLimit getConsolidationChurnLimit
    getCoreEntryChurnLimit getExitChurnLimit
  have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  simp only [active, pq, gloas, ↓reduceIte]
  rfl

/-- At an active total of 14,712,832 ETH the weighted churn is 758.333333332 ETH.

The exit and core entry churn is 449 ETH, activation 256 ETH and consolidation 224 ETH. -/
theorem gloasWeightedChurn_orbit32 {fork : Fork} (pq : .pq ≤ fork)
    {s : BeaconState Preset.mainnet fork}
    (active : getTotalActiveBalance s = .ok (14712832 * 10 ^ 9)) :
    gloasWeightedChurn Config.mainnet s = .ok 758333333332 := by
  unfold gloasWeightedChurn getExitChurnLimit getActivationChurnLimit getConsolidationChurnLimit
    getCoreEntryChurnLimit getExitChurnLimit
  have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  simp only [active, pq, gloas, ↓reduceIte]
  rfl

/-- At a core total of 14,680,064 ETH the period is 1,116 epochs, or 1,223 with a 32 ETH orbit.

That is 860 and 967 epochs of churn. -/
theorem balanceChurnPeriod_mainnet :
    balanceChurnPeriod Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY (14680064 * 10 ^ 9)
        853333333332 = .ok 1116 ∧
      balanceChurnPeriod Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY (14680064 * 10 ^ 9)
        758333333332 = .ok 1223 :=
  ⟨rfl, rfl⟩

/-- On mainnet the churn-variation term vanishes exactly from a churn of 682.666666667 ETH.

There six times the churn reaches 4,096 ETH. -/
theorem churnShortfall_mainnet_eq_zero (c : Nat) :
    churnShortfall Config.mainnet Preset.mainnet c = 0 ↔ 682666666667 ≤ c := by
  unfold churnShortfall
  rw [pinExitChurn_mainnet, pinConsolidationChurn_mainnet]
  omega

/-- At both reference states the churn-variation term is zero.

Six times the churn is 5,120 ETH and 4,549.999999992 ETH, against 4,096 ETH. -/
theorem churnShortfall_mainnet_reference :
    churnShortfall Config.mainnet Preset.mainnet 853333333332 = 0 ∧
      churnShortfall Config.mainnet Preset.mainnet 758333333332 = 0 :=
  ⟨(churnShortfall_mainnet_eq_zero _).mpr (by decide),
    (churnShortfall_mainnet_eq_zero _).mpr (by decide)⟩

/-! ## The direct reading of the drift bound over a window -/

/-- The fixed charges of the direct reading over `W` window epochs.

They are the departure rates over the window and 14 maximal balances, for the overshoots and bank.

They add the window term of a full core, counted four times, and one increment.

`accountable_share_direct` proves the reading; the mainnet shares evaluate it. -/
def directChargesPq (config : Config) (preset : Preset) (W : Nat) : Nat :=
  W * (6 * pinExitChurn config preset + 4 * pinConsolidationChurn config preset) +
    14 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    4 * (StakeFall.windowTerm preset * config.CORE_SIZE.toNat) +
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- The observed terms of the direct reading, at their weights.

Four times: the queued core exits, the carried excess and the opening deficit.

Twice: the opening rotation and the larger tail balance charges. Once: the slashed core stake. -/
noncomputable def directObservedPq (x : ForkedBeaconState preset) (high : Nat)
    {a b : ForkedBeaconState preset} (left : Run config checks x a)
    (right : Run config checks x b) : Nat :=
  4 * windowQueuedCoreExitStake x high + 2 * openingRotation x +
    4 * pinCarryExcess (config := config) x.state + 4 * openingDeficit x +
    2 * max (derivedBalanceCharges high left) (derivedBalanceCharges high right) +
    slashedRefStake x.state

/-- The fixed charges of the direct reading at the net budget, for a window from `x` to `high + 1`.

The entry churn counts every window epoch; each departure churn counts from its queue's opening.

The other charges are those of `directChargesPq`. -/
def directChargesPqNet (config : Config) (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  windowEpochs x high * (2 * pinExitChurn config preset) +
    (high + 2 - openExitEpoch x) * (4 * pinExitChurn config preset) +
    (high + 2 - openConsolidationEpoch x) * (4 * pinConsolidationChurn config preset) +
    14 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    4 * (StakeFall.windowTerm preset * config.CORE_SIZE.toNat) +
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- **The net charges are at most the direct charges over the window.**

Each queue opens after `x`'s epoch, so it counts at most `windowEpochs` epochs. -/
theorem directChargesPqNet_le (x : ForkedBeaconState preset) (high : Nat) :
    directChargesPqNet config x high ≤ directChargesPq config preset (windowEpochs x high) := by
  have exitLe : high + 2 - openExitEpoch x ≤ windowEpochs x high := by
    unfold openExitEpoch windowEpochs
    split <;> omega
  have consolidationLe : high + 2 - openConsolidationEpoch x ≤ windowEpochs x high := by
    unfold openConsolidationEpoch windowEpochs
    split <;> omega
  have e := Nat.mul_le_mul_right (4 * pinExitChurn config preset) exitLe
  have k := Nat.mul_le_mul_right (4 * pinConsolidationChurn config preset) consolidationLe
  unfold directChargesPqNet directChargesPq
  have split : windowEpochs x high *
      (6 * pinExitChurn config preset + 4 * pinConsolidationChurn config preset) =
      windowEpochs x high * (2 * pinExitChurn config preset) +
        windowEpochs x high * (4 * pinExitChurn config preset) +
        windowEpochs x high * (4 * pinConsolidationChurn config preset) := by ring
  omega

/-- **The core total is at most three times the accountable stake and the net charges.**

This is `accountableDriftBoundPqNet`, read directly, with each departure churn from its opening.

The entry bank is at its bound from genesis, and the core holds at most `CORE_SIZE` keys.

The core total meets the reference stake by `totalCore_le_refKeys`. -/
private theorem accountable_share_direct_net_pinCoreTotal {g x a b : ForkedBeaconState preset}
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
    {total : UInt64} (core : getTotalCoreBalance x.state upgraded = .ok total) :
    (total.toNat ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          directChargesPqNet config x b.state.finalizedCheckpoint.epoch.toNat +
          directObservedPq (config := config) x b.state.finalizedCheckpoint.epoch.toNat left
            right ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases accountableDriftBoundPqNet (config := config) (checks := checks) shared left right
    parameters genesis caps window order fits bands delays withdrawDelay twoSlots room upgraded
    start enoughA enoughB ordered conflict with bound | collision
  · rcases bound with drift | hashes
    · refine .inl (.inl ?_)
      have unique := Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis keys
      have totalLe := totalCore_le_refKeys upgraded unique core
      have early : g.fork < .pq := by rw [genesis.phase0]; decide
      -- The entry bank is at most three maximal balances from genesis.
      have bank : coreEntryBankAt x ≤ 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        have pq : .pq ≤ x.fork := upgraded
        unfold coreEntryBankAt
        simp only [pq, ↓reduceDIte]
        exact (shared.coreEntryWithin caps genesis).le upgraded
      -- The core holds at most `CORE_SIZE` reference keys.
      have card := card_refKeys_le (config := config) upgraded
        (shared.attestingSetsSized_of_lt early)
      have cards := Nat.mul_le_mul_left (StakeFall.windowTerm preset) card
      unfold coreDriftWith coreMembershipBudgetPqNet coreBalanceBudget at drift
      unfold directChargesPqNet directObservedPq
      set W := windowEpochs x b.state.finalizedCheckpoint.epoch.toNat
      set nE := b.state.finalizedCheckpoint.epoch.toNat + 2 - openExitEpoch x
      set nC := b.state.finalizedCheckpoint.epoch.toNat + 2 - openConsolidationEpoch x
      have entries : W * (2 * pinExitChurn config preset) =
          2 * (W * pinExitChurn config preset) := by ring
      have exits : nE * (4 * pinExitChurn config preset) =
          4 * (nE * pinExitChurn config preset) := by ring
      have consolidations : nC * (4 * pinConsolidationChurn config preset) =
          4 * (nC * pinConsolidationChurn config preset) := by ring
      omega
    · exact .inl (.inr hashes)
  · exact .inr collision

/-- **The core total is at most three times the accountable stake and the named charges.**

This is `accountableDriftBoundPq` over any window of `W` epochs, read directly.

It uses the full ring capacity for the fixed-window certificates. -/
theorem accountable_share_direct_pinCoreTotal {g x a b : ForkedBeaconState preset}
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
    {total : UInt64} (core : getTotalCoreBalance x.state upgraded = .ok total) :
    (total.toNat ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          directChargesPq config preset (windowEpochs x b.state.finalizedCheckpoint.epoch.toNat) +
          directObservedPq (config := config) x b.state.finalizedCheckpoint.epoch.toNat left
            right ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  have le := directChargesPqNet_le (config := config) x b.state.finalizedCheckpoint.epoch.toNat
  rcases accountable_share_direct_net_pinCoreTotal shared left right parameters genesis caps window
    order fits bands delays withdrawDelay twoSlots room upgraded start enoughA enoughB ordered
    conflict core
    with bound | collision
  · rcases bound with drift | hashes
    · exact .inl (.inl (by omega))
    · exact .inl (.inr hashes)
  · exact .inr collision

/-- The fixed charges of the direct reading over `W` epochs, with the churns at a ceiling `A`. -/
def directChargesPqAt (config : Config) (preset : Preset) (W : Nat) (A : Gwei) : Nat :=
  W * (6 * exitCapAt config preset A + 4 * consolidationCapAt config preset A) +
    14 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    4 * (StakeFall.windowTerm preset * config.CORE_SIZE.toNat) +
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- At the ceiling `pinCoreTotal` the charges are `directChargesPq`. -/
theorem directChargesPqAt_pinCoreTotal (W : Nat) :
    directChargesPqAt config preset W (pinCoreTotal config preset) =
      directChargesPq config preset W := rfl

/-- The observed terms of the direct reading at a ceiling `A`, with the carry read at `A`. -/
noncomputable def directObservedPqAt (x : ForkedBeaconState preset) (high : Nat) (A : Gwei)
    {a b : ForkedBeaconState preset} (left : Run config checks x a)
    (right : Run config checks x b) : Nat :=
  4 * windowQueuedCoreExitStake x high + 2 * openingRotation x +
    4 * queueCarryExcess (exitCapAt config preset A) (consolidationCapAt config preset A)
      x.state + 4 * openingDeficit x +
    2 * max (derivedBalanceCharges high left) (derivedBalanceCharges high right) +
    slashedRefStake x.state

/-- At the ceiling `pinCoreTotal` the observed terms are `directObservedPq`. -/
theorem directObservedPqAt_pinCoreTotal (x : ForkedBeaconState preset) (high : Nat)
    {a b : ForkedBeaconState preset} (left : Run config checks x a)
    (right : Run config checks x b) :
    directObservedPqAt (config := config) x high (pinCoreTotal config preset) left right =
      directObservedPq (config := config) x high left right := rfl

/-- **At a ceiling `A`, the core total is at most three times the accountable stake and charges.**

It is `accountable_share_direct` with the departure churns and the carry read at `A`.

`A` bounds each tail's window, and stays a premise until pq-orbit-swarm task 459. -/
theorem accountable_share_directAt {g x a b : ForkedBeaconState preset}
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
    {total : UInt64} (core : getTotalCoreBalance x.state upgraded = .ok total)
    (A : Gwei) (ceilingLeft : WindowCeiling left b.state.finalizedCheckpoint.epoch.toNat A)
    (ceilingRight : WindowCeiling right b.state.finalizedCheckpoint.epoch.toNat A) :
    (total.toNat ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          directChargesPqAt config preset
            (windowEpochs x b.state.finalizedCheckpoint.epoch.toNat) A +
          directObservedPqAt (config := config) x b.state.finalizedCheckpoint.epoch.toNat A left
            right ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases accountableDriftBoundPqAt (config := config) (checks := checks) shared left right
    parameters genesis caps window order fits bands delays withdrawDelay twoSlots room upgraded
    start enoughA enoughB ordered conflict A ceilingLeft ceilingRight with bound | collision
  · rcases bound with drift | hashes
    · refine .inl (.inl ?_)
      have unique := Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis keys
      have totalLe := totalCore_le_refKeys upgraded unique core
      have early : g.fork < .pq := by rw [genesis.phase0]; decide
      -- The entry bank is at most three maximal balances from genesis.
      have bank : coreEntryBankAt x ≤ 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        have pq : .pq ≤ x.fork := upgraded
        unfold coreEntryBankAt
        simp only [pq, ↓reduceDIte]
        exact (shared.coreEntryWithin caps genesis).le upgraded
      -- The core holds at most `CORE_SIZE` reference keys.
      have card := card_refKeys_le (config := config) upgraded
        (shared.attestingSetsSized_of_lt early)
      have cards := Nat.mul_le_mul_left (StakeFall.windowTerm preset) card
      unfold coreMembershipBudgetPqAt coreBalanceBudget at drift
      unfold directChargesPqAt directObservedPqAt
      set W := windowEpochs x b.state.finalizedCheckpoint.epoch.toNat
      have rates : W * (6 * exitCapAt config preset A + 4 * consolidationCapAt config preset A) =
          6 * (W * exitCapAt config preset A) + 4 * (W * consolidationCapAt config preset A) := by
        ring
      have pair : W * (exitCapAt config preset A + consolidationCapAt config preset A) =
          W * exitCapAt config preset A + W * consolidationCapAt config preset A := by ring
      omega
    · exact .inl (.inr hashes)
  · exact .inr collision

/-- The fixed charges of the direct reading at the net budget, with the churns at a ceiling `A`. -/
def directChargesPqNetAt (config : Config) (x : ForkedBeaconState preset) (high : Nat)
    (A : Gwei) : Nat :=
  windowEpochs x high * (2 * exitCapAt config preset A) +
    (high + 2 - openExitEpoch x) * (4 * exitCapAt config preset A) +
    (high + 2 - openConsolidationEpoch x) * (4 * consolidationCapAt config preset A) +
    14 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    4 * (StakeFall.windowTerm preset * config.CORE_SIZE.toNat) +
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- At the ceiling `pinCoreTotal` the charges are `directChargesPqNet`. -/
theorem directChargesPqNetAt_pinCoreTotal (x : ForkedBeaconState preset) (high : Nat) :
    directChargesPqNetAt config x high (pinCoreTotal config preset) =
      directChargesPqNet config x high := rfl

/-- **At a ceiling `A`, the core total fits three times the accountable stake and the net charges.**

It is `accountable_share_direct_net` with the churns and the carry read at `A`.

`A` bounds each tail's window, and stays a premise until pq-orbit-swarm task 459. -/
theorem accountable_share_direct_netAt {g x a b : ForkedBeaconState preset}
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
    {total : UInt64} (core : getTotalCoreBalance x.state upgraded = .ok total)
    (A : Gwei) (ceilingLeft : WindowCeiling left b.state.finalizedCheckpoint.epoch.toNat A)
    (ceilingRight : WindowCeiling right b.state.finalizedCheckpoint.epoch.toNat A) :
    (total.toNat ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          directChargesPqNetAt config x b.state.finalizedCheckpoint.epoch.toNat A +
          directObservedPqAt (config := config) x b.state.finalizedCheckpoint.epoch.toNat A left
            right ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases accountableDriftBoundPqNetAt (config := config) (checks := checks) shared left right
    parameters genesis caps window order fits bands delays withdrawDelay twoSlots room upgraded
    start enoughA enoughB ordered conflict A ceilingLeft ceilingRight with bound | collision
  · rcases bound with drift | hashes
    · refine .inl (.inl ?_)
      have unique := Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis keys
      have totalLe := totalCore_le_refKeys upgraded unique core
      have early : g.fork < .pq := by rw [genesis.phase0]; decide
      -- The entry bank is at most three maximal balances from genesis.
      have bank : coreEntryBankAt x ≤ 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        have pq : .pq ≤ x.fork := upgraded
        unfold coreEntryBankAt
        simp only [pq, ↓reduceDIte]
        exact (shared.coreEntryWithin caps genesis).le upgraded
      -- The core holds at most `CORE_SIZE` reference keys.
      have card := card_refKeys_le (config := config) upgraded
        (shared.attestingSetsSized_of_lt early)
      have cards := Nat.mul_le_mul_left (StakeFall.windowTerm preset) card
      unfold coreMembershipBudgetPqNetAt coreBalanceBudget at drift
      unfold directChargesPqNetAt directObservedPqAt
      set W := windowEpochs x b.state.finalizedCheckpoint.epoch.toNat
      set nE := b.state.finalizedCheckpoint.epoch.toNat + 2 - openExitEpoch x
      set nC := b.state.finalizedCheckpoint.epoch.toNat + 2 - openConsolidationEpoch x
      have entries : W * (2 * exitCapAt config preset A) =
          2 * (W * exitCapAt config preset A) := by ring
      have exits : nE * (4 * exitCapAt config preset A) =
          4 * (nE * exitCapAt config preset A) := by ring
      have consolidations : nC * (4 * consolidationCapAt config preset A) =
          4 * (nC * consolidationCapAt config preset A) := by ring
      omega
    · exact .inl (.inr hashes)
  · exact .inr collision


/-- Price both tails at the same ceiling from the shared state and the later finalization epoch.

`stakeCeilingAt` uses the full ring capacity if no stake up to that capacity covers its own growth.

This can happen when the opening stake fills the ring or the window is too long. -/
theorem accountable_share_direct {g x a b : ForkedBeaconState preset}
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
    {total : UInt64} (core : getTotalCoreBalance x.state upgraded = .ok total) :
    (total.toNat ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          directChargesPqAt config preset (windowEpochs x b.state.finalizedCheckpoint.epoch.toNat)
            (stakeCeilingAt config x b.state.finalizedCheckpoint.epoch.toNat) +
          directObservedPqAt (config := config) x b.state.finalizedCheckpoint.epoch.toNat
            (stakeCeilingAt config x b.state.finalizedCheckpoint.epoch.toNat) left right ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys :=
  accountable_share_directAt shared left right parameters genesis caps window order fits bands
    delays withdrawDelay twoSlots room upgraded start enoughA enoughB ordered conflict core _
    (windowCeiling_stakeCeilingAt genesis caps fits upgraded shared left _)
    (windowCeiling_stakeCeilingAt genesis caps fits upgraded shared right _)

/-- Use the same stake ceiling on both tails and charge each departure queue from its opening. -/
theorem accountable_share_direct_net {g x a b : ForkedBeaconState preset}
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
    {total : UInt64} (core : getTotalCoreBalance x.state upgraded = .ok total) :
    (total.toNat ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          directChargesPqNetAt config x b.state.finalizedCheckpoint.epoch.toNat
            (stakeCeilingAt config x b.state.finalizedCheckpoint.epoch.toNat) +
          directObservedPqAt (config := config) x b.state.finalizedCheckpoint.epoch.toNat
            (stakeCeilingAt config x b.state.finalizedCheckpoint.epoch.toNat) left right ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys :=
  accountable_share_direct_netAt shared left right parameters genesis caps window order fits bands
    delays withdrawDelay twoSlots room upgraded start enoughA enoughB ordered conflict core _
    (windowCeiling_stakeCeilingAt genesis caps fits upgraded shared left _)
    (windowCeiling_stakeCeilingAt genesis caps fits upgraded shared right _)

/-! ## Mainnet figures of the two readings

Each is built from `Config.mainnet` and `Preset.mainnet`, with `W` the period less the delay. -/

/-- The mainnet core at its cap: `CORE_SIZE` maximal balances, 14,680,064 ETH. -/
def capCoreMainnet : Nat :=
  Config.mainnet.CORE_SIZE.toNat * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat

/-- The churn epochs of the two reference periods, 860 and 967. -/
def wsWindowsMainnet : Nat × Nat :=
  (1116 - Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat,
    1223 - Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)

/-- **The direct reading over the churn epochs, before the observed terms.**

At a capped ring, 860 epochs leave at least 25.17% of the core's 14,680,064 ETH accountable.

With a 32 ETH orbit, 967 epochs leave at least 24.17%.

Both exceed the 23.33% that a 10% decay asks. -/
theorem directShare_mainnet :
    2517 * (3 * capCoreMainnet) ≤
        10000 * (capCoreMainnet - directChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.1) ∧
      10000 * (capCoreMainnet - directChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.1) < 2518 * (3 * capCoreMainnet) ∧
      2417 * (3 * capCoreMainnet) ≤
        10000 * (capCoreMainnet - directChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.2) ∧
      10000 * (capCoreMainnet - directChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.2) < 2418 * (3 * capCoreMainnet) := by
  decide

/-- **Over the full period the direct reading falls below 23.33%.**

At a capped ring, 1,116 epochs leave 22.79%; with a 32 ETH orbit, 1,223 epochs leave 21.79%.

The drift bound charges a key when it leaves the core, not when it becomes withdrawable.

So these are gaps in what is proved, not shown failures. -/
theorem directShare_fullPeriod_mainnet :
    2279 * (3 * capCoreMainnet) ≤
        10000 * (capCoreMainnet - directChargesPq Config.mainnet Preset.mainnet 1116) ∧
      10000 * (capCoreMainnet - directChargesPq Config.mainnet Preset.mainnet 1116) <
        2280 * (3 * capCoreMainnet) ∧
      2179 * (3 * capCoreMainnet) ≤
        10000 * (capCoreMainnet - directChargesPq Config.mainnet Preset.mainnet 1223) ∧
      10000 * (capCoreMainnet - directChargesPq Config.mainnet Preset.mainnet 1223) <
        2180 * (3 * capCoreMainnet) ∧
      3 * (10000 * (capCoreMainnet - directChargesPq Config.mainnet Preset.mainnet 1116)) <
        7 * 10000 * capCoreMainnet := by
  decide

/-- **The period theorem's own reading: about 23.17% at a capped ring, below 23.33%.**

With the churn-variation term at zero, `wsChargesPq` keeps only its fixed charges.

They are those of `directChargesPq` at zero epochs: 71,681 ETH.

`(70 · C − 100 · charges) / (300 · C)` is then 23.17%.

The fixed charges keep it below 7/30. -/
theorem periodShare_mainnet :
    2317 * (300 * capCoreMainnet) ≤
        10000 * (70 * capCoreMainnet - 100 * directChargesPq Config.mainnet Preset.mainnet 0) ∧
      10000 * (70 * capCoreMainnet - 100 * directChargesPq Config.mainnet Preset.mainnet 0) <
        2318 * (300 * capCoreMainnet) ∧
      30 * (70 * capCoreMainnet - 100 * directChargesPq Config.mainnet Preset.mainnet 0) <
        7 * (300 * capCoreMainnet) := by
  decide

/-- **The heavy-orbit control, at a capped ring with zero turnover.**

The orbit's 2,097,152 ETH is over 7.5% of the 14,680,064 ETH core: the first conjunct.

So the old `change` premise fails there (`weakSubjectivityChange_not_of_heavyOrbit`).

The new charge reads the orbit only through the churn, and its churn term is zero there.

Its other terms read core keys at `x` or the tails; at zero turnover only the budgets remain. -/
theorem wsHeavyOrbit_control :
    3 * (Config.mainnet.CORE_SIZE.toNat * 2048) <
        40 * (Config.mainnet.ORBIT_SIZE.toNat * 2048) ∧
      churnShortfall Config.mainnet Preset.mainnet 853333333332 = 0 :=
  ⟨by decide, churnShortfall_mainnet_reference.1⟩

/-! ## The churn at a ceiling on the attesting stake (pq-orbit-swarm task 484)

The drift budget reads its departure churns at a ceiling `A` on the attesting stake.

At `A = pinCoreTotal` each reading is the one above. -/

/-- How far the departure rates at a ceiling `A` exceed a checkpoint's weighted churn, six times. -/
def churnShortfallAt (config : Config) (preset : Preset) (A : Gwei) (churn : Nat) : Nat :=
  6 * exitCapAt config preset A + 4 * consolidationCapAt config preset A - 6 * churn

/-- At the ceiling `pinCoreTotal` the shortfall is `churnShortfall`. -/
theorem churnShortfallAt_pinCoreTotal (churn : Nat) :
    churnShortfallAt config preset (pinCoreTotal config preset) churn =
      churnShortfall config preset churn := rfl

end EthLib.Consensus.DirectSafety
