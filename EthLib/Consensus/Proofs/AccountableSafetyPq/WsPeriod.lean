module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.AccountableBound
public import EthLib.Consensus.Proofs.StakeGrowth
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
    (possessed : shared.RegistrationsPossessed)
    (caps : CapOrder preset) (raised : .izar ≤ x.fork →
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (order : ExitChurnOrder config)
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
    parameters genesis possessed
      caps raised window order fits bands delays withdrawDelay twoSlots room upgraded
    start enoughA enoughB ordered conflict with bound | collision
  · rcases bound with drift | hashes
    · refine .inl (.inl ?_)
      -- The core total is the reference stake, the slashed core stake and at most one increment.
      have unique := Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis possessed keys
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

/-- At a ring where every member holds 8,192 ETH the weighted churn is 3,157.333333332 ETH.

No such ring is expected on mainnet.

The exit and core entry churn is 2,048 ETH, activation 256 ETH and consolidation 1,024 ETH. -/
theorem gloasWeightedChurn_maxRing {fork : Fork} (pq : .pq ≤ fork)
    {s : BeaconState Preset.mainnet fork}
    (active : getTotalActiveBalance s = .ok (67108864 * 10 ^ 9)) :
    gloasWeightedChurn Config.mainnet s = .ok 3157333333332 := by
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

/-- On mainnet the churn-variation term vanishes exactly from a churn of 2,730.666666667 ETH.

There six times the churn reaches 16,384 ETH. -/
theorem churnShortfall_mainnet_eq_zero (c : Nat) :
    churnShortfall Config.mainnet Preset.mainnet c = 0 ↔ 2730666666667 ≤ c := by
  unfold churnShortfall
  rw [pinExitChurn_mainnet, pinConsolidationChurn_mainnet]
  omega

/-- **At both reference states the churn-variation term is not zero from Izar on.**

The period theorem `accountable_safety_of_wsPeriodPq` therefore no longer gets it for free there.

The general bound allows 2,048 ETH of exits and 1,024 ETH of consolidations in each epoch.

That charges 16,384 ETH an epoch, against 5,120 ETH and 4,550 ETH that the period pays.

The term is about 11,264 ETH an epoch with a full orbit, and 11,834 ETH with a 32 ETH orbit.

It is zero at a ring where every member holds 8,192 ETH, which is not expected on mainnet.

`churnShortfallAt_reference` gives the term at the churn of the actual stake. -/
theorem churnShortfall_mainnet_reference :
    churnShortfall Config.mainnet Preset.mainnet 853333333332 = 11264000000008 ∧
      churnShortfall Config.mainnet Preset.mainnet 758333333332 = 11834000000008 ∧
      churnShortfall Config.mainnet Preset.mainnet 3157333333332 = 0 := by
  unfold churnShortfall
  rw [pinExitChurn_mainnet, pinConsolidationChurn_mainnet]
  decide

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

Four times: the queued core exits, the carried excess, the opening deficit and the sweep excess.

Twice: the opening rotation and the larger tail balance charges. Once: the slashed core stake. -/
noncomputable def directObservedPq (x : ForkedBeaconState preset) (high : Nat)
    {a b : ForkedBeaconState preset} (left : Run config checks x a)
    (right : Run config checks x b) : Nat :=
  4 * windowQueuedCoreExitStake x high + 2 * openingRotation x +
    4 * pinCarryExcess (config := config) x.state + 4 * openingDeficit x +
    4 * openingSweepExcess x +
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
theorem accountable_share_direct_net {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis (config := config) (checks := checks) g)
    (possessed : shared.RegistrationsPossessed)
    (caps : CapOrder preset) (raised : .izar ≤ x.fork →
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (order : ExitChurnOrder config)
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
    parameters genesis possessed
      caps raised window order fits bands delays withdrawDelay twoSlots room upgraded
    start enoughA enoughB ordered conflict with bound | collision
  · rcases bound with drift | hashes
    · refine .inl (.inl ?_)
      have unique := Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis possessed keys
      have totalLe := totalCore_le_refKeys upgraded unique core
      have early : g.fork < .pq := by rw [genesis.phase0]; decide
      -- The entry bank is at most three maximal balances from genesis.
      have bank : coreEntryBankAt x ≤ 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        have pq : .pq ≤ x.fork := upgraded
        unfold coreEntryBankAt
        simp only [pq, ↓reduceDIte]
        exact (shared.coreEntryWithin caps genesis raised).le upgraded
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

It is `accountable_share_direct_net` with `directChargesPqNet_le`.

The accountable stake is weighed by the effective balances at `x`.

It is not the stake that a slashing can still take later.

`openingSweepExcess x` pays for a core key whose effective balance at `x` exceeds its maximum.

For example, a validator has a maximum of 4,009 ETH and an effective balance of 8,007 ETH at `x`.

Its balance is 8,007.16 ETH, so its sweep excess is 3,998.16 ETH.

A reward past 8,008.25 ETH updates its effective balance to 4,009 ETH.

It then falls by 3,998 ETH with no penalty and no partial withdrawal.

Each core key pays this excess once, at `x`, and later epochs add none.

An accepted sweep threshold covers the balance at that time.

So an excess that builds up after `x` needs debits, and the tail balance charges hold them.

It assumes nothing about the stake, so it reads the churns of the largest ring.

A core of 14,680,064 ETH then keeps only about 1% over 860 epochs. -/
theorem accountable_share_direct {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis (config := config) (checks := checks) g)
    (possessed : shared.RegistrationsPossessed)
    (caps : CapOrder preset) (raised : .izar ≤ x.fork →
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (order : ExitChurnOrder config)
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
  rcases accountable_share_direct_net shared left right parameters genesis possessed
    caps raised window order fits
    bands delays withdrawDelay twoSlots room upgraded start enoughA enoughB ordered conflict core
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
    4 * openingSweepExcess x +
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
    (possessed : shared.RegistrationsPossessed)
    (caps : CapOrder preset) (raised : .izar ≤ x.fork →
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (order : ExitChurnOrder config)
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
    parameters genesis possessed
      caps raised window order fits bands delays withdrawDelay twoSlots room upgraded
    start enoughA enoughB ordered conflict A ceilingLeft ceilingRight with bound | collision
  · rcases bound with drift | hashes
    · refine .inl (.inl ?_)
      have unique := Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis possessed keys
      have totalLe := totalCore_le_refKeys upgraded unique core
      have early : g.fork < .pq := by rw [genesis.phase0]; decide
      -- The entry bank is at most three maximal balances from genesis.
      have bank : coreEntryBankAt x ≤ 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        have pq : .pq ≤ x.fork := upgraded
        unfold coreEntryBankAt
        simp only [pq, ↓reduceDIte]
        exact (shared.coreEntryWithin caps genesis raised).le upgraded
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
    (possessed : shared.RegistrationsPossessed)
    (caps : CapOrder preset) (raised : .izar ≤ x.fork →
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    (window : RingWindow preset) (order : ExitChurnOrder config)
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
    parameters genesis possessed
      caps raised window order fits bands delays withdrawDelay twoSlots room upgraded
    start enoughA enoughB ordered conflict A ceilingLeft ceilingRight with bound | collision
  · rcases bound with drift | hashes
    · refine .inl (.inl ?_)
      have unique := Run.pubkeysDistinct_of_noLegacyKeyCollision shared genesis possessed keys
      have totalLe := totalCore_le_refKeys upgraded unique core
      have early : g.fork < .pq := by rw [genesis.phase0]; decide
      -- The entry bank is at most three maximal balances from genesis.
      have bank : coreEntryBankAt x ≤ 3 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        have pq : .pq ≤ x.fork := upgraded
        unfold coreEntryBankAt
        simp only [pq, ↓reduceDIte]
        exact (shared.coreEntryWithin caps genesis raised).le upgraded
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


/-! ## Mainnet figures of the two readings

Each is built from `Config.mainnet` and `Preset.mainnet`, with `W` the period less the delay. -/

/-- A mainnet core of `CORE_SIZE` members at 2,048 ETH each, 14,680,064 ETH.

From Izar a member can hold up to 8,192 ETH, so this is not the largest core. -/
def capCoreMainnet : Nat :=
  Config.mainnet.CORE_SIZE.toNat * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat

/-! ## The core of 14,680,064 ETH, with the churn of its own stake

These rows are the main example: 7,168 core members at 2,048 ETH each.

The candidates for the orbit hold 32 ETH each, and the rows vary their count.

The churns are read at `stakeCeiling` of what that state shows, not at the largest Izar ring.

**What is proved is the value of `stakeCeiling` for that observation.**

No theorem here shows that a run from such a state stays below it.

`windowCeiling_of_growth` gives that bound on a run, but two of its premises are still open.

`start` bounds the stake at the first state, and `grow` bounds every later total of the window.

So each row is arithmetic at a proved value of the ceiling, not a guarantee for a run. -/

/-- What the example state shows: a core of 14,680,064 ETH and `candidates` at 32 ETH each.

The entry budget is the largest that a run can carry, three maximal balances (`CoreEntryWithin`).

The inactivity scores, both queues and their carries, the unfunded rise and the core gap are zero.

The slashable stake is the core and the candidates. -/
def realCoreObserved (candidates : Nat) : StakeObserved where
  openingCore := capCoreMainnet
  latent := 0
  bank := 3 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat
  depositCarry := 0
  queuedConsolidations := 0
  consolidationCarry := 0
  slashable := capCoreMainnet + candidates * Preset.mainnet.MIN_ACTIVATION_BALANCE.toNat
  coreUnslashed := capCoreMainnet
  exitBacklog := 0
  coreGap := 0
  maxScore := 0
  candidates := candidates

/-- The ceiling on the attesting stake of the example state over `W` epochs. -/
noncomputable def realCoreCeiling (candidates W : Nat) : Gwei :=
  UInt64.ofNat (stakeCeiling Config.mainnet Preset.mainnet (realCoreObserved candidates) W)

/-- **The ceiling is `A` if the growth reaches `A` from zero and does not pass it.**

The iterates bound the ceiling from below, and a stake that the growth does not pass from above. -/
theorem realCoreCeiling_eq {candidates W A : Nat} (k : Nat)
    (reached : growthIter Config.mainnet Preset.mainnet (realCoreObserved candidates) W k = A)
    (held : stakeGrowth Config.mainnet Preset.mainnet (realCoreObserved candidates) W A ≤ A) :
    realCoreCeiling candidates W = UInt64.ofNat A := by
  have fits : ringCapacity Config.mainnet Preset.mainnet < 2 ^ 64 := by decide
  have below := growthIter_le_stakeCeiling (config := Config.mainnet) (preset := Preset.mainnet)
    (o := realCoreObserved candidates) (W := W) fits k
  rw [reached] at below
  have above := stakeCeiling_le_of_growth
    (Nat.le_trans below (stakeCeiling_le _ _ _ _)) held
  unfold realCoreCeiling
  rw [Nat.le_antisymm above below]

/-- Whether the direct charges over `W` epochs fit 30% of the core, at the example's own ceiling.

The observed terms are zero, and so are the tail balance charges. -/
def realCoreFits (candidates W : Nat) : Prop :=
  10 * directChargesPqAt Config.mainnet Preset.mainnet W (realCoreCeiling candidates W) ≤
    3 * capCoreMainnet

/-- **The core of 14,680,064 ETH keeps 23.33% over 641 to 708 epochs, at its own ceiling.**

| Orbit candidates | Epochs | Ceiling | Exit churn | Consolidation churn |
| ---: | ---: | ---: | ---: | ---: |
| 1,048,576 | 641 | 27,151,778 ETH | 828 ETH | 414 ETH |
| 524,288 | 676 | 25,721,295 ETH | 784 ETH | 392 ETH |
| 262,144 | 697 | 24,952,526 ETH | 761 ETH | 380 ETH |
| 131,072 | 708 | 24,550,243 ETH | 749 ETH | 374 ETH |

One epoch more does not fit in any row.

With the churns of the largest Izar ring the same core fits only 259 epochs.

The ceilings are proved values of `stakeCeiling`; that a run stays below them is not proved. -/
theorem realCoreWindow_mainnet :
    (realCoreFits (2 ^ 20) 641 ∧ ¬ realCoreFits (2 ^ 20) 642) ∧
      (realCoreFits (2 ^ 19) 676 ∧ ¬ realCoreFits (2 ^ 19) 677) ∧
      (realCoreFits (2 ^ 18) 697 ∧ ¬ realCoreFits (2 ^ 18) 698) ∧
      (realCoreFits (2 ^ 17) 708 ∧ ¬ realCoreFits (2 ^ 17) 709) := by
  unfold realCoreFits
  rw [realCoreCeiling_eq (A := 27151778484587742) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 27158362842568305) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 25721295309592232) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 25726031504837767) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 24952526569886329) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 24955260901679127) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 24550243131027690) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 24552340588259493) 8 (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-- **Over the churn epochs of the two reference periods, the same core keeps 19.30% and 17.16%.**

The state has 1,048,576 orbit candidates, and the ceiling is the example's own at each window.

At 860 epochs the exit churn is 875 ETH, and at 967 epochs it is 900 ETH.

Both shares are below the 23.33% that a 10% decay asks.

Each is a gap in what is proved, not a shown failure. -/
theorem realCoreShare_mainnet :
    (1930 * (3 * capCoreMainnet) ≤ 10000 * (capCoreMainnet -
          directChargesPqAt Config.mainnet Preset.mainnet 860 (realCoreCeiling (2 ^ 20) 860)) ∧
        10000 * (capCoreMainnet -
          directChargesPqAt Config.mainnet Preset.mainnet 860 (realCoreCeiling (2 ^ 20) 860)) <
        1931 * (3 * capCoreMainnet)) ∧
      1716 * (3 * capCoreMainnet) ≤ 10000 * (capCoreMainnet -
          directChargesPqAt Config.mainnet Preset.mainnet 967 (realCoreCeiling (2 ^ 20) 967)) ∧
        10000 * (capCoreMainnet -
          directChargesPqAt Config.mainnet Preset.mainnet 967 (realCoreCeiling (2 ^ 20) 967)) <
        1717 * (3 * capCoreMainnet) := by
  rw [realCoreCeiling_eq (A := 28696004371316448) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 29497402420994653) 8 (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-! ## The ring where every member holds 8,192 ETH -/

/-- The core of a ring where every member holds the maximum of Izar, 58,720,256 ETH on mainnet.

No such ring is expected on mainnet.

The example rows read their room from it, so price, core and churn describe one state. -/
def maxRingCore : Nat :=
  Config.mainnet.CORE_SIZE.toNat * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat

/-- The churn epochs of the two reference periods, 860 and 967. -/
def wsWindowsMainnet : Nat × Nat :=
  (1116 - Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat,
    1223 - Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The direct reading over the churn epochs, before the observed terms.**

860 epochs leave at least 25.24% of the ring's core of 58,720,256 ETH accountable.

967 epochs leave at least 24.25%.

Both exceed the 23.33% that a 10% decay asks.

**A core of 14,680,064 ETH keeps 23.33% only up to 259 epochs with these churns.**

Those are the largest churns of any Izar ring, not the churns of that core.

At the ceiling of its own stake it fits 641 to 708 epochs (`realCoreWindow_mainnet`). -/
theorem directShare_mainnet :
    2524 * (3 * maxRingCore) ≤
        10000 * (maxRingCore - directChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.1) ∧
      10000 * (maxRingCore - directChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.1) < 2525 * (3 * maxRingCore) ∧
      2425 * (3 * maxRingCore) ≤
        10000 * (maxRingCore - directChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.2) ∧
      10000 * (maxRingCore - directChargesPq Config.mainnet Preset.mainnet
          wsWindowsMainnet.2) < 2426 * (3 * maxRingCore) := by
  decide

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**Over the full period the direct reading falls below 23.33%.**

1,116 epochs leave 22.86%, and 1,223 epochs leave 21.86%.

The drift bound charges a key when it leaves the core, not when it becomes withdrawable.

So these are gaps in what is proved, not shown failures.

**A core of 14,680,064 ETH keeps 23.33% only up to 259 epochs with these churns.**

Those are the largest churns of any Izar ring, not the churns of that core.

At the ceiling of its own stake it fits 641 to 708 epochs (`realCoreWindow_mainnet`). -/
theorem directShare_fullPeriod_mainnet :
    2286 * (3 * maxRingCore) ≤
        10000 * (maxRingCore - directChargesPq Config.mainnet Preset.mainnet 1116) ∧
      10000 * (maxRingCore - directChargesPq Config.mainnet Preset.mainnet 1116) <
        2287 * (3 * maxRingCore) ∧
      2186 * (3 * maxRingCore) ≤
        10000 * (maxRingCore - directChargesPq Config.mainnet Preset.mainnet 1223) ∧
      10000 * (maxRingCore - directChargesPq Config.mainnet Preset.mainnet 1223) <
        2187 * (3 * maxRingCore) ∧
      3 * (10000 * (maxRingCore - directChargesPq Config.mainnet Preset.mainnet 1116)) <
        7 * 10000 * maxRingCore := by
  decide

/-- **Arithmetic for a ring where every member holds the maximum, 8,192 ETH, not a guarantee.**

No such ring is expected on mainnet, and this says nothing about a real core.

At 860 and 967 epochs no room is left for a core of 14,680,064 ETH (`fullPeriodRoom_mainnet`).

**The period theorem's own reading: about 23.24%, below 23.33%.**

With the churn-variation term at zero, `wsChargesPq` keeps only its fixed charges.

They are those of `directChargesPq` at zero epochs: 157,697 ETH.

`(70 · C − 100 · charges) / (300 · C)` is then 23.24%.

The fixed charges keep it below 7/30.

For the direct reading, a core of 14,680,064 ETH keeps 23.33% only up to 259 epochs.

At the ceiling of its own stake it fits 641 to 708 epochs (`realCoreWindow_mainnet`). -/
theorem periodShare_mainnet :
    2324 * (300 * maxRingCore) ≤
        10000 * (70 * maxRingCore - 100 * directChargesPq Config.mainnet Preset.mainnet 0) ∧
      10000 * (70 * maxRingCore - 100 * directChargesPq Config.mainnet Preset.mainnet 0) <
        2325 * (300 * maxRingCore) ∧
      30 * (70 * maxRingCore - 100 * directChargesPq Config.mainnet Preset.mainnet 0) <
        7 * (300 * maxRingCore) := by
  decide

/-- **The heavy-orbit control, at a ring where every member holds 8,192 ETH, with zero turnover.**

No such ring is expected on mainnet, and this says nothing about a real core.

The orbit's 8,388,608 ETH is over 7.5% of the 58,720,256 ETH core: the first conjunct.

So the old `change` premise fails there (`weakSubjectivityChange_not_of_heavyOrbit`).

The new charge reads the orbit only through the churn, and its churn term is zero there.

Its other terms read core keys at `x` or the tails; at zero turnover only the budgets remain. -/
theorem wsHeavyOrbit_control :
    3 * (Config.mainnet.CORE_SIZE.toNat * 8192) <
        40 * (Config.mainnet.ORBIT_SIZE.toNat * 8192) ∧
      churnShortfall Config.mainnet Preset.mainnet 3157333333332 = 0 :=
  ⟨by decide, churnShortfall_mainnet_reference.2.2⟩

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

/-- **A ceiling on the actual stake shrinks the churn-variation term but does not remove it.**

At 24,510,464 ETH of attesting stake the exit churn is 748 ETH an epoch.

That stake is assumed here. The example core's own ceiling is higher over 860 and 967 epochs.

The term is then about 864 ETH an epoch with a full orbit, and 1,434 ETH with a 32 ETH orbit.

At the largest Izar ring the term is 11,264 ETH and 11,834 ETH.

The term is zero only below a ceiling of 20,971,520 ETH at the first state.

At the second state that ceiling is 18,644,992 ETH.

The core and an orbit that a draw fills at 8,192 ETH a member already hold 23,068,672 ETH.

No theorem states the period bound at a ceiling: `accountable_safety_of_wsPeriodPq` takes none.

Its formula with this assumed churn and the observed terms at zero gives these shares of the core:

- 21.28% over 860 epochs at the first state;
- 19.82% over 967 epochs at the second.

With maxima of 2,048 ETH, before Izar, it gave 23.17% at both, because the term was zero.

The target of a 10% decay is 23.33%.

For the direct reading at the example's own ceiling, see `realCoreShare_mainnet`. -/
theorem churnShortfallAt_reference :
    churnShortfallAt Config.mainnet Preset.mainnet (24510464 * 10 ^ 9) 853333333332 =
        864000000008 ∧
      churnShortfallAt Config.mainnet Preset.mainnet (24510464 * 10 ^ 9) 758333333332 =
        1434000000008 ∧
      churnShortfallAt Config.mainnet Preset.mainnet (20971519 * 10 ^ 9) 853333333332 = 0 ∧
      churnShortfallAt Config.mainnet Preset.mainnet (20971520 * 10 ^ 9) 853333333332 ≠ 0 ∧
      churnShortfallAt Config.mainnet Preset.mainnet (18644991 * 10 ^ 9) 758333333332 = 0 ∧
      churnShortfallAt Config.mainnet Preset.mainnet (18644992 * 10 ^ 9) 758333333332 ≠ 0 := by
  decide

end EthLib.Consensus.DirectSafety
