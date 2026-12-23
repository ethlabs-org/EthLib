module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.QueueBound

/-!
# The weak subjectivity window that a PQ state certifies (pq-orbit-swarm task 482)

`accountable_share_direct` bounds the core total by three times the accountable stake and charges.

This module states for which windows those charges fit `3 * SAFETY_DECAY` percent of the total.

Over such a window, conflicting finality leaves the decayed third of the core accountable.

The tail balance charges stay a premise `B` until pq-orbit-swarm task 459 prices them.

The total and the reference set come from one `getAttestingSet` read at `x`'s current epoch.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **A total within three times the accountable stake and charges of at most the decay share.**

Then the decayed total is at most three times the accountable stake, in percent. -/
theorem certified_of_charges {total accountable charges : Nat}
    (bound : total ≤ 3 * accountable + charges)
    (fits : 100 * charges ≤ 3 * SAFETY_DECAY.toNat * total) :
    (100 - 3 * SAFETY_DECAY.toNat) * total ≤ 300 * accountable := by
  have ten : SAFETY_DECAY.toNat = 10 := rfl
  rw [ten] at fits ⊢
  omega

/-- The exits queued at `x` in a window grow with the window's last epoch. -/
theorem windowQueuedCoreExitStake_mono (x : ForkedBeaconState preset) {high high' : Nat}
    (le : high ≤ high') :
    windowQueuedCoreExitStake x high ≤ windowQueuedCoreExitStake x high' := by
  classical
  unfold windowQueuedCoreExitStake
  refine Models.stake_mono fun k member => ?_
  simp only [Finset.mem_filter] at member ⊢
  obtain ⟨inside, v, present, key, set, landed⟩ := member
  exact ⟨inside, v, present, key, set, by omega⟩

/-- The terms of the direct reading that `x` determines, for a window of `W` epochs from `x`.

The queued core exits are read at the window's last epoch, `epoch(x) + W − 1`.

The others are the opening rotation, the carried excess, the opening deficit and the sweep excess.

The last one is the slashed core. -/
noncomputable def xTermsPq (x : ForkedBeaconState preset) (W : Nat) : Nat :=
  4 * windowQueuedCoreExitStake x ((getCurrentEpoch x.state).toNat + W - 1) +
    2 * openingRotation x + 4 * pinCarryExcess (config := config) x.state +
    4 * openingDeficit x + 4 * openingSweepExcess x + slashedRefStake x.state

/-- **Accountable safety at PQ over a window that `x` certifies.**

Take the premises of `accountable_share_direct` and a conflict finalized within `W` epochs of `x`.

Let `B` bound each tail's balance charges, until pq-orbit-swarm task 459 prices them.

If the charges of `W` epochs, `x`'s terms and `2 · B` fit `3 * SAFETY_DECAY` percent of the total,

then the decayed core total is at most three times the accountable stake at `x`'s weights. -/
theorem accountable_of_certifiedWindowPq {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis (config := config) (checks := checks) g)
    (possessed : shared.RegistrationsPossessed)
    (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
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
    {W B : Nat} (within : windowEpochs x b.state.finalizedCheckpoint.epoch.toNat ≤ W)
    (chargesLeft : derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat left ≤ B)
    (chargesRight : derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat right ≤ B)
    (certified : 100 * (directChargesPq config preset W + xTermsPq (config := config) x W + 2 * B) ≤
      3 * SAFETY_DECAY.toNat * total.toNat) :
    ((100 - 3 * SAFETY_DECAY.toNat) * total.toNat ≤
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  rcases accountable_share_direct shared left right parameters genesis possessed
    caps raised window order fits
    bands delays withdrawDelay twoSlots room upgraded start enoughA enoughB ordered conflict
    core with bound | collision
  · rcases bound with direct | hashes
    · set high := b.state.finalizedCheckpoint.epoch.toNat
      refine .inl (.inl (certified_of_charges
        (charges := directChargesPq config preset (windowEpochs x high) +
          directObservedPq (config := config) x high left right)
        (by omega) (le_trans ?_ certified)))
      -- The window of the conflict ends at or before the certified window's last epoch.
      have last : high ≤ (getCurrentEpoch x.state).toNat + W - 1 := by
        unfold windowEpochs at within
        omega
      have queued := windowQueuedCoreExitStake_mono x last
      -- The charges grow with the window's epochs.
      have rates : directChargesPq config preset (windowEpochs x high) ≤
          directChargesPq config preset W := by
        unfold directChargesPq
        have := Nat.mul_le_mul_right
          (6 * pinExitChurn config preset + 4 * pinConsolidationChurn config preset) within
        omega
      have tails := max_le chargesLeft chargesRight
      unfold directObservedPq xTermsPq
      omega
    · exact .inl (.inr hashes)
  · exact .inr collision

/-- The terms that `x` determines at a ceiling `A`, with the carry read at the churns at `A`. -/
noncomputable def xTermsPqAt (x : ForkedBeaconState preset) (W : Nat) (A : Gwei) : Nat :=
  4 * windowQueuedCoreExitStake x ((getCurrentEpoch x.state).toNat + W - 1) +
    2 * openingRotation x +
    4 * queueCarryExcess (exitCapAt config preset A) (consolidationCapAt config preset A)
      x.state +
    4 * openingDeficit x + 4 * openingSweepExcess x + slashedRefStake x.state

/-- At the ceiling `pinCoreTotal` the terms are `xTermsPq`. -/
theorem xTermsPqAt_pinCoreTotal (x : ForkedBeaconState preset) (W : Nat) :
    xTermsPqAt (config := config) x W (pinCoreTotal config preset) =
      xTermsPq (config := config) x W := rfl

/-- **Accountable safety at PQ over a window that `x` certifies at a ceiling `A`.**

It is `accountable_of_certifiedWindowPq` with the churns and the carry read at `A`.

`A` bounds each tail's window, and stays a premise until pq-orbit-swarm task 459. -/
theorem accountable_of_certifiedWindowPqAt {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis (config := config) (checks := checks) g)
    (possessed : shared.RegistrationsPossessed)
    (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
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
    {W B : Nat} (within : windowEpochs x b.state.finalizedCheckpoint.epoch.toNat ≤ W)
    (chargesLeft : derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat left ≤ B)
    (chargesRight : derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat right ≤ B)
    (A : Gwei) (ceilingLeft : WindowCeiling left b.state.finalizedCheckpoint.epoch.toNat A)
    (ceilingRight : WindowCeiling right b.state.finalizedCheckpoint.epoch.toNat A)
    (certified : 100 * (directChargesPqAt config preset W A + xTermsPqAt (config := config) x W A +
      2 * B) ≤ 3 * SAFETY_DECAY.toNat * total.toNat) :
    ((100 - 3 * SAFETY_DECAY.toNat) * total.toNat ≤
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  rcases accountable_share_directAt shared left right parameters genesis possessed
    caps raised window order fits
    bands delays withdrawDelay twoSlots room upgraded start enoughA enoughB ordered conflict
    core A ceilingLeft ceilingRight with bound | collision
  · rcases bound with direct | hashes
    · set high := b.state.finalizedCheckpoint.epoch.toNat
      refine .inl (.inl (certified_of_charges
        (charges := directChargesPqAt config preset (windowEpochs x high) A +
          directObservedPqAt (config := config) x high A left right)
        (by omega) (le_trans ?_ certified)))
      -- The window of the conflict ends at or before the certified window's last epoch.
      have last : high ≤ (getCurrentEpoch x.state).toNat + W - 1 := by
        unfold windowEpochs at within
        omega
      have queued := windowQueuedCoreExitStake_mono x last
      -- The charges grow with the window's epochs.
      have rates : directChargesPqAt config preset (windowEpochs x high) A ≤
          directChargesPqAt config preset W A := by
        unfold directChargesPqAt
        have := Nat.mul_le_mul_right
          (6 * exitCapAt config preset A + 4 * consolidationCapAt config preset A) within
        omega
      have tails := max_le chargesLeft chargesRight
      unfold directObservedPqAt xTermsPqAt
      omega
    · exact .inl (.inr hashes)
  · exact .inr collision


/-- The terms that `x` determines on the net reading at a ceiling `A`, other than its queued exits.

They are the opening rotation, the carry at `A`, the opening deficit and the sweep excess.

The last one is the slashed core. -/
noncomputable def xTermsPqNetAt (x : ForkedBeaconState preset) (A : Gwei) : Nat :=
  2 * openingRotation x +
    4 * queueCarryExcess (exitCapAt config preset A) (consolidationCapAt config preset A)
      x.state +
    4 * openingDeficit x + 4 * openingSweepExcess x + slashedRefStake x.state

/-- **Accountable safety at PQ over a window that `x` certifies, on the net budget at a ceiling.**

The departure churns count from each queue's opening, at the churns at `A`.

The core exits queued at `x` are bounded from the run (`queueBoundAt`), not observed.

`A` bounds the totals from PQ to `x` and each tail's window; `XE`, `XC` and `R` are premises. -/
theorem accountable_of_certifiedWindowPqNetAt {g x a b : ForkedBeaconState preset}
    (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b)
    (parameters : Parameters preset) (genesis : Genesis (config := config) (checks := checks) g)
    (possessed : shared.RegistrationsPossessed)
    (caps : CapOrder preset)
    (raised : .izar ≤ x.fork →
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
    {W B : Nat} (within : windowEpochs x b.state.finalizedCheckpoint.epoch.toNat ≤ W)
    (chargesLeft : derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat left ≤ B)
    (chargesRight : derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat right ≤ B)
    (A : Gwei) (ceilingLeft : WindowCeiling left b.state.finalizedCheckpoint.epoch.toNat A)
    (ceilingRight : WindowCeiling right b.state.finalizedCheckpoint.epoch.toNat A)
    -- `A` also bounds the totals of the run's states from PQ to `x`.
    (totals : ∀ {s t : ForkedBeaconState preset} (step : Step config checks s t),
      shared.Contains step → .pq ≤ s.fork →
        ∀ total, getTotalActiveBalance s.state = .ok total → total.toNat ≤ A.toNat)
    (XE XC : ℕ)
    (inherited : UpgradeQueuesCarry shared (exitCapAt config preset A)
      (consolidationCapAt config preset A) XE XC)
    (r : ValidatorIndex → ℕ) (R : ℕ)
    (rise : ∀ v ∈ heldCore upgraded x.state (getCurrentEpoch x.state) ∪
        heldCore upgraded x.state (getCurrentEpoch x.state + 1),
      ∀ charge ∈ shared.departureCharges, charge.index = v.toNat →
        positionWeight x.state v.toNat ≤ charge.amount + r v)
    (riseSum : ∑ v ∈ heldCore upgraded x.state (getCurrentEpoch x.state) ∪
        heldCore upgraded x.state (getCurrentEpoch x.state + 1), r v ≤ R)
    (certified : 100 * (directChargesPqNetAt config x ((getCurrentEpoch x.state).toNat + W - 1) A +
      xTermsPqNetAt (config := config) x A + 4 * queueBoundAt (config := config) x A (XE + XC) R +
      2 * B) ≤ 3 * SAFETY_DECAY.toNat * total.toNat) :
    ((100 - 3 * SAFETY_DECAY.toNat) * total.toNat ≤
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  by_cases keys : LegacyKeyCollision shared.legacyKeys
  · exact .inr keys
  rcases accountable_share_direct_netAt shared left right parameters genesis possessed
    caps raised window order
    fits bands delays withdrawDelay twoSlots room upgraded start enoughA enoughB ordered conflict
    core A ceilingLeft ceilingRight with bound | collision
  · rcases bound with direct | hashes
    · set high := b.state.finalizedCheckpoint.epoch.toNat
      have queued := Run.windowQueuedCoreExitStake_le_queueBoundAt genesis caps raised window
        twoSlots order upgraded shared possessed keys A totals XE XC inherited r R rise riseSum high
      refine .inl (.inl (certified_of_charges
        (charges := directChargesPqNetAt config x high A +
          directObservedPqAt (config := config) x high A left right)
        (by omega) (le_trans ?_ certified)))
      -- The window of the conflict ends at or before the certified window's last epoch.
      have last : high ≤ (getCurrentEpoch x.state).toNat + W - 1 := by
        unfold windowEpochs at within
        omega
      -- The net charges grow with the window's last epoch.
      have rates : directChargesPqNetAt config x high A ≤
          directChargesPqNetAt config x ((getCurrentEpoch x.state).toNat + W - 1) A := by
        unfold directChargesPqNetAt windowEpochs
        have e1 := Nat.mul_le_mul_right (2 * exitCapAt config preset A)
          (show high + 1 - (getCurrentEpoch x.state).toNat ≤
            (getCurrentEpoch x.state).toNat + W - 1 + 1 - (getCurrentEpoch x.state).toNat by omega)
        have e2 := Nat.mul_le_mul_right (4 * exitCapAt config preset A)
          (show high + 2 - openExitEpoch x ≤
            (getCurrentEpoch x.state).toNat + W - 1 + 2 - openExitEpoch x by omega)
        have e3 := Nat.mul_le_mul_right (4 * consolidationCapAt config preset A)
          (show high + 2 - openConsolidationEpoch x ≤
            (getCurrentEpoch x.state).toNat + W - 1 + 2 - openConsolidationEpoch x by omega)
        omega
      have tails := max_le chargesLeft chargesRight
      unfold directObservedPqAt xTermsPqNetAt
      omega
    · exact .inl (.inr hashes)
  · exact .inr collision

/-! ## Mainnet rows

A core of `CORE_SIZE` members at one balance, with `xTermsPq = 0` and `B = 0`.

Each row gives the largest certified window: `W` meets the inequality and `W + 1` does not. -/

/-- A mainnet core of `CORE_SIZE` members at `eth` ETH each, in Gwei. -/
def coreMainnetAt (eth : Nat) : Nat :=
  Config.mainnet.CORE_SIZE.toNat * (eth * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat)

/-- Whether a mainnet core at `eth` ETH a member certifies `W` epochs, with `xTermsPq = 0`, `B = 0`.
-/
def certifiesMainnet (eth W : Nat) : Prop :=
  100 * (directChargesPq Config.mainnet Preset.mainnet W + 0 + 2 * 0) ≤
    3 * SAFETY_DECAY.toNat * coreMainnetAt eth

instance (eth W : Nat) : Decidable (certifiesMainnet eth W) := by
  unfold certifiesMainnet; infer_instance

/-- **The certified windows on mainnet, with `xTermsPq = 0` and `B = 0`.**

Members at 2,048, 1,024, 512 and 128 ETH certify 259, 124, 57 and 7 epochs.

Members at 32 ETH certify none: 157,697 ETH of fixed charges exceed 30% of 229,376 ETH.

The churns are the largest of any Izar ring: 2,048 ETH of exits and 1,024 ETH of consolidations. -/
theorem certifiedWindow_mainnet :
    (certifiesMainnet 2048 259 ∧ ¬ certifiesMainnet 2048 260) ∧
      (certifiesMainnet 1024 124 ∧ ¬ certifiesMainnet 1024 125) ∧
      (certifiesMainnet 512 57 ∧ ¬ certifiesMainnet 512 58) ∧
      (certifiesMainnet 128 7 ∧ ¬ certifiesMainnet 128 8) ∧
      ¬ certifiesMainnet 32 0 := by
  decide

/-! ## Mainnet rows at a ceiling (pq-orbit-swarm task 484)

The direct charges read at `ceilingMainnet`, with the observed terms at zero. -/

/-- The rows' ceiling: the core, an orbit at 8,192 ETH a member, and entries for 1,200 epochs.

From Izar an orbit member can hold 8,192 ETH, and a draw can fill the whole orbit with such members.

The entries are 2,048 ETH an epoch, the largest entry churn of any Izar ring.

No theorem here shows that a run stays below this value, so the rows are arithmetic only. -/
def ceilingMainnet (m : Nat) : Gwei :=
  UInt64.ofNat (coreMainnetAt m +
    Config.mainnet.ORBIT_SIZE.toNat * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    1200 * pinExitChurn Config.mainnet Preset.mainnet)

/-- Whether the charges at the ceiling over `W` epochs fit the 10% decay target of the core. -/
def certifiedAtMainnet (m W : Nat) : Prop :=
  100 * directChargesPqAt Config.mainnet Preset.mainnet W (ceilingMainnet m) ≤
    3 * SAFETY_DECAY.toNat * coreMainnetAt m

instance (m W : Nat) : Decidable (certifiedAtMainnet m W) := by
  unfold certifiedAtMainnet; infer_instance

/-- **The rows at the ceiling, with the observed terms at zero.**

For members at 1,024, 512 and 128 ETH, 460, 266 and 40 epochs are the largest windows.

The churns at the ceilings are 555/277, 443/221 and 359/179 ETH.

The 1,024 ETH ceiling is 18,186,240 ETH, so `UInt64.ofNat` does not wrap. -/
theorem certifiedAtMainnet_rows :
    certifiedAtMainnet 1024 460 ∧ ¬ certifiedAtMainnet 1024 461 ∧
      certifiedAtMainnet 512 266 ∧ ¬ certifiedAtMainnet 512 267 ∧
      certifiedAtMainnet 128 40 ∧ ¬ certifiedAtMainnet 128 41 ∧
      (ceilingMainnet 1024).toNat = 18186240 * 10 ^ 9 ∧
      exitCapAt Config.mainnet Preset.mainnet (ceilingMainnet 1024) = 555 * 10 ^ 9 ∧
      consolidationCapAt Config.mainnet Preset.mainnet (ceilingMainnet 1024) = 277 * 10 ^ 9 ∧
      exitCapAt Config.mainnet Preset.mainnet (ceilingMainnet 512) = 443 * 10 ^ 9 ∧
      consolidationCapAt Config.mainnet Preset.mainnet (ceilingMainnet 512) = 221 * 10 ^ 9 ∧
      exitCapAt Config.mainnet Preset.mainnet (ceilingMainnet 128) = 359 * 10 ^ 9 ∧
      consolidationCapAt Config.mainnet Preset.mainnet (ceilingMainnet 128) = 179 * 10 ^ 9 := by
  decide

/-- **A core of 32 ETH members is not covered over any window, at any ceiling.**

Its fixed charges are 157,697 ETH, above 30% of its 229,376 ETH.

Of them 43,008 ETH are four window terms of 7,168 members: the hysteresis bands, not the churn. -/
theorem certified_32_mainnet (W : Nat) (A : Gwei) :
    3 * SAFETY_DECAY.toNat * coreMainnetAt 32 <
      100 * directChargesPqAt Config.mainnet Preset.mainnet W A ∧
      4 * (StakeFall.windowTerm Preset.mainnet * Config.mainnet.CORE_SIZE.toNat) =
        43008 * 10 ^ 9 := by
  have fixed : 3 * SAFETY_DECAY.toNat * coreMainnetAt 32 <
      100 * (14 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
        4 * (StakeFall.windowTerm Preset.mainnet * Config.mainnet.CORE_SIZE.toNat) +
        Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat) := by decide
  refine ⟨lt_of_lt_of_le fixed ?_, by decide⟩
  unfold directChargesPqAt
  omega

/-! ## Mainnet rows of the net reading at a ceiling (pq-orbit-swarm task 489)

Both queues open at `epoch(x) + 1 + MAX_SEED_LOOKAHEAD`, with `XE = XC = R = B = 0`.

The other terms that `x` determines are zero, with the sweep excess `openingSweepExcess x`. -/

/-- The certified charges of the net reading at `A` over `W` epochs, with `X = R = 0`.

Both queues open at the first landing epoch, so each departure churn counts `W − lookahead` epochs.
-/
def certifiedNetRowCharges (config : Config) (preset : Preset) (W : Nat) (A : Gwei) : Nat :=
  W * (2 * exitCapAt config preset A) +
    (W - preset.MAX_SEED_LOOKAHEAD.toNat) * (4 * exitCapAt config preset A) +
    (W - preset.MAX_SEED_LOOKAHEAD.toNat) * (4 * consolidationCapAt config preset A) +
    14 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
    4 * (StakeFall.windowTerm preset * config.CORE_SIZE.toNat) +
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat +
    4 * (2 * preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat +
      (1 + preset.MAX_SEED_LOOKAHEAD.toNat) *
        (exitCapAt config preset A + consolidationCapAt config preset A) + 0 + 0)

/-- **With both queues open at the first landing epoch, the certified charges are the row's.** -/
theorem certifiedNetRowCharges_eq (x : ForkedBeaconState preset) {W : Nat} (pos : 1 ≤ W)
    (A : Gwei)
    (exitOpen : openExitEpoch x =
      (getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
    (consolidationOpen : openConsolidationEpoch x =
      (getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) :
    directChargesPqNetAt config x ((getCurrentEpoch x.state).toNat + W - 1) A +
        4 * queueBoundAt (config := config) x A (0 + 0) 0 =
      certifiedNetRowCharges config preset W A := by
  have window : windowEpochs x ((getCurrentEpoch x.state).toNat + W - 1) = W := by
    unfold windowEpochs
    omega
  have count : (getCurrentEpoch x.state).toNat + W - 1 + 2 -
      ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) =
      W - preset.MAX_SEED_LOOKAHEAD.toNat := by omega
  have held : max ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat)
      ((getCurrentEpoch x.state).toNat + 1 + preset.MAX_SEED_LOOKAHEAD.toNat) -
      (getCurrentEpoch x.state).toNat = 1 + preset.MAX_SEED_LOOKAHEAD.toNat := by omega
  unfold directChargesPqNetAt queueBoundAt certifiedNetRowCharges
  rw [window, exitOpen, consolidationOpen, count, held]

/-- Whether a mainnet core at `m` ETH a member certifies `W` epochs on the net reading at `A`. -/
def certifiedNetAtMainnet (m W : Nat) : Prop :=
  100 * certifiedNetRowCharges Config.mainnet Preset.mainnet W (ceilingMainnet m) ≤
    3 * SAFETY_DECAY.toNat * coreMainnetAt m

instance (m W : Nat) : Decidable (certifiedNetAtMainnet m W) := by
  unfold certifiedNetAtMainnet; infer_instance

/-- **The net rows at the ceiling, with the queued exits bounded from the run.**

For members at 1,024, 512 and 128 ETH, 445, 247 and 17 epochs are the largest windows.

They are shorter than the gross rows (460, 266 and 40), whose queued exits are observed at zero.

The queue bound charges 5 epochs of both churns and two maximal balances, four times.

Counting from the openings saves 4 epochs of both, four times. -/
theorem certifiedNetAtMainnet_rows :
    certifiedNetAtMainnet 1024 445 ∧ ¬ certifiedNetAtMainnet 1024 446 ∧
      certifiedNetAtMainnet 512 247 ∧ ¬ certifiedNetAtMainnet 512 248 ∧
      certifiedNetAtMainnet 128 17 ∧ ¬ certifiedNetAtMainnet 128 18 := by
  decide

/-- **The windows at the ceiling against the spec's period, at nine reference states.**

Each reference state is a ring of 7,168 core members at 1,024, 512 or 128 ETH.

Its period is read with an orbit at 2,048 ETH a member, at the core's balance, or at 32 ETH.

Its period `P` is pinned by a `pq-ws-period` known answer from the executable specification.

A cell is covered when the window reaches `P − 256`; from Izar on none is, and none reaches `P`. -/
theorem certifiedWindowAt_vs_period_mainnet :
    -- 1,024 ETH: `P − 256` is 709, 781 and 890, and `P` is 965, 1,037 and 1,146.
    (¬ certifiedAtMainnet 1024 709 ∧ ¬ certifiedAtMainnet 1024 781 ∧
      ¬ certifiedAtMainnet 1024 890 ∧ ¬ certifiedAtMainnet 1024 965 ∧
      ¬ certifiedAtMainnet 1024 1037 ∧ ¬ certifiedAtMainnet 1024 1146) ∧
    (¬ certifiedNetAtMainnet 1024 709 ∧ ¬ certifiedNetAtMainnet 1024 781 ∧
      ¬ certifiedNetAtMainnet 1024 890 ∧ ¬ certifiedNetAtMainnet 1024 965 ∧
      ¬ certifiedNetAtMainnet 1024 1037 ∧ ¬ certifiedNetAtMainnet 1024 1146) ∧
    -- 512 ETH: `P − 256` is 568, 781 and 809, and `P` is 824, 1,037 and 1,065.
    (¬ certifiedAtMainnet 512 568 ∧ ¬ certifiedAtMainnet 512 781 ∧
      ¬ certifiedAtMainnet 512 809 ∧ ¬ certifiedAtMainnet 512 824 ∧
      ¬ certifiedAtMainnet 512 1037 ∧ ¬ certifiedAtMainnet 512 1065) ∧
    (¬ certifiedNetAtMainnet 512 568 ∧ ¬ certifiedNetAtMainnet 512 781 ∧
      ¬ certifiedNetAtMainnet 512 809 ∧ ¬ certifiedNetAtMainnet 512 824 ∧
      ¬ certifiedNetAtMainnet 512 1037 ∧ ¬ certifiedNetAtMainnet 512 1065) ∧
    -- 128 ETH: `P − 256` is 211, 245 and 248, and `P` is 467, 501 and 504.
    (¬ certifiedAtMainnet 128 211 ∧ ¬ certifiedAtMainnet 128 245 ∧
      ¬ certifiedAtMainnet 128 248 ∧ ¬ certifiedAtMainnet 128 467 ∧
      ¬ certifiedAtMainnet 128 501 ∧ ¬ certifiedAtMainnet 128 504) ∧
    (¬ certifiedNetAtMainnet 128 211 ∧ ¬ certifiedNetAtMainnet 128 245 ∧
      ¬ certifiedNetAtMainnet 128 248 ∧ ¬ certifiedNetAtMainnet 128 467 ∧
      ¬ certifiedNetAtMainnet 128 501 ∧ ¬ certifiedNetAtMainnet 128 504) := by
  decide

/-! ## Net rows for the core of 14,680,064 ETH, at its own ceiling

The rows above price the orbit at 8,192 ETH a member and take a ceiling that no theorem gives.

These read `realCoreCeiling`, whose value for the example state is proved.

As in `realCoreWindow_mainnet`, that a run stays below that ceiling is not proved. -/

/-- Whether the net charges over `W` epochs fit 30% of the core, at the example's own ceiling. -/
def certifiedNetRealCore (candidates W : Nat) : Prop :=
  100 * certifiedNetRowCharges Config.mainnet Preset.mainnet W (realCoreCeiling candidates W) ≤
    3 * SAFETY_DECAY.toNat * capCoreMainnet

/-- **The core of 14,680,064 ETH certifies 631 to 697 epochs on the net reading.**

With 1,048,576, 524,288, 262,144 and 131,072 orbit candidates the windows are 631, 666, 686 and 697.

One epoch more does not fit in any row.

They are 10 or 11 epochs shorter than the gross windows of `realCoreWindow_mainnet`.

The net reading pays for the queued exits, which the gross rows observe at zero. -/
theorem certifiedNetRealCore_mainnet :
    (certifiedNetRealCore (2 ^ 20) 631 ∧ ¬ certifiedNetRealCore (2 ^ 20) 632) ∧
      (certifiedNetRealCore (2 ^ 19) 666 ∧ ¬ certifiedNetRealCore (2 ^ 19) 667) ∧
      (certifiedNetRealCore (2 ^ 18) 686 ∧ ¬ certifiedNetRealCore (2 ^ 18) 687) ∧
      (certifiedNetRealCore (2 ^ 17) 697 ∧ ¬ certifiedNetRealCore (2 ^ 17) 698) := by
  unfold certifiedNetRealCore
  rw [realCoreCeiling_eq (A := 27083854338665752) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 27090423483731059) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 25679787480170228) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 25683791779090228) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 24921759077128847) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 24924489065271464) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 24526474070143108) 8 (by decide +kernel) (by decide +kernel),
    realCoreCeiling_eq (A := 24528568411785147) 8 (by decide +kernel) (by decide +kernel)]
  decide +kernel

/-! ## Against the spec's period

Each reference state is a ring of a full core and a full orbit, every member at one balance.

The period is `computeWeakSubjectivityPeriod` read through its two parts, as in `WsPeriod`. -/

/-- The weighted churn at a ring of 8,192 members at `eth` ETH, by the active total. -/
theorem gloasWeightedChurn_ring {fork : Fork} (pq : .pq ≤ fork)
    {s : BeaconState Preset.mainnet fork} :
    (getTotalActiveBalance s = .ok (8388608 * 10 ^ 9) →
        gloasWeightedChurn Config.mainnet s = .ok 469333333332) ∧
      (getTotalActiveBalance s = .ok (4194304 * 10 ^ 9) →
        gloasWeightedChurn Config.mainnet s = .ok 234666666665) ∧
      (getTotalActiveBalance s = .ok (1048576 * 10 ^ 9) →
        gloasWeightedChurn Config.mainnet s = .ok 186666666665) ∧
      (getTotalActiveBalance s = .ok (262144 * 10 ^ 9) →
        gloasWeightedChurn Config.mainnet s = .ok 174666666665) := by
  have gloas : Fork.glamsterdam ≤ fork := Nat.le_trans (by decide) pq
  refine ⟨fun active => ?_, fun active => ?_, fun active => ?_, fun active => ?_⟩ <;>
  · unfold gloasWeightedChurn getExitChurnLimit getActivationChurnLimit
      getConsolidationChurnLimit getCoreEntryChurnLimit getExitChurnLimit
    simp only [active, pq, gloas, ↓reduceIte]
    rfl

/-- The periods of the four lighter rings: 1,037, 1,037, 501 and 321 epochs.

Their churn epochs are 781, 781, 245 and 65. -/
theorem balanceChurnPeriod_ring_mainnet :
    balanceChurnPeriod Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY
        (.ofNat (coreMainnetAt 1024)) 469333333332 = .ok 1037 ∧
      balanceChurnPeriod Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY
        (.ofNat (coreMainnetAt 512)) 234666666665 = .ok 1037 ∧
      balanceChurnPeriod Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY
        (.ofNat (coreMainnetAt 128)) 186666666665 = .ok 501 ∧
      balanceChurnPeriod Config.mainnet.MIN_VALIDATOR_WITHDRAWABILITY_DELAY
        (.ofNat (coreMainnetAt 32)) 174666666665 = .ok 321 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The certified window against the period's churn epochs and the period.**

At 2,048 ETH members, 259 epochs miss `P − 256` at both pinned states (860 and 967).

So they miss `P` as well (1,116 and 1,223).

Members at 1,024, 512 and 128 ETH certify 124, 57 and 7 epochs.

They miss `P − 256`, which is 781, 781 and 245 at their rings, and so `P` as well.

Members at 32 ETH certify none, so they miss 65 and 321.

Each miss is a gap in what is proved, not a shown failure. -/
theorem certifiedWindow_vs_period_mainnet :
    (¬ certifiesMainnet 2048 (1116 - 256) ∧ ¬ certifiesMainnet 2048 (1223 - 256) ∧
        ¬ certifiesMainnet 2048 1116 ∧ ¬ certifiesMainnet 2048 1223) ∧
      ¬ certifiesMainnet 1024 (1037 - 256) ∧ ¬ certifiesMainnet 512 (1037 - 256) ∧
      ¬ certifiesMainnet 128 (501 - 256) ∧ ¬ certifiesMainnet 32 (321 - 256) ∧
      ¬ certifiesMainnet 1024 1037 ∧ ¬ certifiesMainnet 512 1037 ∧
      ¬ certifiesMainnet 128 501 ∧ ¬ certifiesMainnet 32 321 := by
  decide

end EthLib.Consensus.DirectSafety
