module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.WsPeriod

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

The others are the opening rotation, the carried excess, the opening deficit and the slashed core.
-/
noncomputable def xTermsPq (x : ForkedBeaconState preset) (W : Nat) : Nat :=
  4 * windowQueuedCoreExitStake x ((getCurrentEpoch x.state).toNat + W - 1) +
    2 * openingRotation x + 4 * pinCarryExcess (config := config) x.state +
    4 * openingDeficit x + slashedRefStake x.state

/-- **Accountable safety at PQ over a window that `x` certifies.**

Take the premises of `accountable_share_direct` and a conflict finalized within `W` epochs of `x`.

Let `B` bound each tail's balance charges, until pq-orbit-swarm task 459 prices them.

If the charges of `W` epochs, `x`'s terms and `2 · B` fit `3 * SAFETY_DECAY` percent of the total,

then the decayed core total is at most three times the accountable stake at `x`'s weights. -/
theorem accountable_of_certifiedWindowPq {g x a b : ForkedBeaconState preset}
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
    {W B : Nat} (within : windowEpochs x b.state.finalizedCheckpoint.epoch.toNat ≤ W)
    (chargesLeft : derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat left ≤ B)
    (chargesRight : derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat right ≤ B)
    (certified : 100 * (directChargesPq config preset W + xTermsPq (config := config) x W + 2 * B) ≤
      3 * SAFETY_DECAY.toNat * total.toNat) :
    ((100 - 3 * SAFETY_DECAY.toNat) * total.toNat ≤
        300 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  rcases accountable_share_direct shared left right parameters genesis caps window order fits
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
    4 * openingDeficit x + slashedRefStake x.state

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
  rcases accountable_share_directAt shared left right parameters genesis caps window order fits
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

Members at 2,048, 1,024, 512 and 128 ETH certify 1,057, 520, 251 and 49 epochs.

Members at 32 ETH certify none: 71,681 ETH of fixed charges exceed 30% of 229,376 ETH. -/
theorem certifiedWindow_mainnet :
    (certifiesMainnet 2048 1057 ∧ ¬ certifiesMainnet 2048 1058) ∧
      (certifiesMainnet 1024 520 ∧ ¬ certifiesMainnet 1024 521) ∧
      (certifiesMainnet 512 251 ∧ ¬ certifiesMainnet 512 252) ∧
      (certifiesMainnet 128 49 ∧ ¬ certifiesMainnet 128 50) ∧
      ¬ certifiesMainnet 32 0 := by
  decide

/-! ## Mainnet rows at a ceiling (pq-orbit-swarm task 484)

The direct charges read at `ceilingMainnet`, with the observed terms at zero. -/

/-- The rows' ceiling: the core, a capped orbit, and 512 ETH an epoch of entries for 1,200 epochs.
-/
def ceilingMainnet (m : Nat) : Gwei :=
  UInt64.ofNat (coreMainnetAt m +
    Config.mainnet.ORBIT_SIZE.toNat * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
    1200 * pinExitChurn Config.mainnet Preset.mainnet)

/-- Whether the charges at the ceiling over `W` epochs fit the 10% decay target of the core. -/
def certifiedAtMainnet (m W : Nat) : Prop :=
  100 * directChargesPqAt Config.mainnet Preset.mainnet W (ceilingMainnet m) ≤
    3 * SAFETY_DECAY.toNat * coreMainnetAt m

instance (m W : Nat) : Decidable (certifiedAtMainnet m W) := by
  unfold certifiedAtMainnet; infer_instance

/-- **The rows at the ceiling, with the observed terms at zero.**

For members at 1,024, 512 and 128 ETH, 870, 663 and 206 epochs are the largest windows.

The churns at the ceilings are 306/153, 194/97 and 128/55 ETH; 128 ETH is the exit floor.

The 1,024 ETH ceiling is 10,051,584 ETH, so `UInt64.ofNat` does not wrap. -/
theorem certifiedAtMainnet_rows :
    certifiedAtMainnet 1024 870 ∧ ¬ certifiedAtMainnet 1024 871 ∧
      certifiedAtMainnet 512 663 ∧ ¬ certifiedAtMainnet 512 664 ∧
      certifiedAtMainnet 128 206 ∧ ¬ certifiedAtMainnet 128 207 ∧
      (ceilingMainnet 1024).toNat = 10051584 * 10 ^ 9 ∧
      exitCapAt Config.mainnet Preset.mainnet (ceilingMainnet 1024) = 306 * 10 ^ 9 ∧
      consolidationCapAt Config.mainnet Preset.mainnet (ceilingMainnet 1024) = 153 * 10 ^ 9 ∧
      exitCapAt Config.mainnet Preset.mainnet (ceilingMainnet 512) = 194 * 10 ^ 9 ∧
      consolidationCapAt Config.mainnet Preset.mainnet (ceilingMainnet 512) = 97 * 10 ^ 9 ∧
      exitCapAt Config.mainnet Preset.mainnet (ceilingMainnet 128) = 128 * 10 ^ 9 ∧
      consolidationCapAt Config.mainnet Preset.mainnet (ceilingMainnet 128) = 55 * 10 ^ 9 := by
  decide

/-- **A core of 32 ETH members is not covered over any window, at any ceiling.**

Its fixed charges are 71,681 ETH, above 30% of its 229,376 ETH.

Of them 43,008 ETH are four window terms of 7,168 members: the hysteresis bands, not the churn. -/
theorem certified_32_mainnet (W : Nat) (A : Gwei) :
    3 * SAFETY_DECAY.toNat * coreMainnetAt 32 <
      100 * directChargesPqAt Config.mainnet Preset.mainnet W A ∧
      4 * (StakeFall.windowTerm Preset.mainnet * Config.mainnet.CORE_SIZE.toNat) =
        43008 * 10 ^ 9 := by
  have fixed : 3 * SAFETY_DECAY.toNat * coreMainnetAt 32 <
      100 * (14 * Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat +
        4 * (StakeFall.windowTerm Preset.mainnet * Config.mainnet.CORE_SIZE.toNat) +
        Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat) := by decide
  refine ⟨lt_of_lt_of_le fixed ?_, by decide⟩
  unfold directChargesPqAt
  omega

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

At 2,048 ETH members, 1,057 epochs reach `P − 256` at both pinned states (860 and 967).

They do not reach `P` (1,116 and 1,223).

Members at 1,024, 512 and 128 ETH certify 520, 251 and 49 epochs.

They miss `P − 256`, which is 781, 781 and 245 at their rings, and so `P` as well.

Members at 32 ETH certify none, so they miss 65 and 321.

Each miss is a gap in what is proved, not a shown failure. -/
theorem certifiedWindow_vs_period_mainnet :
    (certifiesMainnet 2048 (1116 - 256) ∧ certifiesMainnet 2048 (1223 - 256) ∧
        ¬ certifiesMainnet 2048 1116 ∧ ¬ certifiesMainnet 2048 1223) ∧
      ¬ certifiesMainnet 1024 (1037 - 256) ∧ ¬ certifiesMainnet 512 (1037 - 256) ∧
      ¬ certifiesMainnet 128 (501 - 256) ∧ ¬ certifiesMainnet 32 (321 - 256) ∧
      ¬ certifiesMainnet 1024 1037 ∧ ¬ certifiesMainnet 512 1037 ∧
      ¬ certifiesMainnet 128 501 ∧ ¬ certifiesMainnet 32 321 := by
  decide

end EthLib.Consensus.DirectSafety
