import EthLib.Consensus.Proofs.Transition.Totality.Potential
import EthLib.Consensus.Proofs.Transition.Totality.ReserveCredits

/-!
# A constructed-state control for the reserve rewards at PQ

One closed PQ state `s0` on the minimal preset, at slot 80 (epoch 10), with `PQ_FORK_EPOCH := 9`.
It is a constructed state, not a run reached from genesis. The file has no `module` header, so
the kernel reads the bodies of the definitions it evaluates.

Validator 0 is active, holds 32 ETH and set all three flags in epoch 9.
Validators 1 to 3 are unscheduled reserve validators of 32 ETH each, with a full reserve exit at
epoch 10: exit and withdrawal 10. They are in the reserve at epoch 9 and leave it at epoch 10.

So the curve reads only validator 0, 32 ETH, while the reserve rewards pay all three.
The control evaluates `processReserveRewards` in the kernel and reads:

- each departing validator is credited 8 693 836 Gwei, 26 081 508 Gwei in all;
- the supply potential at epoch 11 rises by exactly that sum, so the reserve stage raises it;
- that sum exceeds the epoch issuance bound before Altair at the budget of all effective balances,
  128 ETH, which is 22 897 408 Gwei;
- the reserve issuance bound, 28 979 451 Gwei, covers it.
-/

namespace EthLib.Consensus.PqReserveEdgeControl

open Base Uint64

/-- The minimal configuration, with PQ from epoch 9. -/
def controlConfig : Config := { Config.minimal with PQ_FORK_EPOCH := 9 }

/-- An active validator of 32 ETH with no exit. -/
def activeRecord : Validator :=
  ⟨⟨Vector.replicate 48 1⟩, Vector.replicate 32 2, 32000000000, false, 0, 0, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH⟩

/-- An unscheduled reserve validator of 32 ETH with a full reserve exit at epoch 10. -/
def departingRecord (tag : UInt8) : Validator :=
  ⟨⟨Vector.replicate 48 tag⟩, Vector.replicate 32 2, 32000000000, false, 5, FAR_FUTURE_EPOCH, 10,
    10⟩

/-- A bid with no value, for the payload fields of the state. -/
def emptyBid : ExecutionPayloadBid Preset.minimal .pq where
  parentBlockHash := Vector.replicate 32 0
  parentBlockRoot := Vector.replicate 32 0
  blockHash := Vector.replicate 32 0
  prevRandao := Vector.replicate 32 0
  feeRecipient := Vector.replicate 20 0
  gasLimit := 0
  builderIndex := BUILDER_INDEX_SELF_BUILD
  slot := 79
  value := 0
  executionPayment := 0
  blobKzgCommitments := ⟨#[], fun h => absurd h (by decide)⟩
  executionRequestsRoot := Vector.replicate 32 0

/-- The control state at slot 80, with the given last three records and balances. -/
def controlStateWith (departing : UInt8 → Validator) (balances : Array Gwei)
    (sized : balances.size = 4) : BeaconState Preset.minimal .pq where
  genesisTime := 0
  genesisValidatorsRoot := Vector.replicate 32 0
  slot := 80
  forkVersions := ⟨Vector.replicate 4 0, Vector.replicate 4 0, 0⟩
  latestBlockHeader := ⟨79, 0, Vector.replicate 32 0, Vector.replicate 32 0, Vector.replicate 32 0⟩
  blockRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  stateRoots := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  historicalRoots := ⟨#[], Nat.zero_le _⟩
  eth1Data := fun h => absurd h (by decide)
  eth1DataVotes := fun h => absurd h (by decide)
  eth1DepositIndex := fun h => absurd h (by decide)
  validators := .ofData #[activeRecord, departing 2, departing 3, departing 4]
    (fun h => absurd h (by decide))
  balances := ⟨balances, fun _ => by rw [sized]; decide⟩
  randaoMixes := .ofVector (Vector.replicate _ (Vector.replicate 32 0))
  slashings := .ofVector (Vector.replicate _ 0)
  previousEpochAttestations := fun h => absurd h (by decide)
  currentEpochAttestations := fun h => absurd h (by decide)
  previousEpochParticipation := fun _ => ⟨#[7, 0, 0, 0], fun h => absurd h (by decide)⟩
  currentEpochParticipation := fun _ => ⟨#[0, 0, 0, 0], fun h => absurd h (by decide)⟩
  justificationBits := ⟨Vector.replicate _ false⟩
  previousJustifiedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  currentJustifiedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  finalizedCheckpoint := ⟨8, Vector.replicate 32 0⟩
  inactivityScores := fun _ => ⟨#[0, 0, 0, 0], fun h => absurd h (by decide)⟩
  currentSyncCommittee := fun h => absurd h.2 (by decide)
  nextSyncCommittee := fun h => absurd h.2 (by decide)
  latestExecutionPayloadHeader := fun h => absurd h.2 (by decide)
  latestBlockHash := fun _ => Vector.replicate 32 0
  nextWithdrawalIndex := fun _ => 0
  nextWithdrawalValidatorIndex := fun _ => 0
  historicalSummaries := fun _ => ⟨#[], Nat.zero_le _⟩
  depositRequestsStartIndex := fun h => absurd h.2 (by decide)
  depositBalanceToConsume := fun _ => 0
  exitBalanceToConsume := fun _ => 0
  earliestExitEpoch := fun _ => 0
  consolidationBalanceToConsume := fun _ => 0
  earliestConsolidationEpoch := fun _ => 0
  pendingDeposits := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingPartialWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  pendingConsolidations := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  proposerLookahead := fun _ => Vector.replicate _ 0
  builders := fun _ => ⟨#[]⟩
  nextWithdrawalBuilderIndex := fun _ => 0
  executionPayloadAvailability := fun _ => ⟨Vector.replicate _ false⟩
  builderPendingPayments := fun _ => .ofVector (Vector.replicate _ BuilderPendingPayment.empty)
  builderPendingWithdrawals := fun _ => ⟨#[]⟩
  latestExecutionPayloadBid := fun _ => emptyBid
  payloadExpectedWithdrawals := fun _ => ⟨#[], fun h => absurd h (by decide)⟩
  ptcWindow := fun _ => .ofVector (Vector.replicate _ (Vector.replicate _ 0))
  validatorPqRegistrations := fun _ => ⟨#[]⟩
  builderPqRegistrations := fun _ => ⟨#[]⟩
  validatorPreregistrations := fun _ => ⟨#[]⟩

/-- The control state whose last three validators leave the reserve at epoch 10. -/
abbrev controlState := controlStateWith departingRecord

/-- The state before the reserve rewards: every balance is 32 ETH. -/
def s0 : BeaconState Preset.minimal .pq :=
  controlState #[32000000000, 32000000000, 32000000000, 32000000000] rfl

/-- The state after them: each departing validator gains 8 693 836 Gwei. -/
def t0 : BeaconState Preset.minimal .pq :=
  controlState #[32000000000, 32008693836, 32008693836, 32008693836] rfl

/-- The root of the curve, 32 ETH, is 178 885 Gwei^(1/2). -/
theorem root_curve : integerSquareroot (32000000000 : UInt64) = 178885 := by
  apply UInt64.toNat_inj.mp
  rw [toNat_integerSquareroot]
  exact (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm

/-- The base reward per increment of the curve, 32 ETH, is 357 771 Gwei. -/
theorem perIncrement_curve :
    getBaseRewardPerIncrement Preset.minimal 32000000000 = .ok 357771 := by
  unfold getBaseRewardPerIncrement
  rw [root_curve]
  rfl

/-- The curve reads the active validator only: 32 ETH. -/
theorem curve_s0 : getBaseRewardTotal controlConfig s0 = .ok 32000000000 := by
  decide +kernel

/-- Constructed state: the reserve rewards succeed and credit the three departing validators
8 693 836 Gwei each.

The kernel evaluates the whole stage. -/
theorem reserveRewards_balances_s0 :
    (processReserveRewards controlConfig s0 (Nat.le_refl _)).map (·.balances.data) =
      .ok #[32000000000, 32008693836, 32008693836, 32008693836] := by
  decide +kernel

/-- Constructed state: the reserve stage raises the supply potential at epoch 11 by its credits,
26 081 508 Gwei. The slashed balances are zero, so the rest of the potential rises by as much. -/
theorem supplyPotential_reserveRewards_s0 :
    ∃ t, processReserveRewards controlConfig s0 (Nat.le_refl _) = .ok t ∧
      supplyPotential t 11 = supplyPotential s0 11 + 26081508 ∧
      slashedBalanceSum t = 0 := by
  have balances := reserveRewards_balances_s0
  cases computed : processReserveRewards controlConfig s0 (Nat.le_refl _) with
  | error e => rw [computed] at balances; cases balances
  | ok t =>
    rw [computed] at balances
    simp only [Except.map, Except.ok.injEq] at balances
    obtain ⟨validators, pending, slashings, -⟩ := processReserveRewards_frame computed
    have same : supplyPotential t 11 = supplyPotential t0 11 ∧
        slashedBalanceSum t = slashedBalanceSum t0 := by
      simp only [supplyPotential, slashedBalanceSum, pendingDepositSum, validators, pending,
        slashings, balances]
      exact ⟨rfl, rfl⟩
    have values : supplyPotential t0 11 = supplyPotential s0 11 + 26081508 ∧
        slashedBalanceSum t0 = 0 := by
      decide +kernel
    exact ⟨t, rfl, same.1.trans values.1, same.2.trans values.2⟩

/-- Constructed state: the credits exceed the issuance bound before Altair at the budget of all
effective balances, and the reserve issuance covers them.

That bound, `Preset.epochIssuanceBeforeAltair` in `SupplyBeforeAltair`, is the base reward factor
times two more than the root of the budget; its module is upstream-blocked, so it is written out.

The reserve of epoch 9 holds 96 ETH, and the curve reads 32 ETH, at 357 771 Gwei per increment. -/
theorem credits_exceed_issuance :
    effectiveBalanceSum s0 = 128000000000 ∧
      Preset.minimal.BASE_REWARD_FACTOR.toNat * (Nat.sqrt 128000000000 + 2) = 22897408 ∧
      22897408 < 26081508 ∧
      reserveEffectiveSum controlConfig.PQ_FORK_EPOCH s0 (getPreviousEpoch s0) = 96000000000 ∧
      getBaseRewardTotal controlConfig s0 = .ok 32000000000 ∧
      getBaseRewardPerIncrement Preset.minimal 32000000000 = .ok 357771 ∧
      Preset.minimal.reserveIssuance 96000000000 357771 = 28979451 ∧
      26081508 ≤ 28979451 := by
  have root : Nat.sqrt 128000000000 = 357770 := (Nat.eq_sqrt.mpr ⟨by decide, by decide⟩).symm
  refine ⟨by decide +kernel, by rw [root]; rfl, by decide, by decide +kernel, curve_s0,
    perIncrement_curve, by decide, by decide⟩

/-! ## A separating pair: the departing stake drives the excess

`s1` differs from `s0` only in the exits of validators 1 to 3, which stay in the reserve.
Both states have the same registry size, balances, effective balances, budget and active set. -/

/-- A reserve validator of 32 ETH that stays in the reserve. -/
def stayingRecord (tag : UInt8) : Validator :=
  ⟨⟨Vector.replicate 48 tag⟩, Vector.replicate 32 2, 32000000000, false, 5, FAR_FUTURE_EPOCH,
    FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH⟩

/-- The state whose three reserve validators stay in the reserve. -/
def s1 : BeaconState Preset.minimal .pq :=
  controlStateWith stayingRecord #[32000000000, 32000000000, 32000000000, 32000000000] rfl

/-- Constructed states: the same budget pays 13 040 718 Gwei when the reserve stays on the curve and
26 081 508 Gwei when it leaves it. The departing stake, 96 ETH against none, is the only observable
that separates them, and `reserveIssuanceAt` reads the previous reserve on both. -/
theorem separating_pair :
    effectiveBalanceSum s1 = effectiveBalanceSum s0 ∧
      s1.balances.data = s0.balances.data ∧
      (processReserveRewards controlConfig s1 (Nat.le_refl _)).map (·.balances.data) =
        .ok #[32000000000, 32004346906, 32004346906, 32004346906] ∧
      getBaseRewardTotal controlConfig s1 = .ok 128000000000 ∧
      reserveDepartingSum controlConfig.PQ_FORK_EPOCH s0 = 96000000000 ∧
      reserveDepartingSum controlConfig.PQ_FORK_EPOCH s1 = 0 ∧
      Preset.minimal.reserveIssuanceAt controlConfig s1 = 14489685 ∧
      Preset.minimal.reserveIssuanceAt controlConfig s0 = 28979451 := by
  decide +kernel

/-! ## Mainnet-like numbers

Arithmetic on the mainnet preset, with the rate of each curve computed by
`getBaseRewardPerIncrement`. Amounts are in Gwei; 1 ETH is 10^9 Gwei.

- Steady state: 32M ETH active and 3.2M ETH in the reserve, no departures. The curve is 35.2M ETH
  at 341 Gwei per increment. The reserve issuance is 0.92 ETH per epoch, and the issuance bound of
  the whole curve is 10.13 ETH per epoch.
- Exit wave: the whole 3.2M ETH reserve exits at once onto a 32M ETH curve at 357 per increment.
  The departing part is 0.96 ETH, charged at that epoch only.
- Extreme wave: the same 3.2M ETH leaves a curve of one 32 ETH validator, at 357 771 per
  increment: 966 ETH, once.
- The uniform rate ceiling, one increment of curve at 2 023 907 per increment, charges 32M ETH of
  departures 54 645 ETH in all, once.
- The worst-case term the ruling rejects, the budget 2^57 at that ceiling rate, is 246 101 ETH for
  every epoch, against a pre-Altair issuance bound of 24.3 ETH per epoch. -/

/-- Mainnet-like numbers for the steady state, the exit waves and the rejected per-epoch term. -/
theorem mainnet_like :
    getBaseRewardPerIncrement Preset.mainnet 35200000000000000 = .ok 341 ∧
      Preset.mainnet.reserveIssuance 3200000000000000 341 = 920700000 ∧
      Preset.mainnet.BASE_REWARD_FACTOR.toNat * (Nat.sqrt 35200000000000000 + 2) * 54 / 64 =
        10131298128 ∧
      getBaseRewardPerIncrement Preset.mainnet 32000000000000000 = .ok 357 ∧
      Preset.mainnet.reserveIssuance 3200000000000000 357 = 963900000 ∧
      getBaseRewardPerIncrement Preset.mainnet 32000000000 = .ok 357771 ∧
      Preset.mainnet.reserveIssuance 3200000000000000 357771 = 965981700000 ∧
      getBaseRewardPerIncrement Preset.mainnet 1000000000 = .ok 2023907 ∧
      Preset.mainnet.reserveIssuance 32000000000000000 2023907 = 54645489000000 ∧
      Preset.mainnet.reserveIssuance (2 ^ 57) 2023907 = 246101403768341 ∧
      Preset.mainnet.BASE_REWARD_FACTOR.toNat * (Nat.sqrt (2 ^ 57) + 2) = 24296004096 := by
  decide +kernel

end EthLib.Consensus.PqReserveEdgeControl
