module

public import EthLib.Consensus.Proofs.DirectSafety.Safety
public import EthLib.Consensus.Proofs.Transition.RingHolds
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCarriesDrain
public import EthLib.Consensus.Proofs.StakeFall.Window
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.Transition.FinalizedEpoch

/-!
# Direct accountable safety at PQ: the drifts, the prices and the balance law

It splits a tail's drift into its membership and balance parts and states the core balance law.

`AccountableBound` states the bound and reduces it to the two laws.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The prices of a key along a tail -/

/-- The unslashed keys of the next epoch's FFG voters.

From PQ they are the next core that the ring holds. -/
noncomputable def nextRefKeys {fork : Fork} (s : BeaconState preset fork) :
    Finset BLSPubkey := by
  classical
  exact (keysAt s (justificationVoters s (getCurrentEpoch s + 1))).filter (¬ SlashedAt s ·)

/-- The unslashed keys of the cores a state holds: its previous, current and next. -/
noncomputable def heldRefKeys {fork : Fork} (s : BeaconState preset fork) :
    Finset BLSPubkey :=
  recentRefKeys s ∪ nextRefKeys s

/-- A key's least effective balance over the states of the tail where a held core has it.

It is `none` when no state of the tail holds the key. -/
noncomputable def minWeight {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → BLSPubkey → Option Nat
  | _, .nil => fun k => by
    classical
    exact if k ∈ heldRefKeys x.state then some (effectiveWeight x.state k) else none
  | y, .snoc pre _ => fun k => by
    classical
    exact if k ∈ heldRefKeys y.state then
      some (((minWeight pre k).map (min · (effectiveWeight y.state k))).getD
        (effectiveWeight y.state k))
    else minWeight pre k

/-- A key that the end of a tail holds has a least price, at most its price there. -/
theorem minWeight_le_end {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    {k : BLSPubkey} (held : k ∈ heldRefKeys y.state) :
    (minWeight tail k).getD 0 ≤ effectiveWeight y.state k := by
  cases tail with
  | nil => simp [minWeight, held]
  | snoc pre step =>
    simp only [minWeight, held, ite_true, Option.getD_some]
    cases minWeight pre k <;> simp

/-- A key that the start of a tail holds has a least price, at most its price there. -/
theorem minWeight_le_start {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    {k : BLSPubkey} (held : k ∈ heldRefKeys x.state) :
    ∃ w, minWeight tail k = some w ∧ w ≤ effectiveWeight x.state k := by
  induction tail with
  | nil => exact ⟨_, by simp [minWeight, held], le_rfl⟩
  | snoc pre step ih =>
    obtain ⟨w, eq, le⟩ := ih
    simp only [minWeight, eq]
    split
    · exact ⟨_, rfl, (min_le_left _ _).trans le⟩
    · exact ⟨w, rfl, le⟩

/-- The recent FFG voters of a state are among the keys its cores hold. -/
theorem recentRefKeys_subset_heldRefKeys {fork : Fork} (s : BeaconState preset fork) :
    recentRefKeys s ⊆ heldRefKeys s :=
  Finset.subset_union_left

/-! ## The drift split into membership and balances -/

/-- The membership part of the drift of a tail, with each key at its least held price.

A key of the reference set that is no recent voter at the end counts twice.

A recent voter at the end outside the reference set counts once.

A key of the boundary stake counts twice. -/
noncomputable def coreMembershipDrift {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) : Nat := by
  classical
  exact 2 * (∑ k ∈ ((refKeys x.state).filter (¬ SlashedAt y.state ·)).filter
        (· ∉ recentRefKeys y.state), (minWeight tail k).getD 0) +
    (∑ k ∈ (recentRefKeys y.state).filter (· ∉ refKeys x.state), (minWeight tail k).getD 0) +
    2 * (∑ k ∈ recentRefKeys y.state \ refKeys y.state, (minWeight tail k).getD 0)

/-- The balance part of a tail's drift: the falls to the least held price and the rises from it.

Each unslashed reference key counts twice its fall from the start.

Each boundary key counts twice, and each recent voter at the end once, its rise to the end. -/
noncomputable def coreBalanceDrift {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) : Nat := by
  classical
  exact 2 * (∑ k ∈ (refKeys x.state).filter (¬ SlashedAt y.state ·),
        (effectiveWeight x.state k - (minWeight tail k).getD 0)) +
    2 * (∑ k ∈ recentRefKeys y.state \ refKeys y.state,
        (effectiveWeight y.state k - (minWeight tail k).getD 0)) +
    ∑ k ∈ recentRefKeys y.state, (effectiveWeight y.state k - (minWeight tail k).getD 0)

/-- The drift of a tail's end is at most its membership part plus its balance part. -/
theorem stateDrift_le_coreMembershipDrift_add {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) :
    stateDrift x y ≤ coreMembershipDrift tail + coreBalanceDrift tail := by
  classical
  -- A reference key that stays a recent voter falls to at most its least price.
  --
  -- One that leaves loses its whole weight: its fall to its least price, then that price.
  have loss : referenceLoss x y ≤
      (∑ k ∈ (refKeys x.state).filter (¬ SlashedAt y.state ·),
        (effectiveWeight x.state k - (minWeight tail k).getD 0)) +
      ∑ k ∈ ((refKeys x.state).filter (¬ SlashedAt y.state ·)).filter
        (· ∉ recentRefKeys y.state), (minWeight tail k).getD 0 := by
    unfold referenceLoss
    rw [Finset.sum_filter (· ∉ recentRefKeys y.state), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases recent : k ∈ recentRefKeys y.state
    · have least := minWeight_le_end tail (recentRefKeys_subset_heldRefKeys _ recent)
      simp only [Models.supported, recent, ite_true, not_true_eq_false, ite_false]
      omega
    · simp only [Models.supported, recent, ite_false, not_false_eq_true, ite_true]
      omega
  -- A boundary key's weight is its least price and its rise from it.
  have boundary : boundaryStake y ≤
      (∑ k ∈ recentRefKeys y.state \ refKeys y.state, (minWeight tail k).getD 0) +
      ∑ k ∈ recentRefKeys y.state \ refKeys y.state,
        (effectiveWeight y.state k - (minWeight tail k).getD 0) := by
    unfold boundaryStake Models.stake
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => by omega
  -- A recent voter at `y` from the reference set rises from at least its least price.
  --
  -- Another one gains its whole weight: its least price, then its rise from it.
  have gain : referenceGain x y ≤
      (∑ k ∈ recentRefKeys y.state,
        (effectiveWeight y.state k - (minWeight tail k).getD 0)) +
      ∑ k ∈ (recentRefKeys y.state).filter (· ∉ refKeys x.state), (minWeight tail k).getD 0 := by
    unfold referenceGain
    rw [Finset.sum_filter (· ∉ refKeys x.state), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases reference : k ∈ refKeys x.state
    · obtain ⟨w, eq, le⟩ := minWeight_le_start tail
        (recentRefKeys_subset_heldRefKeys _ (refKeys_subset_recentRefKeys _ reference))
      simp only [Models.supported, reference, ite_true, not_true_eq_false, ite_false, eq,
        Option.getD_some]
      omega
    · simp only [Models.supported, reference, ite_false, not_false_eq_true, ite_true]
      omega
  unfold stateDrift coreMembershipDrift coreBalanceDrift
  omega

/-! ## The PQ churn caps, the window and its queued exits -/

/-- The largest PQ total: `CORE_SIZE + ORBIT_SIZE` members at `MAX_EFFECTIVE_BALANCE_ELECTRA`. -/
def ringTotalCap (config : Config) (preset : Preset) : Nat :=
  (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat

/-- An amount rounded down to a whole number of increments. -/
def roundDownToIncrement (preset : Preset) (amount : Nat) : Nat :=
  amount - amount % preset.EFFECTIVE_BALANCE_INCREMENT.toNat

/-- The exit churn of one PQ epoch at the largest PQ total, as EIP-8061 computes it. -/
def exitChurnCapPq (config : Config) (preset : Preset) : Nat :=
  roundDownToIncrement preset (max config.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
    (ringTotalCap config preset / config.CHURN_LIMIT_QUOTIENT_GLOAS.toNat))

/-- The consolidation churn of one PQ epoch at the largest PQ total. -/
def consolidationChurnCapPq (config : Config) (preset : Preset) : Nat :=
  roundDownToIncrement preset
    (ringTotalCap config preset / config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat)

/-- The epochs of a window from `x` up to epoch `high + 1`. -/
def windowEpochs (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  high + 1 - (getCurrentEpoch x.state).toNat

/-- The exits queued at `x` that land in the window.

It is the stake of the current or next core whose exit epoch is set and at most `high + 1`.

The state stores each exit epoch, so the term is observed at `x`. -/
noncomputable def windowQueuedCoreExitStake (x : ForkedBeaconState preset) (high : Nat) : Nat := by
  classical
  exact Models.stake (effectiveWeight x.state) ((refKeys x.state ∪ nextRefKeys x.state).filter
    fun k => ∃ v ∈ x.state.validators.data.toList, v.pubkey = k ∧ v.exitEpoch ≠ FAR_FUTURE_EPOCH ∧
      v.exitEpoch.toNat ≤ high + 1)

/-! ## The opening rotation and the stake fit -/

/-- The rotation that `x` inherits from the two core updates before it, priced at `x`.

The update before the last left the previous core's keys outside the current one: three times.

The last update dropped current keys from the next core, twice, and admitted next keys, once. -/
noncomputable def openingRotation (x : ForkedBeaconState preset) : Nat :=
  3 * boundaryStake x +
    2 * Models.stake (effectiveWeight x.state) (refKeys x.state \ nextRefKeys x.state) +
    Models.stake (effectiveWeight x.state) (nextRefKeys x.state \ refKeys x.state)

/-- A full core and a full orbit at the PQ cap fit `2 * 10^17` Gwei. -/
def RingStakeFits (config : Config) (preset : Preset) : Prop :=
  (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat ≤
    2 * 10 ^ 17

/-- The mainnet stake fits. -/
theorem RingStakeFits.mainnet : RingStakeFits Config.mainnet Preset.mainnet := by
  unfold RingStakeFits; decide

/-- The minimal stake fits. -/
theorem RingStakeFits.minimal : RingStakeFits Config.minimal Preset.minimal := by
  unfold RingStakeFits; decide

/-! ## The balance charges observed at `x` and on a tail -/

/-- The first position of the registry that holds a key. -/
def keyPosition {fork : Fork} (s : BeaconState preset fork) (k : BLSPubkey) : Nat :=
  s.validators.data.toList.findIdx (·.pubkey == k)

/-- How far the effective balance at a position lies above its balance and the downward band. -/
def openingDeficitAt (s : ForkedBeaconState preset) (i : Nat) : Nat :=
  effectiveAt s i - (actualBalanceAt s i + preset.downwardBand)

/-- How far the balance at a position below its cap lies above its effective balance and the band.

At its cap the position's rise is bounded by its cap's rise, so it counts zero there. -/
def openingSurplusAt (s : ForkedBeaconState preset) (i : Nat) : Nat :=
  if effectiveAt s i < StakeFall.capAt s i then
    actualBalanceAt s i - (effectiveAt s i + preset.upwardBand)
  else 0

/-- The opening deficit of `x`: each reference key's deficit at its first position. -/
noncomputable def openingDeficit (x : ForkedBeaconState preset) : Nat :=
  ∑ k ∈ refKeys x.state, openingDeficitAt x (keyPosition x.state k)

/-- The opening surplus of `x`: the surplus of every position of its registry.

It covers keys that a core holds only after `x`, which the rise charges also read. -/
noncomputable def openingSurplus (x : ForkedBeaconState preset) : Nat :=
  ∑ i ∈ Finset.range x.state.validators.data.size, openingSurplusAt x i

/-- The events of a tail's balance replay to epoch `high + 1`, or none if it fails. -/
noncomputable def tailEvents {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    (high : Nat) : List (BalanceEvent preset) :=
  ((tail.balanceEvents high).toOption).getD []

/-- The charges of the falls: each reference key's penalties and partials at its first position. -/
noncomputable def fallChargesAt (x : ForkedBeaconState preset)
    (events : List (BalanceEvent preset)) : Nat :=
  ∑ k ∈ refKeys x.state, (StakeFall.penalties (keyPosition x.state k) events +
    StakeFall.partials (keyPosition x.state k) events)

/-- The charges of the rises of the keys `S` held at `u`, each at its first position at `u`.

Each key pays its credits, the window term, its opening surplus at `x` and its cap's rise.

The cap's rise counts at most the key's effective balance at `u`, as for a key absent at `x`. -/
noncomputable def riseChargesAt (x u : ForkedBeaconState preset) (S : Finset BLSPubkey)
    (events : List (BalanceEvent preset)) : Nat :=
  ∑ k ∈ S, (StakeFall.credits (keyPosition u.state k) events + StakeFall.windowTerm preset +
    openingSurplusAt x (keyPosition u.state k) +
      min (StakeFall.capAt u (keyPosition u.state k) - StakeFall.capAt x (keyPosition u.state k))
        (effectiveAt u (keyPosition u.state k)))

/-- The balance charges a tail observes, at the weights of `coreBalanceDrift`.

The falls of `x`'s reference keys count twice, and the rises of the recent voters at its end once.

The rises of its boundary keys count twice more. -/
noncomputable def balanceChargesAt {x u : ForkedBeaconState preset}
    (tail : Run config checks x u) (high : Nat) : Nat :=
  2 * fallChargesAt x (tailEvents tail high) +
    riseChargesAt x u (recentRefKeys u.state) (tailEvents tail high) +
    2 * riseChargesAt x u (recentRefKeys u.state \ refKeys u.state) (tailEvents tail high)

/-- The largest balance charges that a tail observes, up to epoch `high + 1`. -/
noncomputable def derivedBalanceCharges {x : ForkedBeaconState preset} (high : Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => balanceChargesAt (Run.nil : Run config checks x x) high
  | y, .snoc pre step =>
    if (getCurrentEpoch y.state).toNat ≤ high + 1 then
      max (derivedBalanceCharges high pre) (balanceChargesAt (pre.snoc step) high)
    else derivedBalanceCharges high pre

/-- The balance charges at an in-horizon end of a tail are at most the tail's observed charges. -/
theorem balanceChargesAt_le_derived {x y : ForkedBeaconState preset} (high : Nat)
    (tail : Run config checks x y) (within : (getCurrentEpoch y.state).toNat ≤ high + 1) :
    balanceChargesAt tail high ≤ derivedBalanceCharges high tail := by
  cases tail with
  | nil => exact le_rfl
  | snoc pre step =>
    simp only [derivedBalanceCharges, within, ite_true]
    exact le_max_right _ _

/-- A step keeps or raises the observed balance charges. -/
theorem derivedBalanceCharges_le_snoc {x m n : ForkedBeaconState preset} (high : Nat)
    (pre : Run config checks x m) (step : Step config checks m n) :
    derivedBalanceCharges high pre ≤ derivedBalanceCharges high (pre.snoc step) := by
  simp only [derivedBalanceCharges]
  split
  · exact le_max_left _ _
  · exact le_rfl

/-- The balance budget observed at `x`.

It is the window term of each reference key and its opening deficit, at the fall weight 2. -/
noncomputable def coreBalanceBudget (x : ForkedBeaconState preset) (_high : Nat) : Nat :=
  2 * (StakeFall.windowTerm preset * (refKeys x.state).card + openingDeficit x)

/-- The law on every prefix of a tail from PQ (pq-orbit-swarm task 381).

The balance drift fits `balance x high` and the balance charges the tail observes.

The charges stay observed until pq-orbit-swarm task 459 prices them a priori. -/
def CoreBalanceLaw (balance : ForkedBeaconState preset → Nat → Nat) : Prop :=
  ∀ {g x u : ForkedBeaconState preset}
  (shared : Run config checks g x) (tail : Run config checks x u) (high : Nat),
  -- The run starts at genesis, and the preset orders its caps and keeps its ring window.
  Genesis (config := config) (checks := checks) g → CapOrder preset → RingWindow preset →
  -- The band, the upgrade's delays, a withdrawal delay of an epoch or more, two slots an epoch.
  preset.IncrementWithinUpwardBand → config.UpgradeDelayFits →
  1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat → 2 ≤ preset.SLOTS_PER_EPOCH.toNat →
  -- The registry at `x` has room up to a horizon past the window.
  ∀ horizon : Epoch, AnchorRegistryRoom preset x.state horizon → high + 1 ≤ horizon.toNat →
  -- A random-oracle (hash) premise: no two keys of the run derive one legacy key (SHAKE256).
  ¬ LegacyKeyCollision shared.legacyKeys →
  -- The upgrade is in the shared prefix, and the tail ends in the window.
  PqInSharedPrefix x → (getCurrentEpoch u.state).toNat ≤ high + 1 →
    coreBalanceDrift tail ≤ balance x high + balanceChargesAt tail high
