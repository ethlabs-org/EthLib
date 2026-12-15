module

public import EthLib.Consensus.Proofs.DirectSafety.Safety
public import EthLib.Consensus.Proofs.Transition.RingHolds
public import EthLib.Consensus.Proofs.Transition.Totality.Bound
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinCarriesDrain
public import EthLib.Consensus.Proofs.StakeFall.Window
public import EthLib.Consensus.Proofs.ForkChoice.BlockRuns
import EthLib.Consensus.Proofs.Transition.FinalizedEpoch

/-!
# Direct accountable safety at PQ with an a priori core drift

It reduces the bound to a core membership law and a core balance law on each prefix of a tail.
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

/-! ## The a priori membership budget -/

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

/-- The core entry churn of one PQ epoch at the largest PQ total, half the consolidation churn. -/
def coreEntryChurnCapPq (config : Config) (preset : Preset) : Nat :=
  max preset.EFFECTIVE_BALANCE_INCREMENT.toNat (ringTotalCap config preset) /
    config.CONSOLIDATION_CHURN_LIMIT_QUOTIENT.toNat / 2

/-- The core churn charge of a window of `epochs` epochs.

The boundary stake is folded into the departures and displacements of the window. -/
def coreChurnBudget (config : Config) (preset : Preset) (epochs : Nat) : Nat :=
  -- The bank, `core_entry_balance`, is at most one PQ cap.
  let bank := preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
  -- Departures are the exit and consolidation churn, plus one overshoot of each queue.
  let departures :=
    epochs * (exitChurnCapPq config preset + consolidationChurnCapPq config preset) +
      2 * preset.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
  -- An entry of the core entry churn or of the bank counts three times: it joins and displaces.
  --
  -- A departure counts five times.
  --
  -- It leaves, and its balance pays for an entrant that joins and one that displaces.
  3 * (bank + epochs * coreEntryChurnCapPq config preset) + 5 * departures

/-- On mainnet the core churn charge is 26,624 ETH plus 4,224 ETH per epoch.

With the 8,192 ETH cap before spec c49bb00df it was 106,496 ETH plus 16,896 ETH per epoch. -/
theorem coreChurnBudget_mainnet (epochs : Nat) :
    coreChurnBudget Config.mainnet Preset.mainnet epochs =
      (26624 + 4224 * epochs) * 1000000000 := by
  have exit : exitChurnCapPq Config.mainnet Preset.mainnet = 512000000000 := by decide
  have consolidation : consolidationChurnCapPq Config.mainnet Preset.mainnet = 256000000000 := by
    decide
  have entry : coreEntryChurnCapPq Config.mainnet Preset.mainnet = 128000000000 := by decide
  have cap : Preset.mainnet.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat = 2048000000000 := by decide
  unfold coreChurnBudget
  dsimp only
  rw [exit, consolidation, entry, cap]
  omega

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

/-- The stake at `x` of the slashed members of its current and next cores.

Their seats refill when they leave, outside the core entry churn, and pay for displacements. -/
noncomputable def slashedCoreStake (x : ForkedBeaconState preset) : Nat := by
  classical
  exact Models.stake (effectiveWeight x.state)
    ((justificationKeys x.state ∪
        keysAt x.state (justificationVoters x.state (getCurrentEpoch x.state + 1))).filter
      (SlashedAt x.state ·))

/-- The a priori membership budget of a window from `x` up to epoch `high + 1`.

It adds five times the exits queued at `x` in the window and three times the slashed core stake.

A seat that either frees pays for an entrant and for its displacements. -/
noncomputable def coreMembershipBudget (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  coreChurnBudget config preset (windowEpochs x high) + 5 * windowQueuedCoreExitStake x high +
    3 * slashedCoreStake x

/-! ## Refills observed on the tails -/

/-- The caps of the validators at `y` that are slashed there but whose keys are unslashed at `x`.

It bounds the seats freed by slashing in a tail.

They refill outside the core entry churn, and pay for displacements. -/
noncomputable def refillsAt (x y : ForkedBeaconState preset) : Nat := by
  classical
  exact ((y.state.validators.data.toList.filter fun v =>
    v.slashed && !decide (SlashedAt x.state v.pubkey)).map fun v =>
      (withdrawalMaxEffectiveBalance preset y.fork v).toNat).sum

/-- The largest refill charge that a tail observes, up to epoch `high + 1`. -/
noncomputable def derivedRefills {x : ForkedBeaconState preset} (high : Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => refillsAt x x
  | y, .snoc pre _ =>
    if (getCurrentEpoch y.state).toNat ≤ high + 1 then
      max (derivedRefills high pre) (refillsAt x y)
    else derivedRefills high pre

/-- The refill charge at an in-horizon end of a tail is at most the tail's observed refills. -/
theorem refillsAt_le_derivedRefills {x y : ForkedBeaconState preset} (high : Nat)
    (tail : Run config checks x y) (within : (getCurrentEpoch y.state).toNat ≤ high + 1) :
    refillsAt x y ≤ derivedRefills high tail := by
  cases tail with
  | nil => exact le_rfl
  | snoc pre step =>
    simp only [derivedRefills, within, ite_true]
    exact le_max_right _ _

/-- A step keeps or raises the observed refills. -/
theorem derivedRefills_le_snoc {x m n : ForkedBeaconState preset} (high : Nat)
    (pre : Run config checks x m) (step : Step config checks m n) :
    derivedRefills high pre ≤ derivedRefills high (pre.snoc step) := by
  simp only [derivedRefills]
  split
  · exact le_max_left _ _
  · exact le_rfl

/-! ## Rises of departing members observed on the tails -/

/-- The keys that a state's current core holds and its next core drops, whose exit lands by then.

They leave the core when the next epoch starts, unslashed. -/
noncomputable def departingKeys {fork : Fork} (s : BeaconState preset fork) :
    Finset BLSPubkey := by
  classical
  exact (refKeys s \ nextRefKeys s).filter fun k =>
    ∃ v ∈ s.validators.data.toList, v.pubkey = k ∧
      v.exitEpoch.toNat ≤ (getCurrentEpoch s).toNat + 1

/-- The keys slashed at `x` that a state's current core holds and its next core drops.

The update that drops them credits their effective balance then, which a landing can raise. -/
noncomputable def slashedDroppedKeys {fork : Fork} (x : ForkedBeaconState preset)
    (s : BeaconState preset fork) : Finset BLSPubkey := by
  classical
  exact (justificationKeys s \ keysAt s (justificationVoters s (getCurrentEpoch s + 1))).filter
    (SlashedAt x.state ·)

/-- The rises that a tail observes in departing members, up to epoch `high + 1`.

At each epoch boundary it adds each departing key's balance above its least held price before.

It also adds each dropped key slashed at `x`: its balance above its balance at `x`. -/
noncomputable def derivedDepartureRise {x : ForkedBeaconState preset} (high : Nat) :
    {y : ForkedBeaconState preset} → Run config checks x y → Nat
  | _, .nil => 0
  | y, .snoc (middle := m) pre _ => by
    classical
    exact derivedDepartureRise high pre +
      if getCurrentEpoch m.state < getCurrentEpoch y.state ∧
          (getCurrentEpoch y.state).toNat ≤ high + 1 then
        (∑ k ∈ departingKeys y.state, (effectiveWeight y.state k - (minWeight pre k).getD 0)) +
          ∑ k ∈ slashedDroppedKeys x y.state,
            (effectiveWeight y.state k - effectiveWeight x.state k)
      else 0

/-- An in-horizon epoch boundary adds both of its rises to the observed departure rises. -/
theorem derivedDepartureRise_boundary {x m y : ForkedBeaconState preset} (high : Nat)
    (pre : Run config checks x m) (step : Step config checks m y)
    (boundary : getCurrentEpoch m.state < getCurrentEpoch y.state)
    (within : (getCurrentEpoch y.state).toNat ≤ high + 1) :
    derivedDepartureRise high pre +
        (∑ k ∈ departingKeys y.state, (effectiveWeight y.state k - (minWeight pre k).getD 0)) +
        ∑ k ∈ slashedDroppedKeys x y.state,
          (effectiveWeight y.state k - effectiveWeight x.state k) ≤
      derivedDepartureRise high (pre.snoc step) := by
  simp only [derivedDepartureRise, boundary, within, and_self, ite_true]
  omega

/-- A step keeps or raises the observed departure rises. -/
theorem derivedDepartureRise_le_snoc {x m n : ForkedBeaconState preset} (high : Nat)
    (pre : Run config checks x m) (step : Step config checks m n) :
    derivedDepartureRise high pre ≤ derivedDepartureRise high (pre.snoc step) := by
  simp only [derivedDepartureRise]
  exact Nat.le_add_right _ _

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

/-! ## The two laws and the bound -/

/-- An open law on every prefix of a tail from PQ: the membership drift fits its budget.

Its budget adds the observed opening rotation at `x`, refills and departure rises.

It also adds, once, what `x`'s departure queues carry above the PQ churns, `pinCarryExcess`.

That carry is extra bookings, so it counts at the departure weight 5 of the rule before 5f07d0fe8.

The restated budget of pq-orbit-swarm task 374 moves that weight to 2. -/
def CoreMembershipLaw : Prop := ∀ {g x u : ForkedBeaconState preset}
  (shared : Run config checks g x) (tail : Run config checks x u) (high : Nat),
  -- The run to `x` starts at genesis, the caps are ordered and the ring window holds.
  Genesis (config := config) (checks := checks) g → CapOrder preset → RingWindow preset →
  -- The departure queues obey their churn order, and the stake fits.
  ExitChurnOrder config → RingStakeFits config preset →
  -- The prefix's legacy keys do not collide.
  ¬ LegacyKeyCollision shared.legacyKeys →
  PqInSharedPrefix x → (getCurrentEpoch u.state).toNat ≤ high + 1 →
    coreMembershipDrift tail ≤
      coreMembershipBudget (config := config) x high + openingRotation x + 3 * refillsAt x u +
        3 * derivedDepartureRise high tail + 5 * pinCarryExcess (config := config) x.state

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

/-- The a priori core drift of a window: the membership budget and a balance budget. -/
noncomputable def coreDrift (balance : ForkedBeaconState preset → Nat → Nat)
    (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  coreMembershipBudget (config := config) x high + balance x high

/-- The a priori accountable-safety statement from PQ, for a balance budget.

The unslashed core stake at `x` is at most three times the accountable stake, plus six terms.

They are the core drift, and the observed opening rotation, refills and departure rises.

The fifth is what `x`'s queues carry above the PQ churns, at twice the membership weight 5.

The sixth is the balance charges each tail observes, until pq-orbit-swarm task 459 prices them. -/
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
          -- The refills of seats slashed in a tail are observed, not bounded a priori.
          --
          -- Each refill pays for an entrant and for its displacements, so it counts three times.
          6 * max (derivedRefills b.state.finalizedCheckpoint.epoch.toNat left)
            (derivedRefills b.state.finalizedCheckpoint.epoch.toNat right) +
          -- Departing members' rises above their least held price are observed too.
          6 * max (derivedDepartureRise b.state.finalizedCheckpoint.epoch.toNat left)
            (derivedDepartureRise b.state.finalizedCheckpoint.epoch.toNat right) +
          -- What `x`'s queues carry above the PQ churns, once on each tail.
          10 * pinCarryExcess (config := config) x.state +
          -- The balance charges each tail observes, until task 459 prices them a priori.
          2 * max (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat left)
            (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat right) ∨
      -- Otherwise the hash objects of the two runs contain hash evidence.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    -- Or two keys of the prefix derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision shared.legacyKeys

/-- A tail's observed drift is at most the core drift, the opening, its refills and its rises. -/
theorem derivedDrift_le_coreDrift {balance : ForkedBeaconState preset → Nat → Nat}
    (membership : CoreMembershipLaw (preset := preset) (config := config) (checks := checks))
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
        3 * derivedRefills high tail + 3 * derivedDepartureRise high tail +
        5 * pinCarryExcess (config := config) x.state + derivedBalanceCharges high tail := by
  refine derivedDrift_le_of_prefixes high start
    (fun pre => coreDrift (config := config) balance x high + openingRotation x +
      3 * derivedRefills high pre + 3 * derivedDepartureRise high pre +
      5 * pinCarryExcess (config := config) x.state + derivedBalanceCharges high pre)
    (fun pre step _ => Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (derivedRefills_le_snoc high pre step)) _)
      (Nat.mul_le_mul_left 3 (derivedDepartureRise_le_snoc high pre step))) _)
      (derivedBalanceCharges_le_snoc high pre step))
    (fun pre _ within => ?_) tail
  -- Each prefix splits into its membership and balance parts, and each fits its law.
  have split := stateDrift_le_coreMembershipDrift_add pre
  have member :=
    membership shared pre high genesis caps ring order fits keys upgraded within
  have balanced := balances shared pre high genesis caps ring bands delays withdrawDelay twoSlots
    horizon room inHorizon keys upgraded within
  have refills := refillsAt_le_derivedRefills high pre within
  have charged := balanceChargesAt_le_derived high pre within
  unfold coreDrift
  omega

/-- The a priori bound from PQ follows from the membership law and a balance law. -/
theorem accountableDriftBoundPq_of_laws {balance : ForkedBeaconState preset → Nat → Nat}
    (membership : CoreMembershipLaw (preset := preset) (config := config) (checks := checks))
    (balances : CoreBalanceLaw (config := config) (checks := checks) balance) :
    AccountableDriftBoundPq (config := config) (checks := checks) balance := by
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
      -- Each tail's observed drift fits the core drift, the opening, its refills and its rises.
      have onLeft := derivedDrift_le_coreDrift membership balances shared left _ genesis caps
        window order fits bands delays withdrawDelay twoSlots room inHorizon keys upgraded start
      have onRight := derivedDrift_le_coreDrift membership balances shared right _ genesis caps
        window order fits bands delays withdrawDelay twoSlots room inHorizon keys upgraded start
      have chargesLe := le_max_left
        (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat right)
      have chargesRe := le_max_right
        (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat right)
      have refillsLe := le_max_left (derivedRefills b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedRefills b.state.finalizedCheckpoint.epoch.toNat right)
      have refillsRe := le_max_right (derivedRefills b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedRefills b.state.finalizedCheckpoint.epoch.toNat right)
      have risesLe := le_max_left
        (derivedDepartureRise b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedDepartureRise b.state.finalizedCheckpoint.epoch.toNat right)
      have risesRe := le_max_right
        (derivedDepartureRise b.state.finalizedCheckpoint.epoch.toNat left)
        (derivedDepartureRise b.state.finalizedCheckpoint.epoch.toNat right)
      have both : max (derivedDrift b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedDrift b.state.finalizedCheckpoint.epoch.toNat right) ≤
          coreDrift (config := config) balance x b.state.finalizedCheckpoint.epoch.toNat +
            openingRotation x +
            3 * max (derivedRefills b.state.finalizedCheckpoint.epoch.toNat left)
              (derivedRefills b.state.finalizedCheckpoint.epoch.toNat right) +
            3 * max (derivedDepartureRise b.state.finalizedCheckpoint.epoch.toNat left)
              (derivedDepartureRise b.state.finalizedCheckpoint.epoch.toNat right) +
            5 * pinCarryExcess (config := config) x.state +
            max (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat left)
              (derivedBalanceCharges b.state.finalizedCheckpoint.epoch.toNat right) :=
        max_le (by omega) (by omega)
      exact .inl (.inl (by omega))
    · exact .inl (.inr hashes)
  · exact .inr collision
