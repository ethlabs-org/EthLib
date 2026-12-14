module

public import EthLib.Consensus.Proofs.DirectSafety.Safety
public import EthLib.Consensus.Proofs.Transition.RingHolds
public import EthLib.Consensus.Proofs.Transition.Totality.Bound

/-!
# Direct accountable safety at PQ with an a priori core drift

It reduces the bound to a core membership law and a core balance law on each prefix of a tail.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base Cryptography.Bls

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-! ## The prices of a key along a tail -/

/-- A key's effective balance at the last state of the tail where it is a recent FFG voter.

A key that is no recent voter on the tail keeps its effective balance at the start. -/
noncomputable def lastWeight {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → BLSPubkey → Nat
  | _, .nil => effectiveWeight x.state
  | y, .snoc pre _ => fun k => by
    classical
    exact if k ∈ recentRefKeys y.state then effectiveWeight y.state k else lastWeight pre k

/-- A key's effective balance at the first state of the tail where it is a recent FFG voter. -/
noncomputable def firstWeight {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → BLSPubkey → Option Nat
  | _, .nil => fun k => by
    classical
    exact if k ∈ recentRefKeys x.state then some (effectiveWeight x.state k) else none
  | y, .snoc pre _ => fun k => by
    classical
    exact match firstWeight pre k with
      | some w => some w
      | none => if k ∈ recentRefKeys y.state then some (effectiveWeight y.state k) else none

/-- A recent FFG voter at the end of a tail has its last price there. -/
theorem lastWeight_of_mem {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    {k : BLSPubkey} (member : k ∈ recentRefKeys y.state) :
    lastWeight tail k = effectiveWeight y.state k := by
  cases tail with
  | nil => rfl
  | snoc pre step => simp [lastWeight, member]

/-- A recent FFG voter at the start of a tail has its first price there. -/
theorem firstWeight_of_mem_start {x y : ForkedBeaconState preset} (tail : Run config checks x y)
    {k : BLSPubkey} (member : k ∈ recentRefKeys x.state) :
    firstWeight tail k = some (effectiveWeight x.state k) := by
  induction tail with
  | nil => simp [firstWeight, member]
  | snoc pre step ih => simp [firstWeight, ih]

/-! ## The drift split into membership and balances -/

/-- The membership part of the drift of a tail, with each key at the price of its own event.

A key of the reference set that is no recent voter at the end counts twice, at its last price.

A recent voter at the end outside the reference set counts once, at its first price.

The boundary stake counts twice. -/
noncomputable def coreMembershipDrift {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) : Nat := by
  classical
  exact 2 * (∑ k ∈ ((refKeys x.state).filter (¬ SlashedAt y.state ·)).filter
        (· ∉ recentRefKeys y.state), lastWeight tail k) +
    (∑ k ∈ (recentRefKeys y.state).filter (· ∉ refKeys x.state), (firstWeight tail k).getD 0) +
    2 * boundaryStake y

/-- The balance part of the drift of a tail.

Each unslashed reference key counts twice its fall from the start to its last price.

Each recent voter at the end counts once its rise from its first price. -/
noncomputable def coreBalanceDrift {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) : Nat := by
  classical
  exact 2 * (∑ k ∈ (refKeys x.state).filter (¬ SlashedAt y.state ·),
        (effectiveWeight x.state k - lastWeight tail k)) +
    ∑ k ∈ recentRefKeys y.state, (effectiveWeight y.state k - (firstWeight tail k).getD 0)

/-- The drift of a tail's end is at most its membership part plus its balance part. -/
theorem stateDrift_le_coreMembershipDrift_add {x y : ForkedBeaconState preset}
    (tail : Run config checks x y) :
    stateDrift x y ≤ coreMembershipDrift tail + coreBalanceDrift tail := by
  classical
  -- A reference key that stays a recent voter falls to its last price, which is its price at `y`.
  --
  -- One that leaves loses its whole weight: its fall to its last price, then that price.
  have loss : referenceLoss x y ≤
      (∑ k ∈ (refKeys x.state).filter (¬ SlashedAt y.state ·),
        (effectiveWeight x.state k - lastWeight tail k)) +
      ∑ k ∈ ((refKeys x.state).filter (¬ SlashedAt y.state ·)).filter
        (· ∉ recentRefKeys y.state), lastWeight tail k := by
    unfold referenceLoss
    rw [Finset.sum_filter (· ∉ recentRefKeys y.state), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases recent : k ∈ recentRefKeys y.state
    · simp [Models.supported, recent, lastWeight_of_mem tail recent]
    · simp only [Models.supported, recent, ite_false, not_false_eq_true, ite_true]
      omega
  -- A recent voter at `y` from the reference set rises from its price at `x`, its first price.
  --
  -- Another one gains its whole weight: its first price, then its rise from it.
  have gain : referenceGain x y ≤
      (∑ k ∈ recentRefKeys y.state, (effectiveWeight y.state k - (firstWeight tail k).getD 0)) +
      ∑ k ∈ (recentRefKeys y.state).filter (· ∉ refKeys x.state), (firstWeight tail k).getD 0 := by
    unfold referenceGain
    rw [Finset.sum_filter (· ∉ refKeys x.state), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases reference : k ∈ refKeys x.state
    · have first := firstWeight_of_mem_start tail (refKeys_subset_recentRefKeys _ reference)
      simp [Models.supported, reference, first]
    · simp only [Models.supported, reference, ite_false, not_false_eq_true, ite_true]
      omega
  unfold stateDrift coreMembershipDrift coreBalanceDrift
  omega

/-! ## The a priori membership budget -/

/-- The largest PQ total: `CORE_SIZE + ORBIT_SIZE` members at `MAX_EFFECTIVE_BALANCE_PQ`. -/
def ringTotalCap (config : Config) (preset : Preset) : Nat :=
  (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat) * preset.MAX_EFFECTIVE_BALANCE_PQ.toNat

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
  let bank := preset.MAX_EFFECTIVE_BALANCE_PQ.toNat
  -- Departures are the exit and consolidation churn, plus one overshoot of each queue.
  let departures :=
    epochs * (exitChurnCapPq config preset + consolidationChurnCapPq config preset) +
      2 * preset.MAX_EFFECTIVE_BALANCE_PQ.toNat
  -- An entry of the core entry churn or of the bank counts three times: it joins and displaces.
  --
  -- A departure counts five times.
  --
  -- It leaves, and its balance pays for an entrant that joins and one that displaces.
  3 * (bank + epochs * coreEntryChurnCapPq config preset) + 5 * departures

/-- On mainnet the core churn charge is 106,496 ETH plus 16,896 ETH per epoch. -/
theorem coreChurnBudget_mainnet (epochs : Nat) :
    coreChurnBudget Config.mainnet Preset.mainnet epochs =
      (106496 + 16896 * epochs) * 1000000000 := by
  have exit : exitChurnCapPq Config.mainnet Preset.mainnet = 2048000000000 := by decide
  have consolidation : consolidationChurnCapPq Config.mainnet Preset.mainnet = 1024000000000 := by
    decide
  have entry : coreEntryChurnCapPq Config.mainnet Preset.mainnet = 512000000000 := by decide
  have cap : Preset.mainnet.MAX_EFFECTIVE_BALANCE_PQ.toNat = 8192000000000 := by decide
  unfold coreChurnBudget
  dsimp only
  rw [exit, consolidation, entry, cap]
  omega

/-- The epochs of a window from `x` up to epoch `high + 1`. -/
def windowEpochs (x : ForkedBeaconState preset) (high : Nat) : Nat :=
  high + 1 - (getCurrentEpoch x.state).toNat

/-- The positions of a state's validators whose exit epoch is set. -/
def exitSetPositions (s : ForkedBeaconState preset) : Finset Nat :=
  (Finset.range s.state.validators.data.size).filter fun i =>
    (s.state.validators.data[i]?).any fun v => v.exitEpoch != FAR_FUTURE_EPOCH

/-- The positions whose exit was booked before the PQ fork on a run.

They are those with an exit set at the run's last state before PQ, or none if the run has none. -/
def preUpgradeExits {g : ForkedBeaconState preset} :
    {x : ForkedBeaconState preset} → Run config checks g x → Finset Nat
  | _, .nil => ∅
  | x, .snoc (middle := m) pre _ =>
    if .pq ≤ m.fork then preUpgradeExits pre
    else if .pq ≤ x.fork then exitSetPositions m else ∅

/-- The inherited exit queue at `x`: reference stake booked to exit before PQ, not landed at `x`.

A reference key counts when it is at a position of `preUpgradeExits` whose exit epoch is later. -/
noncomputable def inheritedExitStake {g x : ForkedBeaconState preset}
    (shared : Run config checks g x) : Nat := by
  classical
  exact Models.stake (effectiveWeight x.state) ((refKeys x.state).filter fun k =>
    ∃ i ∈ preUpgradeExits shared, ∃ v, x.state.validators.data[i]? = some v ∧ v.pubkey = k ∧
      getCurrentEpoch x.state < v.exitEpoch)

/-- The stake at `x` of the slashed members of its current and next cores.

Their seats refill when they leave, outside the core entry churn, and pay for displacements. -/
noncomputable def slashedCoreStake (x : ForkedBeaconState preset) : Nat := by
  classical
  exact Models.stake (effectiveWeight x.state)
    ((justificationKeys x.state ∪
        keysAt x.state (justificationVoters x.state (getCurrentEpoch x.state + 1))).filter
      (SlashedAt x.state ·))

/-- The a priori membership budget of a window from `x` up to epoch `high + 1`.

It adds five times the inherited exit queue and three times the slashed core stake at `x`.

A seat that either frees pays for an entrant and for its displacements. -/
noncomputable def coreMembershipBudget {g x : ForkedBeaconState preset}
    (shared : Run config checks g x) (high : Nat) : Nat :=
  coreChurnBudget config preset (windowEpochs x high) + 5 * inheritedExitStake shared +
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

/-! ## The two laws and the bound -/

/-- An open law on every prefix of a tail from PQ: the membership drift fits its budget.

The budget is the a priori membership budget, plus three times the refills observed at its end.

It adds three times the boundary stake at `x`, observed: the opening rotation that `x` inherits.

The run to `x` starts at genesis, the caps are ordered and the ring window holds. -/
def CoreMembershipLaw : Prop := ∀ {g x u : ForkedBeaconState preset}
  (shared : Run config checks g x) (tail : Run config checks x u) (high : Nat),
  Genesis (config := config) (checks := checks) g → CapOrder preset → RingWindow preset →
  PqInSharedPrefix x → (getCurrentEpoch u.state).toNat ≤ high + 1 →
    coreMembershipDrift tail ≤
      coreMembershipBudget shared high + 3 * boundaryStake x + 3 * refillsAt x u

/-- An open law on every prefix of a tail from PQ: the balance drift fits `balance x high`.

It has the premises of the membership law. -/
def CoreBalanceLaw (balance : ForkedBeaconState preset → Nat → Nat) : Prop :=
  ∀ {g x u : ForkedBeaconState preset}
  (_shared : Run config checks g x) (tail : Run config checks x u) (high : Nat),
  Genesis (config := config) (checks := checks) g → CapOrder preset → RingWindow preset →
  PqInSharedPrefix x → (getCurrentEpoch u.state).toNat ≤ high + 1 →
    coreBalanceDrift tail ≤ balance x high

/-- The a priori core drift of a window: the membership budget and a balance budget. -/
noncomputable def coreDrift (balance : ForkedBeaconState preset → Nat → Nat)
    {g x : ForkedBeaconState preset} (shared : Run config checks g x) (high : Nat) : Nat :=
  coreMembershipBudget shared high + balance x high

/-- The a priori accountable-safety statement from PQ, for a balance budget.

The unslashed core stake at `x` is at most three times the accountable stake, plus three terms.

They are twice the core drift, six times the boundary stake at `x` and six times the refills.

The last two are observed: the opening rotation at `x`, and the refills the two tails observe. -/
def AccountableDriftBoundPq (balance : ForkedBeaconState preset → Nat → Nat) : Prop :=
  ∀ {g x a b : ForkedBeaconState preset}
  -- Two runs extend a common run from a genesis state `g` to `x`.
  (shared : Run config checks g x) (left : Run config checks x a) (right : Run config checks x b),
  -- The preset meets the parameters of the source bound, and `g` is a genesis state.
  Parameters preset → Genesis (config := config) (checks := checks) g →
  -- The preset orders its caps, and from PQ its ring window holds.
  CapOrder preset → RingWindow preset →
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
          2 * coreDrift balance shared b.state.finalizedCheckpoint.epoch.toNat +
          -- The opening rotation at `x` is observed: slashings before `x` can fund it.
          6 * boundaryStake x +
          -- The refills of seats slashed in a tail are observed, not bounded a priori.
          --
          -- Each refill pays for an entrant and for its displacements, so it counts three times.
          6 * max (derivedRefills b.state.finalizedCheckpoint.epoch.toNat left)
            (derivedRefills b.state.finalizedCheckpoint.epoch.toNat right) ∨
      -- Otherwise the hash objects of the two runs contain hash evidence.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    -- Or two keys of the prefix derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision shared.legacyKeys

/-- A tail's observed drift is at most the core drift plus three times its opening and refills. -/
theorem derivedDrift_le_coreDrift {balance : ForkedBeaconState preset → Nat → Nat}
    (membership : CoreMembershipLaw (preset := preset) (config := config) (checks := checks))
    (balances : CoreBalanceLaw (config := config) (checks := checks) balance)
    {g x y : ForkedBeaconState preset} (shared : Run config checks g x)
    (tail : Run config checks x y) (high : Nat)
    (genesis : Genesis (config := config) (checks := checks) g) (caps : CapOrder preset)
    (ring : RingWindow preset) (upgraded : PqInSharedPrefix x)
    (start : (getCurrentEpoch x.state).toNat ≤ high + 1) :
    derivedDrift high tail ≤
      coreDrift balance shared high + 3 * boundaryStake x + 3 * derivedRefills high tail := by
  refine derivedDrift_le_of_prefixes high start
    (fun pre => coreDrift balance shared high + 3 * boundaryStake x + 3 * derivedRefills high pre)
    (fun pre step _ => Nat.add_le_add_left
      (Nat.mul_le_mul_left 3 (derivedRefills_le_snoc high pre step)) _)
    (fun pre _ within => ?_) tail
  -- Each prefix splits into its membership and balance parts, and each fits its law.
  have split := stateDrift_le_coreMembershipDrift_add pre
  have member := membership shared pre high genesis caps ring upgraded within
  have balanced := balances shared pre high genesis caps ring upgraded within
  have refills := refillsAt_le_derivedRefills high pre within
  unfold coreDrift
  omega

/-- The a priori bound from PQ follows from the membership law and a balance law. -/
theorem accountableDriftBoundPq_of_laws {balance : ForkedBeaconState preset → Nat → Nat}
    (membership : CoreMembershipLaw (preset := preset) (config := config) (checks := checks))
    (balances : CoreBalanceLaw (config := config) (checks := checks) balance) :
    AccountableDriftBoundPq (config := config) (checks := checks) balance := by
  intro g x a b shared left right parameters genesis caps window upgraded start enoughA enoughB
    ordered conflict
  rcases accountable_safety shared left right parameters genesis (fun _ => upgraded) enoughA
    enoughB ordered conflict with evidence | keys
  · rcases evidence with bound | hashes
    · -- Each tail's observed drift fits the core drift plus three times that tail's refills.
      have onLeft := derivedDrift_le_coreDrift membership balances shared left _ genesis caps
        window upgraded start
      have onRight := derivedDrift_le_coreDrift membership balances shared right _ genesis caps
        window upgraded start
      have larger : max (derivedDrift b.state.finalizedCheckpoint.epoch.toNat left)
          (derivedDrift b.state.finalizedCheckpoint.epoch.toNat right) ≤
          coreDrift balance shared b.state.finalizedCheckpoint.epoch.toNat + 3 * boundaryStake x +
            3 * max (derivedRefills b.state.finalizedCheckpoint.epoch.toNat left)
              (derivedRefills b.state.finalizedCheckpoint.epoch.toNat right) :=
        max_le (onLeft.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (le_max_left _ _)) _))
          (onRight.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (le_max_right _ _)) _))
      exact .inl (.inl (by omega))
    · exact .inl (.inr hashes)
  · exact .inr keys
