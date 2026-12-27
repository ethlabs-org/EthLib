module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingCeiling
public import EthLib.Consensus.Proofs.AccountableSafetyPq.WsPeriod
public import EthLib.Consensus.Proofs.AccountableSafetyPq.CoreBalancePricing
public import EthLib.Consensus.Proofs.Transition.FinalizedEpoch

/-!
# The ring ceiling bounds every window, given its parts

`windowCeiling_ringCeiling_of_parts` shows that `ringCeiling` bounds the attesting stake.

It bounds each window of a tail from a PQ state `x`.

It reads only `x`, the configuration and the window.

It takes the parts of `RingCeiling` as hypotheses.

The proof is by first failure: each state and update input is bounded if every earlier one is.

When no stake below the room of the ring is a fixed point, the ceiling is `pinCoreTotal`.

Then `windowCeiling_pinCoreTotal` gives the bound.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- A prefix of a run with one more step is a prefix of the run without it. -/
theorem Run.prefix_of_snoc {x m n b c : ForkedBeaconState preset} {p : Run config checks x m}
    {st : Step config checks m n} {rest : Run config checks n c} {pre : Run config checks x b}
    {s : Step config checks b c} (eq : (p.snoc st).append rest = pre.snoc s) :
    ∃ post : Run config checks m b, p.append post = pre := by
  cases rest with
  | nil =>
    simp only [Run.append, Run.snoc.injEq] at eq
    obtain ⟨rfl, same, -⟩ := eq
    exact ⟨.nil, eq_of_heq same⟩
  | snoc rest' s' =>
    simp only [Run.append, Run.snoc.injEq] at eq
    obtain ⟨rfl, same, -⟩ := eq
    refine ⟨(Run.nil.snoc st).append rest', ?_⟩
    rw [← Run.snoc_append_eq]
    exact eq_of_heq same

/-- A ceiling on a run bounds each of its prefixes. -/
theorem TailCeiling.prefix {x m u : ForkedBeaconState preset} {p : Run config checks x m}
    {post : Run config checks m u} {tail : Run config checks x u} {A : Gwei}
    (split : p.append post = tail) (ceiling : TailCeiling tail A) : TailCeiling p A := by
  refine ⟨fun pre' post' eq total ok => ?_, fun updated total ok => ?_⟩
  · refine ceiling.1 pre' (post'.append post) ?_ total ok
    rw [Run.append_assoc, eq, split]
  · obtain ⟨slotRun, next, computed, member, rest⟩ := updated
    refine ceiling.2 ⟨slotRun, next, computed, ?_, rest⟩ total ok
    rw [← split]
    exact (Run.contains_append p post _).mpr (.inl member)

/-- A ceiling on a run bounds every strict prefix of it with one more step. -/
theorem BoundedBefore.of_snoc {x a b : ForkedBeaconState preset} {pre : Run config checks x a}
    {s : Step config checks a b} {A : Gwei} (ceiling : TailCeiling pre A) :
    BoundedBefore (pre.snoc s) A := by
  intro _ _ p _ _ eq
  obtain ⟨post, split⟩ := Run.prefix_of_snoc eq
  exact ceiling.prefix split

/-- A ceiling on a run bounds its strict prefixes. -/
theorem BoundedBefore.of_tailCeiling {x u : ForkedBeaconState preset}
    {tail : Run config checks x u} {A : Gwei} (ceiling : TailCeiling tail A) :
    BoundedBefore tail A := by
  intro _ _ p st rest eq
  exact ceiling.prefix ((Run.snoc_append_eq p st rest).symm.trans eq)

/-- The empty run has no strict prefix. -/
theorem BoundedBefore.nil {x : ForkedBeaconState preset} {A : Gwei} :
    BoundedBefore (Run.nil (config := config) (checks := checks) (first := x)) A := by
  intro _ _ p st rest eq
  cases rest <;> simp [Run.append] at eq

/-- The empty run has no strict prefix, so any floor holds before its end. -/
theorem FlooredBefore.nil {x : ForkedBeaconState preset} {T : Nat} :
    FlooredBefore (config := config) (Run.nil (config := config) (checks := checks) (first := x))
      T := by
  intro _ _ p st rest eq
  cases rest <;> simp [Run.append] at eq

/-- From PQ, every state of a run within the horizon of a registry room is within the limit. -/
theorem registryWithinLimit_of_window {x m : ForkedBeaconState preset} (px : .pq ≤ x.fork)
    (pre : Run config checks x m) {horizon : Epoch}
    (room : AnchorRegistryRoom preset x.state horizon)
    (inside : getCurrentEpoch m.state ≤ horizon) : m.state.RegistryWithinLimit := by
  obtain ⟨xf, xs⟩ := x
  obtain ⟨mf, ms⟩ := m
  obtain rfl : xf = .pq := fork_eq_pq_of_le px
  obtain rfl : mf = .pq := fork_eq_pq_of_le (fork_le_of_chainSteps pre.chainSteps)
  exact pre.registryWithinLimit_of_room inside fun _ => room

/-- The growth is at least one increment, as every total balance is. -/
theorem increment_le_ringGrowth (o : StakeSeen) (W A : Nat) :
    preset.EFFECTIVE_BALANCE_INCREMENT.toNat ≤ ringGrowth config preset o W A := by
  unfold ringGrowth
  exact Nat.le_max_left _ _

/-- **`ringCeiling` bounds every window of a tail from a PQ state, given the parts.**

The window is `windowEpochs x high`, the one that `accountable_share_directAt` reads.

The parameter facts are those of `accountable_share_directAt`. -/
theorem windowCeiling_ringCeiling_of_parts
    -- S2: the ring of a later state splits into the ring at `x`, entrants and credits.
    (split : RingSplit config checks preset)
    -- S3: the ring gains at most deposits, consolidations and new payments.
    (funded : RingFunded config checks preset)
    -- S5 and S6: the floor on the total bounds the rewards and whistleblower payments.
    (paid : WindowPaid config checks preset)
    -- S7: the total active stake of a later state is at least the floor.
    (floored : TotalFloored config checks preset)
    {g x u : ForkedBeaconState preset}
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis config checks g)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- If `x` is at Izar or later, the Electra cap is at most the Izar cap.
    (raised : .izar ≤ x.fork →
      preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- A full core and a full orbit at the Izar cap stay within `2 * 10^17` Gwei.
    (fits : RingStakeFits config preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    -- The withdrawability delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The state `x` is at PQ or later.
    (px : .pq ≤ x.fork)
    {horizon : Epoch}
    -- The registry of `x` leaves room for the deposits through the horizon.
    (room : AnchorRegistryRoom preset x.state horizon)
    (shared : Run config checks g x) (tail : Run config checks x u) (high : Nat)
    -- The horizon is at or after the epoch `high + 1`.
    (inHorizon : high + 1 ≤ horizon.toNat) :
    -- `ringCeiling` bounds the total active balance over the window.
    WindowCeiling tail high
      (UInt64.ofNat (ringCeiling config preset (stakeSeen config x px) (windowEpochs x high))) := by
  -- The Izar maximum is at least the Electra one, since `x` is at PQ.
  have rise := raised (Nat.le_trans (by decide) px)
  -- The ceiling fits a `Gwei`, since the room of the ring is one.
  have roomFits : ringRoom config preset < 2 ^ 64 := UInt64.toNat_lt _
  have fitsC :=
    ringCeiling_lt config preset (stakeSeen config x px) (windowEpochs x high) roomFits
  have value : (UInt64.ofNat (ringCeiling config preset (stakeSeen config x px)
      (windowEpochs x high))).toNat =
      ringCeiling config preset (stakeSeen config x px) (windowEpochs x high) :=
    UInt64.toNat_ofNat_of_lt' fitsC
  rcases ringCeiling_spec config preset (stakeSeen config x px) (windowEpochs x high) with
    held | ⟨atRoom, -⟩
  · rcases Nat.lt_or_ge (high + 1) (getCurrentEpoch x.state).toNat with late | early
    · -- No state of the tail is in the window, since epochs do not fall along a run.
      intro m pre _ _ within
      have := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps pre.chainSteps)
      exfalso
      omega
    · -- At a run `tail'` from `x` whose strict prefixes are bounded, every state it ends on is.
      have bound : ∀ {b : ForkedBeaconState preset} (tail' : Run config checks x b),
          (getCurrentEpoch b.state).toNat ≤ high + 1 →
          BoundedBefore tail' (UInt64.ofNat (ringCeiling config preset (stakeSeen config x px)
            (windowEpochs x high))) →
          (∀ total, getTotalActiveBalance b.state = .ok total →
            total.toNat ≤ ringCeiling config preset (stakeSeen config x px)
              (windowEpochs x high)) ∧
          ∀ (s : ForkedBeaconState preset) (ps : .pq ≤ s.fork) before,
            UpdateInput tail' high s before →
            ∀ total, getTotalActiveBalance s.state = .ok total →
              total.toNat ≤ ringCeiling config preset (stakeSeen config x px)
                (windowEpochs x high) := by
        intro b tail' cover bounded
        have pb : .pq ≤ b.fork := Nat.le_trans px (fork_le_of_chainSteps tail'.chainSteps)
        obtain ⟨events, replayed, -⟩ := shared.balanceEvents_bounded tail' genesis high
        -- Each earlier total is above the floor, by `TotalFloored` at that prefix.
        have floor : FlooredBefore tail' (totalFloor config preset floorDivisor
            (stakeSeen config x px) (high + 1 - (getCurrentEpoch x.state).toNat)
            (ringCeiling config preset (stakeSeen config x px) (windowEpochs x high))) := by
          intro m n p st rest eq total ok
          have whole : p.append ((Run.nil.snoc st).append rest) = tail' :=
            (Run.snoc_append_eq p st rest).symm.trans eq
          have pm : .pq ≤ m.fork := Nat.le_trans px (fork_le_of_chainSteps p.chainSteps)
          have coverM : (getCurrentEpoch m.state).toNat ≤ high + 1 := by
            have := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps
              ((Run.nil.snoc st).append rest).chainSteps)
            omega
          obtain ⟨before, replayedP, -⟩ := shared.balanceEvents_bounded p genesis high
          -- The strict prefixes of `p` are strict prefixes of `tail'`.
          have boundedP : BoundedBefore p (UInt64.ofNat (ringCeiling config preset
              (stakeSeen config x px) (windowEpochs x high))) := by
            intro _ _ p' st' rest' eq'
            refine bounded p' st' (rest'.append ((Run.nil.snoc st).append rest)) ?_
            rw [Run.append_assoc, eq', whole]
          -- The registry of `m` is within its limit, since `m` is within the horizon.
          have registry := registryWithinLimit_of_window px p room
            (UInt64.le_iff_toNat_le.mpr (by omega))
          exact floored genesis shared p px pm high _ before fitsC coverM replayedP boundedP
            registry floorDivisor (by unfold floorDivisor; decide) total ok
        refine ⟨fun total ok => ?_, fun s ps before input total ok => ?_⟩
        · obtain ⟨lt, eq⟩ := getTotalActiveBalance_ringOf pb ok
          have grows := ringStake_le_growth split funded paid caps rise window bands delays
            withdrawDelay twoSlots genesis shared tail' px pb fitsC cover replayed bounded floor lt
          have least := increment_le_ringGrowth (config := config) (preset := preset)
            (stakeSeen config x px) (windowEpochs x high)
            (ringCeiling config preset (stakeSeen config x px) (windowEpochs x high))
          -- The window of the parts is `windowEpochs x high`.
          change _ ≤ ringGrowth config preset (stakeSeen config x px) (windowEpochs x high) _
            at grows
          omega
        · obtain ⟨lt, eq⟩ := getTotalActiveBalance_ringOf ps ok
          have grows := ringStake_le_growth_update split funded paid caps rise window bands delays
            withdrawDelay twoSlots genesis shared tail' px pb fitsC cover replayed bounded floor
            s ps input lt
          have least := increment_le_ringGrowth (config := config) (preset := preset)
            (stakeSeen config x px) (windowEpochs x high)
            (ringCeiling config preset (stakeSeen config x px) (windowEpochs x high))
          -- The window of the parts is `windowEpochs x high`.
          change _ ≤ ringGrowth config preset (stakeSeen config x px) (windowEpochs x high) _
            at grows
          omega
      -- `@` keeps Lean from filling the implicit state that `WindowCeiling` unfolds to.
      exact @windowCeiling_of_step preset config checks x u tail high _
        (fun total ok => by
          rw [value]
          exact (bound Run.nil early BoundedBefore.nil).1 total ok)
        (fun pre s within earlier => by
          obtain ⟨last, inputs⟩ := bound (pre.snoc s) within (BoundedBefore.of_snoc earlier)
          refine ⟨fun total ok => by rw [value]; exact last total ok,
            fun {fork} {_mid update} updated total ok => ?_⟩
          rw [value]
          -- The update input of the step is one of the tail through it, at its last step.
          obtain ⟨slotRun, next, computed, member, rest⟩ := updated
          obtain ⟨p0, -, -⟩ := (Run.nil.snoc s).contains_split _ member
          have pa := Nat.le_trans px (fork_le_of_chainSteps pre.chainSteps)
          have ps := Nat.le_trans pa (fork_le_of_chainSteps p0.chainSteps)
          obtain ⟨events, replayed, -⟩ :=
            shared.balanceEvents_bounded (pre.snoc s) genesis high
          exact inputs ⟨fork, update⟩ ps events
            ⟨_, _, pre, s, .nil, rfl, ⟨_, ⟨slotRun, next, computed, member, rest⟩⟩, replayed⟩
            total ok)
  · -- At the room of the ring the ceiling is `pinCoreTotal`.
    rw [atRoom]
    show WindowCeiling tail high (UInt64.ofNat (pinCoreTotal config preset).toNat)
    rw [UInt64.ofNat_toNat]
    exact windowCeiling_pinCoreTotal genesis caps raised fits px shared tail high

/-- **The accountable share at the ring ceiling that `x` shows, given its parts.**

It is `accountable_share_directAt` at that ceiling, without its two ceiling premises. -/
theorem accountable_share_at_ceiling_of_parts
    -- S2: the ring of a later state splits into the ring at `x`, entrants and credits.
    (split : RingSplit config checks preset)
    -- S3: the ring gains at most deposits, consolidations and new payments.
    (funded : RingFunded config checks preset)
    -- S5 and S6: the floor on the total bounds the rewards and whistleblower payments.
    (paid : WindowPaid config checks preset)
    -- S7: the total active stake of a later state is at least the floor.
    (floored : TotalFloored config checks preset)
    {g x a b : ForkedBeaconState preset} (shared : Run config checks g x)
    (left : Run config checks x a) (right : Run config checks x b)
    -- The preset has the slots, block roots and RANDAO mixes that direct safety needs.
    (parameters : Parameters preset)
    -- The state `g` is a genesis state built from deposits.
    (genesis : Genesis (config := config) (checks := checks) g)
    -- The Izar upgrade applies no registration that names another validator's derived key.
    (possessed : shared.RegistrationsPossessed)
    -- The effective-balance caps of the preset are in order.
    (caps : CapOrder preset)
    -- If `x` is at Izar or later, the Electra cap is at most the Izar cap.
    (raised : .izar ≤ x.fork →
    preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- The preset has the seed lookaheads and the set window that the PQ rules need.
    (window : RingWindow preset)
    -- The churn constants of the configuration are in order.
    (order : ExitChurnOrder config)
    -- A full core and a full orbit at the Izar cap stay within `2 * 10^17` Gwei.
    (fits : RingStakeFits config preset)
    -- The balance increment is positive and at most the upward hysteresis band.
    (bands : preset.IncrementWithinUpwardBand)
    -- The withdrawability delays of the configuration fit the upgrade to PQ.
    (delays : config.UpgradeDelayFits)
    -- The withdrawability delay is at least one epoch.
    (withdrawDelay : 1 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    -- An epoch has at least two slots.
    (twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat)
    -- The registry of `x` leaves room through the epoch after the later finalized checkpoint.
    (room : AnchorRegistryRoom preset x.state (b.state.finalizedCheckpoint.epoch + 1))
    -- The last shared state `x` is at PQ or later.
    (upgraded : PqInSharedPrefix x)
    -- The branches split at most one epoch after the later finalized checkpoint.
    (start : (getCurrentEpoch x.state).toNat ≤ b.state.finalizedCheckpoint.epoch.toNat + 1)
    -- The left branch has enough active stake at each epoch call that the proof reads.
    (enoughA : EnoughStake (shared.append left) b.state.finalizedCheckpoint.epoch.toNat)
    -- The right branch has enough active stake at each epoch call that the proof reads.
    (enoughB : EnoughStake (shared.append right) b.state.finalizedCheckpoint.epoch.toNat)
    -- The finalized checkpoint of `a` is not later than the one of `b`.
    (ordered : a.state.finalizedCheckpoint.epoch ≤ b.state.finalizedCheckpoint.epoch)
    -- The finalized checkpoints of the two branches conflict.
    (conflict : Conflict (shared.append left) (shared.append right)
      a.state.finalizedCheckpoint b.state.finalizedCheckpoint)
    {total : UInt64}
    -- The core balance of `x` is `total`.
    (core : getTotalCoreBalance x.state upgraded = .ok total) :
    -- `A` is the ceiling of the ring at `x`, over the window up to the later finalized epoch.
    let A := UInt64.ofNat (ringCeiling config preset (stakeSeen config x upgraded)
      (windowEpochs x b.state.finalizedCheckpoint.epoch.toNat))
    -- The core balance fits three times the accountable stake, the charges and the observed terms.
    (total.toNat ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          directChargesPqAt config preset
            (windowEpochs x b.state.finalizedCheckpoint.epoch.toNat) A +
          directObservedPqAt (config := config) x b.state.finalizedCheckpoint.epoch.toNat A left
            right ∨
      -- Otherwise the hash inputs of the two branches hold a collision.
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    -- Otherwise two keys of the shared run derive one legacy key at the upgrade to PQ.
    LegacyKeyCollision shared.legacyKeys := by
  intro A
  -- The horizon `fin(b) + 1` does not overflow: `fin(b)` is at most `b`'s current epoch.
  have finLe := UInt64.le_iff_toNat_le.mp
    ((shared.append right).finalized_le_currentEpoch genesis.invariant)
  have notFar := getCurrentEpoch_succ_lt_farFuture twoSlots b.state
  have far : FAR_FUTURE_EPOCH.toNat = 2 ^ 64 - 1 := rfl
  have inHorizon : b.state.finalizedCheckpoint.epoch.toNat + 1 ≤
      (b.state.finalizedCheckpoint.epoch + 1).toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega)]
  exact accountable_share_directAt shared left right parameters genesis possessed caps raised
    window order fits bands delays withdrawDelay twoSlots room upgraded start enoughA enoughB
    ordered conflict core A
    (windowCeiling_ringCeiling_of_parts split funded paid floored genesis caps raised window fits
      bands delays withdrawDelay twoSlots upgraded room shared left _ inHorizon)
    (windowCeiling_ringCeiling_of_parts split funded paid floored genesis caps raised window fits
      bands delays withdrawDelay twoSlots upgraded room shared right _ inHorizon)

/-- Mainnet meets the five parameter facts that the ring ceiling's parts read.

`accountable_share_directAt` does not take them, so the final theorem does.

- S4 needs a nonempty orbit, since an empty orbit leaves the candidate count positive.
- WindowPaid and WindowLost divide the slashing share by `q - 2`.
- WindowLost sets the initial slashing penalty against the whistleblower reward.
- WindowLost charges the two hysteresis bands as twice the increment per key.
- WindowLost scales each key's leak inequality by `D`, the bias times the penalty quotient. -/
theorem ringParameters_mainnet :
    -- The orbit has at least one seat.
    0 < Config.mainnet.ORBIT_SIZE.toNat ∧
      -- The whistleblower quotient is at least 3.
      3 ≤ Preset.mainnet.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat ∧
      -- The whistleblower quotient less one is at most the minimum slashing penalty quotient.
      Preset.mainnet.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1 ≤
        Preset.mainnet.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat ∧
      -- The two hysteresis bands are at most twice the increment.
      StakeFall.windowTerm Preset.mainnet ≤
        2 * Preset.mainnet.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
      -- The inactivity score bias and the inactivity penalty quotient are positive.
      0 < Config.mainnet.INACTIVITY_SCORE_BIAS.toNat *
        Preset.mainnet.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat := by
  unfold StakeFall.windowTerm
  decide

/-- Minimal meets the five parameter facts that the ring ceiling's parts read.

`accountable_share_directAt` does not take them, so the final theorem does.

- S4 needs a nonempty orbit, since an empty orbit leaves the candidate count positive.
- WindowPaid and WindowLost divide the slashing share by `q - 2`.
- WindowLost sets the initial slashing penalty against the whistleblower reward.
- WindowLost charges the two hysteresis bands as twice the increment per key.
- WindowLost scales each key's leak inequality by `D`, the bias times the penalty quotient. -/
theorem ringParameters_minimal :
    -- The orbit has at least one seat.
    0 < Config.minimal.ORBIT_SIZE.toNat ∧
      -- The whistleblower quotient is at least 3.
      3 ≤ Preset.minimal.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat ∧
      -- The whistleblower quotient less one is at most the minimum slashing penalty quotient.
      Preset.minimal.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1 ≤
        Preset.minimal.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat ∧
      -- The two hysteresis bands are at most twice the increment.
      StakeFall.windowTerm Preset.minimal ≤
        2 * Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat ∧
      -- The inactivity score bias and the inactivity penalty quotient are positive.
      0 < Config.minimal.INACTIVITY_SCORE_BIAS.toNat *
        Preset.minimal.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat := by
  unfold StakeFall.windowTerm
  decide

end EthLib.Consensus.DirectSafety
