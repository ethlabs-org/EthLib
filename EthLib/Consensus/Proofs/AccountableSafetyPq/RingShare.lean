module

public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingAssembly
public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingSplit
public import EthLib.Consensus.Proofs.AccountableSafetyPq.SeatsUplifted
public import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowSlashings
public import EthLib.Consensus.Proofs.AccountableSafetyPq.WindowLostParts
public import EthLib.Consensus.Proofs.AccountableSafetyPq.NewKeysCredited
public import EthLib.Consensus.Proofs.AccountableSafetyPq.OrbitKeys
public import EthLib.Consensus.Proofs.AccountableSafetyPq.RingFunded

/-!
# The accountable share at the ring ceiling, with every part proved

`accountable_share_at_ceiling_of_parts` takes four parts of the ring ceiling as hypotheses.

Here every part comes from its proof.

The parts are `RingSplit`, `RingFunded`, `SeatsUplifted`, `NewKeysCredited` and `CreditsFunded`.

`OrbitKeys`, `WindowPaid`, `WindowLost` and `TotalFloored` come from their proofs too.

Five parameter facts are new to the headline.

`ringParameters_mainnet` and `ringParameters_minimal` prove them for both presets.
-/

@[expose] public section

namespace EthLib.Consensus.DirectSafety

open Base StakeFall Models.Network

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- **The accountable share at the ring ceiling that `x` shows.**

It is `accountable_share_directAt` at that ceiling, without its two ceiling premises.

The ceiling reads only `x`, the configuration and the window.

Only the ceiling is determined by the shared state and the window.

The accountable-stake inequality also deducts observed charges from the shared state and both tails.

The first five premises are the parameter facts that `accountable_share_directAt` does not take.

The others are its own premises, unchanged. -/
theorem accountable_share_at_ceiling
    -- S4 needs a nonempty orbit.
    (orbit : 0 < config.ORBIT_SIZE.toNat)
    -- The slashing and reward divisors are `q - 2`.
    (three : 3 ≤ preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat)
    -- The initial slashing penalty is set against the whistleblower reward.
    (quotients : preset.WHISTLEBLOWER_REWARD_QUOTIENT_ELECTRA.toNat - 1 ≤
      preset.MIN_SLASHING_PENALTY_QUOTIENT_ELECTRA.toNat)
    -- The per-key hysteresis is at most twice the increment.
    (term : StakeFall.windowTerm preset ≤ 2 * preset.EFFECTIVE_BALANCE_INCREMENT.toNat)
    -- The leak inequality of each key is scaled by `D`.
    (positive : 0 < config.INACTIVITY_SCORE_BIAS.toNat *
      preset.INACTIVITY_PENALTY_QUOTIENT_BELLATRIX.toNat)
    {g x a b : ForkedBeaconState preset}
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
    let A := UInt64.ofNat (ringCeiling config preset (stakeSeen config x upgraded)
      (windowEpochs x b.state.finalizedCheckpoint.epoch.toNat))
    (total.toNat ≤
        3 * Models.stake (effectiveWeight x.state) (accountableKeys shared left right) +
          directChargesPqAt config preset
            (windowEpochs x b.state.finalizedCheckpoint.epoch.toNat) A +
          directObservedPqAt (config := config) x b.state.finalizedCheckpoint.epoch.toNat A left
            right ∨
      HashEvidence ((shared.append left).hashObjects ++ (shared.append right).hashObjects)) ∨
    LegacyKeyCollision shared.legacyKeys := by
  -- The Izar maximum is at least the Electra one, since `x` is at PQ.
  have rise := raised (Nat.le_trans (by decide) upgraded)
  -- Each part is an `OnWindow` claim, so `@` keeps Lean from filling its implicit states.
  have credits : CreditsFunded config checks preset := @creditsFunded preset config checks
  have newKeys : NewKeysCredited config checks preset :=
    @newKeysCredited preset config checks withdrawDelay
  have orbitKeys : OrbitKeys config checks preset :=
    @DirectSafety.orbitKeys preset config checks window withdrawDelay
  have seats : SeatsUplifted config checks preset :=
    @seatsUplifted preset config checks window orbit
  have recurrence : WindowRecurrence config checks preset :=
    @windowRecurrence_of_parts preset config checks newKeys credits orbitKeys seats caps rise window
      bands delays withdrawDelay twoSlots three
  have paid : WindowPaid config checks preset :=
    @windowPaid_of_recurrence preset config checks three recurrence
  have lost : WindowLost config checks preset :=
    @windowLost_of_parts preset config checks paid newKeys credits orbitKeys seats rise window
      delays withdrawDelay twoSlots three positive
  have floored : TotalFloored config checks preset :=
    @totalFloored_of_lost preset config checks quotients caps bands order term lost
  have funded : RingFunded config checks preset := @ringFunded preset config checks
  have split : RingSplit config checks preset :=
    @ringSplit preset config checks window bands withdrawDelay
  exact accountable_share_at_ceiling_of_parts split funded paid floored shared left right
    parameters genesis possessed caps raised window order fits bands delays withdrawDelay twoSlots
    room upgraded start enoughA enoughB ordered conflict core

end EthLib.Consensus.DirectSafety
