module

public import EthLib.Consensus.Proofs.ConfirmationSafety.PinMoveCall
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinMoveJoint
public import EthLib.Consensus.Proofs.ForkChoice.FastConfirmation.PinReserve

/-!
# The balance side of the PQ pin

`call_drift_le` bounds one call's drift and ledger bridge by `pinMoveCharge` and its other terms.

`pinBalanceDriftWithin_of_pq` applies it to every call of an execution.

It has no premise about what balances do after the finalized state.
-/

@[expose] public section

namespace EthLib.Consensus.PinMove

open Base DirectSafety DirectSafety.Apriori.Internal StakeFall Models Models.Network
open Models.Network.PinJointRun

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

variable {g : ForkedBeaconState preset} {fin state : BeaconState preset .pq}
  {history : Run config checks g ⟨.pq, fin⟩}

variable {fork : Fork} in
/-- The cohort's uplift is at most its caps.

Each cohort key is priced at the larger of its cap and its split balance.

So its price less its split balance is at most its cap.

The registry fits 64-bit indices, so each position reads back as itself. -/
theorem pinUplift_le_pinCohort {split pulled fin : BeaconState preset fork}
    (indexable : pulled.RegistryIndexable) :
    pinUplift split pulled fin ≤ pinCohort pulled fin := by
  unfold pinUplift pinCohort
  refine Finset.sum_le_sum fun i member => ?_
  obtain ⟨inside, cohort⟩ := Finset.mem_filter.mp member
  have below : i < 2 ^ 64 := Nat.lt_of_lt_of_le (Finset.mem_range.mp inside) indexable
  have back : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' below
  simp only [pinPrice, back, cohort, ↓reduceIte]
  omega

/-- **One call's drift and ledger bridge fit the charge for balance moves and its other terms.**

`voters` are members of the call's current core.

The runs `branchA` and `branchB` are the core updates of the two branches after the split. -/
theorem call_drift_le (setup : Setup history state) {split counted : BeaconState preset .pq}
    (fromFin : Run config checks ⟨.pq, fin⟩ ⟨.pq, split⟩)
    (later : (getCurrentEpoch state).toNat ≤ (getCurrentEpoch counted).toNat)
    (near : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch state).toNat + 1)
    (voters : Finset ValidatorIndex)
    (voting : voters ⊆ coreSetAt state (Nat.le_refl _) (getCurrentEpoch state))
    {updatesA updatesB : List (BeaconState preset .pq)}
    (branchA : PinBranchUpdates config checks (Nat.le_refl _) split state updatesA)
    (branchB : PinBranchUpdates config checks (Nat.le_refl _) split counted updatesB) :
    ((3 * stake (fun v => balanceAt counted v.toNat) (quorumVoters counted \ voters) +
        3 * stake (fun v => balanceAt state v.toNat) voters +
        2 * stake (pinPrice split state fin)
          (coreSetAt counted (Nat.le_refl _) (getCurrentEpoch counted)) +
        stake (pinPrice split state fin)
          (coreSetAt state (Nat.le_refl _) (getCurrentEpoch state)) +
        coreTurnoverAt (pinPrice split state fin) state (Nat.le_refl _) : ℕ) : ℤ) +
      pinLedgerBridge config (Nat.le_refl _) (pinPrice split state fin) updatesA updatesB ≤
    ((2 * stake (fun v => balanceAt counted v.toNat)
          (coreSetAt counted (Nat.le_refl _) (getCurrentEpoch counted)) +
        stake (fun v => balanceAt state v.toNat)
          (coreSetAt state (Nat.le_refl _) (getCurrentEpoch state)) +
        3 * stake (pinPrice split state fin) (quorumVoters counted \ voters) +
        3 * stake (pinPrice split state fin) voters +
        pinTurnover state (Nat.le_refl _) +
        (pinMoveCharge config state fin +
          pinCohortCoeff (pinDepth state fin) * pinCohort state fin +
          9 * pinCorrelation state fin) +
        38 * pinSlashSlack (Nat.le_refl _) split state counted : ℕ) : ℤ) := by
  have shallow := setup.shallow
  have finSplit := UInt64.le_iff_toNat_le.mp (currentEpoch_le_of_chainSteps fromFin.chainSteps)
  dsimp only at finSplit
  have near' : (getCurrentEpoch counted).toNat ≤ (getCurrentEpoch split).toNat + 3 := by omega
  obtain ⟨runA, runB, joint⟩ := jointDrift_le_moves setup.genesis setup.window setup.twoSlots
    (history.append fromFin) finSplit later near (by omega) (Nat.le_refl _) voters voting
    branchA branchB
  set U := jointKeys config (Nat.le_refl _) state counted fin voters updatesA updatesB
  set cA := fun v => moveCoefA config (Nat.le_refl _) state voters updatesA v with cAEq
  set cB := fun v => moveCoefB config (Nat.le_refl _) counted voters updatesB v with cBEq
  set e := (getCurrentEpoch split).toNat with eEq
  have twoNonneg : ∀ (f : ℕ → ℤ), 0 ≤ topTwo f e := fun f => le_max_right _ _
  have threeNonneg : ∀ (f : ℕ → ℤ), 0 ≤ topThree f e := fun f => le_max_right _ _
  have moves := call_moves setup fromFin runA runB later near U
    (fun v => (topTwo (cA v) e).toNat) (fun v => (topTwo (-cA v) e).toNat)
    (fun v => (topThree (cB v) e).toNat) (fun v => (topThree (-cB v) e).toNat)
    (fun v => by
      simp only [Int.toNat_of_nonneg (twoNonneg _), Int.toNat_of_nonneg (threeNonneg _)]
      exact moveKeyWeights setup.window setup.twoSlots (history.append fromFin) runA runB
        (Nat.le_refl _) branchA branchB later near (by omega) voters voting v)
    (fun v out => by
      have zero : cA v = 0 := moveCoefA_eq_zero setup.window setup.twoSlots
        (history.append fromFin) runA (Nat.le_refl _) branchA (by omega) voting out
      simp [zero, topTwo])
    (fun v out => by
      have zero : cB v = 0 := moveCoefB_eq_zero setup.window setup.twoSlots
        (history.append fromFin) runB (Nat.le_refl _) branchB near' out
      simp [zero, topThree])
  have movesZ := Int.ofNat_le.mpr moves
  push_cast [Int.toNat_of_nonneg (twoNonneg _), Int.toNat_of_nonneg (threeNonneg _)] at movesZ
  rw [Finset.sum_add_distrib] at movesZ
  have uplift := pinUplift_le_pinCohort (split := split) (pulled := state) (fin := fin)
    (setup.within ⟨.pq, state⟩ ⟨fromFin.append runA⟩ (Nat.le_refl _)).indexable
  have cohort := Int.ofNat_le.mpr
    (Nat.mul_le_mul_left (pinCohortCoeff (pinDepth state fin)) uplift)
  push_cast at joint cohort ⊢
  linarith

/-! ## Every call of an execution -/

section Execution

variable {fork : Fork} {sources : BlockSources preset fork} {anchorState : BeaconState preset fork}
  {anchorBlock : BeaconBlock preset fork} {assignment : Assignment preset}
  {genesisTimeMs : UInt64} {J : Set ValidatorIndex}
  {e : Execution (honestForkChoice config checks sources anchorState anchorBlock assignment
    genesisTimeMs) J}

/-- **From PQ within depth 4, every run meets `PinBalanceDriftWithin`.**

The charge reads each call's finalized state, and it covers whatever the branches do after it.

Slashed core members are covered: `pinCorrelation` and `pinSlashSlack` pay for their penalties. -/
theorem pinBalanceDriftWithin_of_pq {anchor : Store preset fork}
    {g : ForkedBeaconState preset} {horizon : Epoch} {last : ℕ} (pq : .pq ≤ fork)
    (genesis : Genesis config checks g)
    (anchored : getForkchoiceStore config anchorState anchorBlock = .ok anchor)
    (initial : ∀ x ∈ J, e.start x = anchor)
    (upgraded : config.IZAR_FORK_EPOCH < getCurrentEpoch anchorState)
    (room : AnchorRegistryRoom preset anchorState horizon)
    (bounded : HonestStoreEpochsBounded (e := e) horizon last)
    -- No registration on the chains of the calls names a Keccak digest as its key.
    (registered : HonestRegistrationsPossessed (e := e) g last)
    (long : 1 < preset.SLOTS_PER_EPOCH) (exitWindow : preset.SeedLookaheadAtLeastThree)
    (ring : preset.MIN_SEED_LOOKAHEAD.toNat + 3 < preset.EPOCHS_PER_HISTORICAL_VECTOR.toNat)
    (bands : preset.IncrementWithinUpwardBand)
    (withdrawDelay : 3 ≤ config.MIN_VALIDATOR_WITHDRAWABILITY_DELAY.toNat)
    (caps : CapOrder preset) (activation : ActivationWithinMaxEffective preset)
    (ringWindow : RingWindow preset) (delays : config.UpgradeDelayFits)
    -- From Izar the largest cap of Electra is at most that of Izar.
    (order : preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR)
    -- A new slashing's penalty comes after the pin's window, as on mainnet and minimal.
    (vector : 5 ≤ preset.EPOCHS_PER_SLASHINGS_VECTOR.toNat) :
    PinBalanceDriftWithin (e := e) g last := by
  obtain rfl : fork = .pq := PinBranchDrift.eq_pq_of_le pq
  intro pq' u caller n node pulled anc fin target time headOk pulledOk targetOk ancOk finHeld
    finAnchor w receiver k root base counted split timeK held reach ⟨toFin⟩ ⟨fromFin⟩ ⟨toPulled⟩ _
    finalized laterE near shallow voters voting updatesA updatesB
    branchA branchB
  have twoSlots : 2 ≤ preset.SLOTS_PER_EPOCH.toNat := by
    have := UInt64.lt_iff_toNat_lt.mp long
    simp only [UInt64.toNat_one] at this
    omega
  -- The caller's store reaches the anchor, and its epoch bounds the call's.
  have forward := e.forwardReachableWith (anchorState := anchorState) (anchorBlock := anchorBlock)
    (fun a member => (initial a member) ▸ Store.ForwardReachableWith.anchor anchored) n u caller
  have pulledInside : getCurrentEpoch pulled ≤ horizon := by
    have parsed := pulledOk
    simp only [Store.getPulledUpHeadState, bind_ok_iff] at parsed
    obtain ⟨_, _, storeEpoch, epochOk, _⟩ := parsed
    rw [forward.forwardReachable.pulledUpHeadState_epoch (by omega) epochOk pulledOk]
    exact bounded u caller n storeEpoch time epochOk
  -- The anchor runs to the finalized state, so to the split.
  have toFinA : Nonempty (Run config checks ⟨.pq, anchorState⟩ ⟨.pq, fin⟩) := by
    by_cases later : getCurrentEpoch anchorState < anc.finalizedCheckpoint.epoch
    · exact forward.reachable.nonempty_run_of_blockState forward.blockStatesFromParents
        (fun next member => by simp [Config.nextConsensusFork] at member) (finHeld later)
    · rw [finAnchor (UInt64.not_lt.mp later)]
      exact ⟨.nil⟩
  obtain ⟨anchorToFin⟩ := toFinA
  have finPulled := UInt64.le_iff_toNat_le.mp
    (currentEpoch_le_of_chainSteps (fromFin.append toPulled).chainSteps)
  dsimp only at finPulled
  -- Each state from the finalized one up to the call's epoch has its registry within the limit.
  have within : ∀ z : ForkedBeaconState preset, Nonempty (Run config checks ⟨.pq, fin⟩ z) →
      (getCurrentEpoch z.state).toNat ≤ (getCurrentEpoch pulled).toNat →
        z.state.RegistryWithinLimit :=
    fun ⟨f, z⟩ ⟨run⟩ le => by
      -- The run from the finalized state stays at PQ, the anchor's fork.
      obtain rfl : f = .pq :=
        PinBranchDrift.eq_pq_of_le (fork_le_of_chainSteps run.chainSteps)
      exact Run.registryWithinLimit_of_room (anchorState := anchorState) (anchorToFin.append run)
        (UInt64.le_trans (UInt64.le_iff_toNat_le.mpr le) pulledInside) fun _ => room
  have positive : 0 < (getCurrentEpoch fin).toNat := by
    have past := UInt64.lt_iff_toNat_lt.mp upgraded
    have reached := UInt64.le_iff_toNat_le.mp
      (currentEpoch_le_of_chainSteps anchorToFin.chainSteps)
    dsimp only at reached
    omega
  have afterUpgrade : config.IZAR_FORK_EPOCH < getCurrentEpoch fin :=
    UInt64.lt_of_lt_of_le upgraded (currentEpoch_le_of_chainSteps anchorToFin.chainSteps)
  have setup : Setup toFin pulled :=
    { genesis, caps, activation, order, window := ringWindow, bands, delays, delay := withdrawDelay
      twoSlots, seed := exitWindow, vector, apart := by omega, positive, call := finPulled
      shallow := by unfold pinDepth at shallow; omega
      derivedExited := (toFin.derivedKeysExitedBy_of_genesis genesis
        (registered u caller n _ pulled time pulledOk
          (toFin.append (fromFin.append toPulled))).of_append (Nat.le_refl _)).mono
            (UInt64.le_iff_toNat_le.mpr (by
              have := getPreviousEpoch_toNat fin
              have := UInt64.lt_iff_toNat_lt.mp afterUpgrade
              omega))
      within }
  have drift := call_drift_le setup fromFin (UInt64.le_iff_toNat_le.mp laterE) near voters
    (fun v member => (voting v member).2.1) branchA branchB
  have allowance : pinMoveCharge config pulled fin +
      pinCohortCoeff (pinDepth pulled fin) * pinCohort pulled fin + 9 * pinCorrelation pulled fin ≤
        pinCallAllowance config pulled anc fin := by
    unfold pinCallAllowance
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_max_right _ _) _) _
  have allowance := Int.ofNat_le.mpr allowance
  push_cast at drift allowance ⊢
  linarith

end Execution

end EthLib.Consensus.PinMove
