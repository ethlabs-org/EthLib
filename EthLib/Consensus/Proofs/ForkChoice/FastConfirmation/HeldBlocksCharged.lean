module

public import EthLib.Consensus.Proofs.ForkChoice.HeldChainHolds
public import EthLib.Consensus.Proofs.Transition.Totality.ChainRun

/-!
# Proofs: from PQ, the blocks of a run charge the orbit within the floor bound

`Run.PqBlocksFloored` asks `TotalActiveFloor` at the state after each block of a run.

`Run.pqBlocksCharged_of_floored` proves `Run.PqBlocksCharged` from it on a run of a chain.

The chain gives each block the cap and the budget that `PqBlockCharge.of_floor` reads.

A caller with a floored registry discharges `HeldHeadAdvanceInputs.charged` with it.
-/

-- `TotalActiveFloor` is a scenario assumption, not a run fact (PQ-FORK).
--
-- The candidate floor of a held state bounds the candidates from below.
--
-- `TotalActiveFloor` bounds them from above, against the base-reward total.
--
-- So the candidate floor does not give it, and the run carries it as a premise.

@[expose] public section

namespace EthLib.Consensus

open Base

variable {preset : Preset} {config : Config} {checks : SignatureChecks}

/-- From PQ, `TotalActiveFloor` holds at the state after a block step.

A slot step asks nothing. -/
def Step.PqFloored (config : Config) {m l : ForkedBeaconState preset}
    (step : Step config checks m l) : Prop :=
  match step with
  | .slot _ => True
  | .block .. => TotalActiveFloor config l.state

/-- From PQ, `TotalActiveFloor` holds at the state after each block of the run. -/
def Run.PqBlocksFloored (config : Config) {x : ForkedBeaconState preset} :
    {y : ForkedBeaconState preset} → Run config checks x y → Prop
  | _, .nil => True
  | _, .snoc run step => run.PqBlocksFloored config ∧ step.PqFloored config

/-- **From PQ, the blocks of a run of a chain charge the orbit within the step's orbit bound.**

The run starts at a state of the chain and meets the other inputs of `Run.chainHolds_of_inputs`.

`TotalActiveFloor` holds after each block, so `PqBlockCharge.of_floor` charges each block. -/
theorem Run.pqBlocksCharged_of_floored {start : RunStart} {step : BlockStep}
    {limits : BlockLimits} {budget epochs lastEpoch startEpoch blocks : Nat}
    {x : ForkedBeaconState preset}
    (conditions : ChainConditions preset config start step budget epochs lastEpoch)
    (fits : startEpoch + epochs ≤ lastEpoch)
    (inclusion : 0 < preset.MIN_ATTESTATION_INCLUSION_DELAY.toNat)
    (activationIncrement : preset.EFFECTIVE_BALANCE_INCREMENT ≤ preset.MIN_ACTIVATION_BALANCE)
    (consensus : x.fork.consensus = x.fork)
    (fresh : x.state.latestBlockHeader.slot = x.state.slot)
    (holds : ChainHolds config start step budget startEpoch blocks x.state)
    (ejection : 0 < config.EJECTION_BALANCE.toNat)
    (bound : orbitFloorBound preset config preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat budget ≤
      step.orbit) :
    ∀ {y : ForkedBeaconState preset} (run : Run config checks x y),
      (∀ fork, fork ≤ y.fork → step.Covers preset limits start budget epochs fork) →
      (.izar ≤ y.fork → config.UpgradeDelayFits) →
      -- From Izar the stored maximum is a whole number of increments, and the increment is small.
      IzarAlignment preset y.fork →
      -- A run that crosses Izar needs Electra's largest effective balance to be at most Izar's.
      (x.fork < .izar → .izar ≤ y.fork →
        preset.MAX_EFFECTIVE_BALANCE_ELECTRA ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR) →
      y.state.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤ startEpoch + epochs →
      run.DepositBudget limits step.allowance → run.SignersAtEnds →
      run.PqSupplyOpenAtEnds budget step.epochOrbit → run.PqBlocksFloored config →
      -- From Izar, no slashing names a validator with a derived key.
      run.SlashesUnderived →
      run.PqBlocksCharged step.orbit := by
  intro y run
  -- The floor bound at the PQ cap and the budget is within the step's orbit bound (`bound`).
  induction run with
  | nil => intro _ _ _ _ _ _ _ _ _ _; trivial
  | @snoc m _ run step ih =>
    intro covers delays izarAligned order within budgeted signers opened floored underived
    have boundedBefore : run.BlocksBounded limits := (Run.blocksBounded_snoc.mp budgeted.1).1
    have signersBefore : run.SignersAtEnds := (Run.signersAtEnds_snoc.mp signers).1
    cases step with
    | slot ok =>
      -- A slot step moves the slot on by one and keeps the fork or raises it.
      have forkLe := (Step.slot ok).chainStep.fork_le
      have slotSucc := (advanceSlotAcross_cases ok).1
      exact ⟨ih (fun f le => covers f (Nat.le_trans le forkLe))
        (fun pq => delays (Nat.le_trans pq forkLe))
        (fun izar => izarAligned (Nat.le_trans izar forkLe))
        (fun early izar => order early (Nat.le_trans izar forkLe))
        ((Nat.div_le_div_right (by omega)).trans within) ⟨boundedBefore, budgeted.2⟩
          signersBefore opened.1 floored.1 underived.1,
        trivial⟩
    | @block fork before after engine signed due okBlock =>
      obtain ⟨blockRun, rfl⟩ := applySignedBlock_steps okBlock
      have processed := blockRun.processedOk
      have sameSlot := processBlock_slot processed
      have spentLe : run.spent ≤ step.allowance := by
        obtain ⟨dep, load⟩ := budgeted.2
        simp only [Run.spent, Step.spent, ChainSpend.add_deposits, ChainSpend.add_load] at dep load
        exact ⟨by omega, by omega⟩
      have prefixBudget : run.DepositBudget limits step.allowance := ⟨boundedBefore, spentLe⟩
      have prefixWithin : before.slot.toNat / preset.SLOTS_PER_EPOCH.toNat ≤
          startEpoch + epochs := by
        rw [← sameSlot]
        exact within
      have charged :=
        ih covers delays izarAligned order prefixWithin prefixBudget signersBefore opened
          floored.1 underived.1
      refine ⟨charged, fun pq => ?_⟩
      -- The prefix keeps the facts of the chain, so the state before the block keeps them.
      obtain ⟨count, beforeHolds⟩ := Run.chainHolds_of_inputs (y := ⟨fork, before⟩) conditions fits
        covers inclusion activationIncrement delays izarAligned order consensus fresh holds run
        prefixWithin prefixBudget signersBefore opened charged underived.1
      have cond := conditions.spend spentLe
      have time : (getCurrentEpoch before).toNat ≤ startEpoch + epochs := by
        rwa [getCurrentEpoch_toNat]
      have runCond := beforeHolds.run cond time
      have budgetLe : ∀ t, getBaseRewardTotal config before = .ok t → t.toNat ≤ budget :=
        fun _ read => by
          have le := getBaseRewardTotal_le_budget
            (beforeHolds.bounded.size_le.trans runCond.load.1)
            (beforeHolds.bounded.effective_le runCond
              (show (getCurrentEpoch before).toNat - startEpoch ≤ epochs by omega)) (by
              have := runCond.tripled
              omega) read
          have increment := runCond.effectiveStart
          omega
      -- Each effective balance is within the PQ cap, before and after the block.
      have capped : ∀ {s : BeaconState preset fork}, Shaped s →
          ∀ i, effectiveAt ⟨fork, s⟩ i ≤ preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat := by
        intro s shaped i
        by_cases inside : i < s.validators.data.size
        · simp only [effectiveAt, Array.getElem?_eq_getElem inside, Option.map_some,
            Option.getD_some]
          exact (UInt64.le_iff_toNat_le.mp (shaped.capped _ (Array.getElem_mem inside))).trans
            ((UInt64.le_iff_toNat_le.mp
              (capBoundAt_le_capMaxAt conditions.run.caps fork _)).trans
              (Nat.le_of_eq (congrArg UInt64.toNat (capMaxAt_of_pq pq))))
        · simp [effectiveAt, Array.getElem?_eq_none (by omega : s.validators.data.size ≤ i)]
      have afterFloor : TotalActiveFloor config blockRun.result := floored.2
      -- A block keeps the epoch, both attesting sets and the reward curve.
      have beforeFloor : TotalActiveFloor config before := by
        intro late epoch which set total read based
        rw [← (setsKept_processBlock processed).getAttestingSet_eq late] at read
        rw [← processBlock_baseRewardTotal processed] at based
        exact afterFloor late epoch (by
          simpa only [getPreviousEpoch, getCurrentEpoch, ApplySignedBlockRun.result,
            sameSlot] using which) set total read based
      -- The block runs at the slot of its state, so no slot lies between them.
      have atSlot := (processBlock_parentRoot processed).1
      have none : advanceSlotsAcross config checks
          (signed.message.slot.toNat - before.slot.toNat) ⟨fork, before⟩ =
            .ok ⟨fork, before⟩ := by
        rw [atSlot, Nat.sub_self]
        rfl
      have charge : PqBlockCharge config checks
          (orbitFloorBound preset config preset.MAX_EFFECTIVE_BALANCE_IZAR.toNat budget)
          ⟨fork, before⟩ signed blockRun.result :=
        PqBlockCharge.of_floor ejection
          (fun _ advanced advancedOk => by
            rw [none, Except.ok.injEq, ForkedBeaconState.mk.injEq] at advancedOk
            obtain rfl := eq_of_heq advancedOk.2
            exact ⟨capped beforeHolds.shaped, beforeFloor, budgetLe⟩)
          (fun _ => ⟨capped (processBlock_shaped conditions.run.caps processed beforeHolds.shaped),
            afterFloor, fun t read => budgetLe t ((processBlock_baseRewardTotal processed) ▸ read)⟩)
      exact ⟨((charge pq).1 before none).trans bound, ((charge pq).2).trans bound⟩

/-- On mainnet the PQ step's orbit bound is the floor bound at the 8192 ETH cap and `2^57` Gwei.

It is 1,393,230,062,551,040 Gwei, with no room to spare. -/
theorem BlockStep.orbit_pqMainnet :
    BlockStep.pqMainnet.orbit = orbitFloorBound Preset.mainnet Config.mainnet
      Preset.mainnet.MAX_EFFECTIVE_BALANCE_IZAR.toNat (2 ^ 57) := by
  rw [orbitFloorBound_mainnet]
  rfl

end EthLib.Consensus
