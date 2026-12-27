import PqRing.OrbitRedrawDraws

/-!
# Control: core entry carries its budget while an entrant waits, and admits once it reaches the cost

Kernel-checked control for `CoreEntryProgress`, pq-orbit-swarm task 411.

It runs `computeCoreIndicesFrom` (pq-orbit 5f07d0fe8) on one constructed PQ state.

That state is not a run from genesis.

The state is `OrbitRedrawControl.source` at slot 88, with validators of 32, 2048 and 64 ETH.

Its finalized epoch is 9, so the update of epoch 13 is not in a leak.

Its churn is 128 ETH, and the configuration is minimal with `CORE_SIZE = 1`.

Validator 1, of 2048 ETH, is the only candidate.

- `stall_chain`: with an empty retained core, the update writes the carry it read plus 128 ETH.
  Two updates in a row write 128 ETH and then 256 ETH (`Run.carry_of_stalls`).
- `free_seat_tight`: with an empty retained core, a budget of one Gwei under 2048 ETH stalls.
  The carry written is then that budget, so the bound `B` of the empty-core clause is reached.
  At 2048 ETH validator 1 enters and the carry is reset (`Run.admits_of_stalls`).
- `displacing_tight`: in the entry walk with validator 0, of 32 ETH, staying, the cost is 2112 ETH.
  That is 2048 + 2 * 32 ETH; one Gwei under it stalls, above `B = 2048 ETH`.
  So the empty-core clause needs an empty core. At the cost validator 1 displaces 0.
  It is the walk, not the whole update: the kernel does not unfold the sort of two validators.
- `stops_at_head`: with two free seats and 128 ETH, entrants of 2048 ETH then 64 ETH admit neither.
  The budget is left whole; in the other order the 64 ETH entrant is admitted.
- `bound_needed`: the stall of 256 ETH is above `3 * 64 ETH`, a false bound on the balances.
- `no_seats_errors`: with `CORE_SIZE = 0` and nobody staying, the walk errors.
  So the stall lemmas need no `0 < CORE_SIZE` premise.
- `floor_needs_alignment`: a churn floor of 200.5 ETH, not whole increments, gives 200 ETH.
  So `getCoreEntryChurnLimit_ge` needs its alignment premise.
-/

namespace EthLib.Consensus.CoreEntryProgressControl

open Base Uint64

/-- An active, non-exiting validator with effective balance `b` Gwei and a fixed key byte. -/
def validatorWith (key : UInt8) (b : Gwei) : Validator :=
  { pubkey := ⟨Vector.replicate 48 key⟩
    withdrawalCredentials := Vector.replicate 32 2
    effectiveBalance := b
    slashed := false
    activationEligibilityEpoch := 0
    activationEpoch := 0
    exitEpoch := FAR_FUTURE_EPOCH
    withdrawableEpoch := FAR_FUTURE_EPOCH
    xmssPubkey := Validator.zeroKey
    vrfRoot := Validator.zeroKey }

/-- The source of `OrbitRedrawControl` with validators of 32, 2048 and 64 ETH and carry `carry`.

`core` is the core of its set of epoch 12, the previous core of the update of epoch 13. -/
def base (carry : Gwei) (core : List ValidatorIndex) : BeaconState Preset.minimal .pq :=
  { OrbitRedrawControl.source with
    validators := .ofData #[validatorWith 7 32000000000, validatorWith 8 2048000000000,
      validatorWith 9 64000000000] rfl
    balances := ⟨#[32000000000, 2048000000000, 64000000000], rfl⟩
    attestingSets := fun _ => #v[OrbitRedrawControl.setOf 12 core [0] 3,
      OrbitRedrawControl.setOf 10 [] [2] 3, OrbitRedrawControl.setOf 11 [] [1] 3]
    coreEntryBalance := fun _ => carry }

/-- The minimal configuration with one core seat. -/
def oneSeat : Config := { Config.minimal with CORE_SIZE := 1 }

/-- The minimal configuration with two core seats. -/
def twoSeats : Config := { Config.minimal with CORE_SIZE := 2 }

/-- The carry written and the core of the update of epoch 13 with candidate 1. -/
def update (carry : Gwei) (core : List ValidatorIndex) : Option (Gwei × List ValidatorIndex) :=
  (computeCoreIndicesFrom oneSeat (base carry core) (by decide) 13 [1]).toOption.map
    fun (after, core) => (after.coreEntryBalance (by decide), core)

/-- The churn of the source is 128 ETH. -/
theorem churn_eq :
    (getCoreEntryChurnLimit oneSeat (base 0 [])).toOption = some 128000000000 := by
  decide +kernel

/-- Two stalls in a row: 0 to 128 ETH, then 128 to 256 ETH, with no one admitted. -/
theorem stall_chain :
    update 0 [] = some (128000000000, []) ∧ update 128000000000 [] = some (256000000000, []) := by
  decide +kernel

/-- With an empty retained core the carry reaches one Gwei under `B`, then the entrant enters. -/
theorem free_seat_tight :
    update 1919999999999 [] = some (2047999999999, []) ∧
      update 1920000000000 [] = some (0, [1]) := by
  decide +kernel

/-- With validator 0 staying the walk keeps a budget past `B`, one Gwei under 2112 ETH.

At 2112 ETH validator 1 displaces 0, and nothing is left. -/
theorem displacing_tight :
    (walkCoreEntrants oneSeat (base 0 [0]) [0] [] [1] 2111999999999).toOption =
        some ([0], [], 2111999999999) ∧
      (walkCoreEntrants oneSeat (base 0 [0]) [0] [] [1] 2112000000000).toOption =
        some ([], [1], 0) := by
  decide +kernel

/-- The walk stops at its first entrant.

With two free seats and 128 ETH, 2048 ETH ahead of 64 ETH admits neither and leaves the budget.

In the other order the 64 ETH entrant is admitted, and the walk stops at the 2048 ETH one. -/
theorem stops_at_head :
    (walkCoreEntrants twoSeats (base 0 []) [] [] [1, 2] 128000000000).toOption =
        some ([], [], 128000000000) ∧
      (walkCoreEntrants twoSeats (base 0 []) [] [] [2, 1] 128000000000).toOption =
        some ([], [2], 64000000000) := by
  decide +kernel

/-- The stall of 256 ETH is above three times 64 ETH, which validator 1 exceeds. -/
theorem bound_needed :
    3 * 64000000000 < (256000000000 : Nat) ∧
      (effectiveBalanceAt (base 0 []) 1).toOption = some 2048000000000 := by
  decide +kernel

/-- With no seat and nobody staying the walk errors on its first entrant. -/
theorem no_seats_errors :
    (walkCoreEntrants { Config.minimal with CORE_SIZE := 0 } (base 0 []) [] [] [2]
      1000000000000).toOption = none := by
  decide +kernel

/-- A floor of 200.5 ETH rounds down to 200 ETH. -/
theorem floor_needs_alignment :
    (getCoreEntryChurnLimit
      { Config.minimal with MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA := 200500000000 }
      (base 0 [])).toOption = some 200000000000 := by
  decide +kernel

end EthLib.Consensus.CoreEntryProgressControl
