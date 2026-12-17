import EthLib.Consensus.Transition.UpgradePq
import EthLib.Consensus.Transition.EpochPending
import PqRing.OrbitRedrawDraws
import PqRing.RegistrationKeysControl

/-!
# The upgrade checks activation and slashing for both kinds of source

This is a control for pq-orbit-swarm task 401, at consensus-specs fe6624861.

Before fe6624861, the merge loop of the upgrade applied a pair whose source was not yet active.

The upgrade still checks the source. Heze checks the target at registration.

The state `heze` is a constructed minimal Heze state at slot 80, epoch 10, not a run from genesis.

- Validator 0, the target `T`, is active and compounding, and its position recorded a threshold.
- Validator 1, `P`, has `0x01` credentials and is pending: its activation epoch is 20.
- Validator 2, `S`, has `0x01` credentials and is active.

The control runs one pass of the merge loop, `applyCappedConsolidation`, on each pair into `T`.

- `pending_skipped`: the pass skips `P → T`, and the state stays.
- `active_applied`: the pass applies `S → T` with all 32 ETH of `S`, so `T` holds 96 ETH.
  It shows that the skip in `pending_skipped` comes from `P`'s activity.

The code before fe6624861 applies `P → T`, so `pending_skipped` fails there.

The file has no `module` header, so the kernel reads the bodies of the definitions it evaluates.
-/

namespace EthLib.Consensus.ActiveMergeControl

open Base RegistrationKeysControl

/-- `P`, with `0x01` credentials and 32 ETH, active only from epoch 20. -/
def pending : Validator := { validatorWith 8 1 32000000000 with activationEpoch := 20 }

/-- `S`, with `0x01` credentials and 32 ETH, active. -/
def active : Validator := validatorWith 7 1 32000000000

/-- The Heze state with `T`, `P` and `S`. -/
def heze : BeaconState Preset.minimal .hegota :=
  { RegistrationKeysControl.heze with
    validators := .ofData #[target, pending, active] (fun h => absurd h (by decide))
    balances := ⟨#[64000000000, 32000000000, 32000000000], fun h => absurd h (by decide)⟩ }

/-- `T`'s position, 0, recorded a threshold of 2,048 ETH. -/
def thresholds : Std.TreeMap Nat Gwei := (∅ : Std.TreeMap Nat Gwei).insert 0 2048000000000

/-- What a pass leaves: the applied transfers and `T`'s balance.

From b2ac52cef a transfer carries its amount. -/
def reads (result : Except AccessorError
    (BeaconState Preset.minimal .hegota × List (ValidatorIndex × ValidatorIndex × Gwei))) :
    List (ValidatorIndex × ValidatorIndex × Gwei) × Option Gwei :=
  match result with
  | .ok (after, applied) => (applied, after.balances.data[0]?)
  | .error _ => ([], none)

/-- The pass skips the pending source `P`, and `T` keeps 64 ETH. -/
theorem pending_skipped :
    reads (applyCappedConsolidation thresholds (heze, []) (1, 0)) = ([], some 64000000000) := by
  decide +kernel

/-- The pass applies the active source `S`, moving its 32 ETH, and `T` holds 96 ETH. -/
theorem active_applied :
    reads (applyCappedConsolidation thresholds (heze, []) (2, 0)) =
      ([(2, 0, 32000000000)], some 96000000000) := by
  decide +kernel

/-- A constructed inactive target distinguishes the loop from the earlier two-sided check.

This input tests the loop alone. It does not claim that Heze admits this pair. -/
theorem target_not_rechecked :
    let late := { target with activationEpoch := 20 }
    let s := { heze with
      validators := .ofData #[late, pending, active] (fun h => absurd h (by decide)) }
    reads (applyCappedConsolidation thresholds (s, []) (2, 0)) =
      ([(2, 0, 32000000000)], some 96000000000) := by
  decide +kernel

/-- Even mature unswept funds get the fixed date. Slashed validators keep their booking. -/
theorem pending_dates :
    let dates := fun (w : Epoch) (slashed : Bool) =>
      (upgradePqValidator 10 16384 false
        { active with exitEpoch := 9, withdrawableEpoch := w, slashed := slashed }).toOption.map
        fun v => (v.exitEpoch, v.withdrawableEpoch)
    dates 16660 false = some (9, 16394) ∧ dates 42 false = some (9, 16394) ∧
      dates 9 false = some (9, 16394) ∧ dates 9 true = some (9, 9) ∧
      dates 16660 true = some (9, 16660) := by
  decide +kernel

/-- Run a transfer, convert the source, then process a reached 1 ETH top-up at its PQ key. -/
def topUp (exit date : Epoch) (left : Gwei) (next : Epoch) :
    Except TransitionError (Epoch × Epoch × Gwei × Gwei × Nat) := do
  let v := { active with exitEpoch := exit, withdrawableEpoch := date }
  let pre := { heze with
    validators := .ofData #[target, pending, v] (fun h => absurd h (by decide))
    balances := ⟨#[64000000000, 32000000000, 32000000000 + left], fun h => absurd h (by decide)⟩ }
  let merged ← liftAccessor (applyUpgradeConsolidation pre 2 0 32000000000)
  let w ← upgradePqValidator 10 16384 false (← liftAccessor (getValidator merged 2))
  let key := requestPubkey (Vector.replicate 36 7)
  let post := { OrbitRedrawControl.source with
    validators := .ofData #[{ w with pubkey := key }] (fun h => absurd h (by decide))
    balances := ⟨#[← liftAccessor (getBalance merged 2)], fun h => absurd h (by decide)⟩ }
  let d : PendingDeposit := ⟨key, w.withdrawalCredentials, 1000000000, Vector.replicate 96 0, 0⟩
  let pass ← passPendingDeposits Config.minimal .bls (fun _ => false) next 0 post 0 0 #[] [d]
  return (w.exitEpoch, w.withdrawableEpoch, w.effectiveBalance,
    ← liftAccessor (getBalance pass.val.state 0), pass.val.postponed.size)

/-- A reached exit stays reached. The queue postpones the top-up through the date boundary. -/
theorem topUp_timing :
    (topUp 9 9 0 11).toOption = some (9, 16394, 0, 0, 1) ∧
    (topUp 9 9 1 11).toOption = some (9, 16394, 0, 1, 1) ∧
    (topUp 9 42 0 16394).toOption = some (9, 16394, 0, 0, 1) ∧
    (topUp 9 42 0 16395).toOption = some (9, 16394, 0, 1000000000, 0) ∧
    (topUp 12 44 0 11).toOption = some (10, 16394, 0, 0, 1) ∧
    (topUp FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH 0 11).toOption = some (10, 16394, 0, 0, 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Run both kinds of pair after legacy-key filtering. The queued source exited before the fork. -/
def combined (registered slashed : Bool) (amount : Gwei) (dest : ValidatorIndex := 0) :
    Except AccessorError (Array Gwei × Gwei × Epoch × Epoch) := do
  let exited := { sourceB with exitEpoch := 9, withdrawableEpoch := 16660, slashed := slashed }
  let s := { RegistrationKeysControl.heze with
    validators := .ofData #[target, sourceA, exited] (fun h => absurd h (by decide))
    balances := ⟨#[66000000000, 32000000000, amount], fun h => absurd h (by decide)⟩ }
  let self : ValidatorPQRegistration := ⟨0, 0, keyData, 100, 70⟩
  let entries := if registered then #[self, ⟨1, 0, keyData, 0, 70⟩] else #[self]
  let pairs := consolidationPairs entries [⟨2, dest⟩]
  let (s, caps) ← upgradeCredentialsStep (s, ∅) self
  let (s, _) ← pairs.foldlM (applyCappedConsolidation caps) (s, [])
  let v ← getValidator s 2
  return (s.balances.data, (← getValidator s 0).effectiveBalance, v.exitEpoch, v.withdrawableEpoch)

/-- No consolidation registration: 34 ETH moves despite a 32 ETH source effective balance.
The target gains 36 ETH of effective balance, so the sum rises by 4 ETH. -/
theorem pending_only :
    (combined false false 34000000000).toOption =
      some (#[100000000000, 32000000000, 0], 100000000000, 9, 16660) := by
  decide +kernel

theorem registered_first :
    (combined true false 34000000000).toOption =
      some (#[100000000000, 0, 32000000000], 100000000000, 9, 16660) := by
  decide +kernel

theorem zero_still_applies :
    (combined false false 0).toOption =
      some (#[66000000000, 32000000000, 0], 66000000000, 9, 16660) := by
  decide +kernel

theorem slashed_skipped :
    (combined false true 34000000000).toOption =
      some (#[66000000000, 32000000000, 34000000000], 64000000000, 9, 16660) := by
  decide +kernel

theorem no_redirect :
    (combined true false 34000000000 1).toOption =
      some (#[98000000000, 0, 34000000000], 98000000000, 9, 16660) := by
  decide +kernel

/-- Fix the target's threshold before either active source transfers funds. -/
def fill (request : UInt16) (actual : Gwei) (pairs : List (ValidatorIndex × ValidatorIndex)) :
    Except AccessorError (Option Gwei × Array Gwei × Gwei) := do
  let state := { RegistrationKeysControl.heze with
    balances := ⟨#[actual, 32000000000, 32000000000], fun h => absurd h (by decide)⟩ }
  let (state, caps) ← upgradeCredentialsStep (state, ∅) ⟨0, 0, keyData, request, 70⟩
  let (state, _) ← pairs.foldlM (applyCappedConsolidation caps) (state, [])
  return (caps[0]?, state.balances.data, (← getValidator state 0).effectiveBalance)

/-- Even after a transfer the target may have less actual than effective balance. -/
theorem target_not_lowered :
    (fill 100 20000000000 [(1, 0)]).toOption =
      some (some 100000000000, #[52000000000, 0, 32000000000], 64000000000) := by
  decide +kernel

/-- A request below 64 ETH leaves 3.5 ETH of room, all for the first source. -/
theorem initial_effective_floor :
    (fill 40 60500000000 [(2, 0), (1, 0)]).toOption =
      some (some 64000000000, #[64000000000, 32000000000, 28500000000], 64000000000) := by
  decide +kernel

/-- Source 1 empties and source 2 contributes only the last 2 ETH. -/
theorem fills_in_order :
    (fill 100 66000000000 [(1, 0), (2, 0)]).toOption =
      some (some 100000000000, #[100000000000, 0, 30000000000], 100000000000) := by
  decide +kernel

/-- A full target stays at its old effective balance even with excess actual balance. -/
theorem over_cap_skipped :
    (fill 80 81000000000 [(2, 0)]).toOption =
      some (some 80000000000, #[81000000000, 32000000000, 32000000000], 64000000000) := by
  decide +kernel

/-- A zero request falls back to the compounding maximum. Only EB rounds down. -/
theorem fallback_and_rounding :
    (fill 0 65500000000 [(1, 0)]).toOption =
      some (some 2048000000000, #[97500000000, 0, 32000000000], 97000000000) := by
  decide +kernel

/-- The two-validator cases of consensus-specs 7eaa5a9ce, starting after pair selection. -/
def onePair (kind : UInt8) (request : UInt16) (actual source : Gwei) :
    Except AccessorError (UInt8 × Option Gwei × Gwei × Gwei × Gwei) := do
  let state := { RegistrationKeysControl.heze with
    validators := .ofData #[validatorWith 9 kind 32000000000, sourceA]
      (fun h => absurd h (by decide))
    balances := ⟨#[actual, source], fun h => absurd h (by decide)⟩ }
  let (state, caps) ← upgradeCredentialsStep (state, ∅) ⟨0, 0, keyData, request, 70⟩
  let (state, _) ← applyCappedConsolidation caps (state, []) (1, 0)
  let v ← getValidator state 0
  return (v.withdrawalCredentials[0], caps[0]?, v.effectiveBalance,
    ← getBalance state 0, ← getBalance state 1)

/-- 32.5 ETH leaves room for 31.5, so the 40 ETH source keeps 8.5. -/
theorem fractional_room :
    (onePair 2 64 32500000000 40000000000).toOption =
      some (2, some 64000000000, 64000000000, 64000000000, 8500000000) := by
  decide +kernel

/-- A 0x01 self-registration sets a threshold without changing the prefix. -/
theorem eth1_opt_in :
    let run := fun n => (onePair 1 n 40000000000 32000000000).toOption
    run 32 = some (1, some 32000000000, 32000000000, 40000000000, 32000000000) ∧
    run 8193 = run 32 ∧ run 0 = run 32 ∧ run 31 = run 32 ∧
    run 33 = some (1, some 33000000000, 32000000000, 40000000000, 32000000000) ∧
    run 72 = some (1, some 72000000000, 72000000000, 72000000000, 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end EthLib.Consensus.ActiveMergeControl
