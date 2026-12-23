import EthLib.Consensus.Transition.LegacyValidatorExits
import EthLib.Consensus.Config
import EthLib.Consensus.DepositPubkey

/-!
# Control: the exits of legacy validators at the Izar upgrade

Controls for `initiate_legacy_validator_exits` in izar/fork.md at ethlabs-org/consensus-specs 1880af939.

That commit has no test of its own for the rule, so every expected value is worked out by hand from it.

The upgrade is at epoch `F = 6`, with the delay `UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY` of the minimal configuration, 16,384.

So the new withdrawable epoch is `F + delay = 16,390`.
-/

namespace EthLib.Consensus.LegacyValidatorExitsControl

open Base Cryptography.Bls

/-- The upgrade epoch. -/
def F : Epoch := 6

/-- `UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY` of the minimal configuration. -/
def delay : Epoch := Config.minimal.UNREGISTERED_VALIDATOR_WITHDRAWABILITY_DELAY

/-- A stand-in for Izar `is_legacy_validator`, used to exercise the exit dates.

It is not the literal Izar key comparison: it compares `xmssPubkey` with EthLib's SHAKE256 derivation at d2aa130.

The specification compares the Izar `pubkey` field with keccak256 of the key and domain, then 8 zero bytes.

The helper takes the predicate as an argument, so the exit dates do not depend on the derivation. -/
def isLegacyValidator (old new : Validator) : Bool :=
  new.xmssPubkey == computeLegacyXmssPubkey old.pubkey.bytes

/-- A validator before the upgrade, with BLS key bytes `i` and the given dates. -/
def before (i : Nat) (exitEpoch withdrawableEpoch : Epoch) (slashed : Bool := false) : Validator where
  pubkey := ⟨Vector.replicate 48 i.toUInt8⟩
  withdrawalCredentials := default
  effectiveBalance := 32_000_000_000
  slashed := slashed
  activationEligibilityEpoch := 0
  activationEpoch := 0
  exitEpoch := exitEpoch
  withdrawableEpoch := withdrawableEpoch
  xmssPubkey := Validator.zeroKey
  vrfRoot := Validator.zeroKey

/-- The validator after the upgrade's key assignment, legacy or with registered PQ data. -/
def after (v : Validator) (legacy : Bool) : Validator :=
  { v with xmssPubkey :=
      if legacy then computeLegacyXmssPubkey v.pubkey.bytes else Vector.replicate 40 7 }

/-- One validator through the helper, at epoch `epoch`. -/
def run1 (epoch : Epoch) (v : Validator) (legacy : Bool) :
    Except AccessorError (Array Validator) :=
  initiateLegacyValidatorExits isLegacyValidator epoch delay #[v] #[after v legacy]

/-- The exit and withdrawable epochs of the only validator after `run1`, or `none` on an error. -/
def dates (epoch : Epoch) (v : Validator) (legacy : Bool) : Option (Epoch × Epoch) :=
  match run1 epoch v legacy with
  | .ok #[w] => some (w.exitEpoch, w.withdrawableEpoch)
  | _ => none

/-- The exit and withdrawable epochs of the only validator after a run with `old` before and `new` after. -/
def datesOf (old new : Validator) : Option (Epoch × Epoch) :=
  match initiateLegacyValidatorExits isLegacyValidator F delay #[old] #[new] with
  | .ok #[w] => some (w.exitEpoch, w.withdrawableEpoch)
  | _ => none

#guard delay == 16384
#guard F + delay == 16390
#guard isLegacyValidator (before 1 0 0) (after (before 1 0 0) true)
#guard !isLegacyValidator (before 1 0 0) (after (before 1 0 0) false)

/-! ## Slashed validators are skipped -/

-- Slashed with an exit queued after the fork: both dates stay, the exit included.
#guard dates F (before 2 (F + 3) (F + 8192) true) true == some (F + 3, F + 8192)
-- Slashed and active: nothing changes.
#guard dates F (before 2 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH true) true ==
  some (FAR_FUTURE_EPOCH, FAR_FUTURE_EPOCH)

/-! ## Validators withdrawable before the fork are skipped

The test is strict: withdrawable at `F - 1` is skipped, withdrawable at `F` is not. -/

-- Withdrawable at F - 1: nothing changes.
#guard dates F (before 3 (F - 2) (F - 1)) true == some (F - 2, F - 1)
-- Withdrawable at F: not skipped; the exit stays at F - 1 and the withdrawal waits for F + delay.
#guard dates F (before 3 (F - 1) F) true == some (F - 1, F + delay)

/-! ## Active validators exit at the fork -/

-- No exit: it exits at F and is withdrawable at F + delay.
#guard dates F (before 4 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH) true == some (F, F + delay)

/-! ## Queued exits come forward, and a later withdrawal date stays -/

-- Exit queued at F + 3, withdrawable at F + 259: exit F, withdrawable F + delay, the later date.
#guard dates F (before 5 (F + 3) (F + 259)) true == some (F, F + delay)
-- Exit queued at F + 1: it comes forward to F.
#guard dates F (before 5 (F + 1) (F + 257)) true == some (F, F + delay)
-- Exit at F: it stays at F.
#guard dates F (before 5 F (F + 256)) true == some (F, F + delay)
-- Exit already passed, withdrawable at F + 1: the exit stays, and the withdrawal moves to F + delay.
#guard dates F (before 5 (F - 1) (F + 1)) true == some (F - 1, F + delay)
-- Withdrawable after F + delay: the later date stays, so the withdrawal is not brought forward.
#guard dates F (before 5 (F + 10) (F + delay + 100)) true == some (F, F + delay + 100)
-- Withdrawable exactly at F + delay: it stays.
#guard dates F (before 5 (F + 10) (F + delay)) true == some (F, F + delay)

/-! ## The conditions read the validator before the upgrade

Here the validator after the upgrade carries other dates than the one before it. -/

-- Before: withdrawable at F - 1, so skipped; the dates after the upgrade stay as they are.
#guard datesOf (before 6 (F - 2) (F - 1)) (after (before 6 (F - 2) 100) true) == some (F - 2, 100)
-- Before: exit queued at F + 3; after: exit at F + 1. The exit becomes min(F + 3, F) = F.
#guard datesOf (before 6 (F + 3) (F + 259)) (after (before 6 (F + 1) (F + 259)) true) ==
  some (F, F + delay)
-- Before: slashed; after: not slashed. The validator is skipped.
#guard datesOf (before 6 (F + 3) (F + 8192) true) (after (before 6 (F + 3) (F + 8192)) true) ==
  some (F + 3, F + 8192)

/-! ## Validators that are not legacy -/

-- Not legacy, active: unchanged.
#guard (match run1 F (before 7 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH) false with
  | .ok out => out == #[after (before 7 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH) false]
  | .error _ => false)
-- Not legacy, with a queued exit: unchanged.
#guard (match run1 F (before 7 (F + 3) (F + 259)) false with
  | .ok out => out == #[after (before 7 (F + 3) (F + 259)) false]
  | .error _ => false)

/-! ## Errors -/

-- The withdrawable epoch `2^64 - 2 + 2` overflows, even for a slashed validator.
#guard (match initiateLegacyValidatorExits isLegacyValidator (UInt64.ofNat (2 ^ 64 - 2)) 2
    #[before 8 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH true]
    #[after (before 8 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH true) true] with
  | .error (.arith .overflow) => true
  | _ => false)
-- The sum is computed before the loop, so an empty registry overflows too.
#guard (match initiateLegacyValidatorExits isLegacyValidator (UInt64.ofNat (2 ^ 64 - 2)) 2 #[] #[] with
  | .error (.arith .overflow) => true
  | _ => false)
-- An index that the registry before the upgrade lacks fails at that index.
#guard (match initiateLegacyValidatorExits isLegacyValidator F delay #[]
    #[after (before 9 FAR_FUTURE_EPOCH FAR_FUTURE_EPOCH) false] with
  | .error (.indexOutOfRange 0) => true
  | _ => false)

end EthLib.Consensus.LegacyValidatorExitsControl
