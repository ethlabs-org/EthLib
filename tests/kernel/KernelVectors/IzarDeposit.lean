module

import EthLib.Consensus.Transition.Operations

open EthLib.Consensus EthLib.Base

/- Izar `get_validator_from_deposit` at 1880af939 reads the cap and address.

Then it discards the credentials.

A request for 258 increments distinguishes the two byte orders. -/
private def credentials : Bytes32 :=
  #v[2, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    24, 25, 26, 27, 28, 29, 30, 31]

/-- The validator of the deposit, or none when the rounding fails. -/
private def deposited (fork : Fork) : Option Validator :=
  (getValidatorFromDeposit Preset.mainnet fork (requestPubkey Validator.zeroKey) credentials
    400099999999).toOption

example : (deposited .hegota).any fun validator =>
    validator.withdrawalCredentials = credentials ∧
      validator.effectiveBalance = 400000000000 := by decide +kernel

example : (deposited .pq).any fun validator =>
    Validator.KeysAt .pq validator ∧
      validator.executionAddress = #v[12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
        22, 23, 24, 25, 26, 27, 28, 29, 30, 31] ∧
      validator.maxEffectiveBalance = 258000000000 ∧
      validator.effectiveBalance = 258000000000 := by decide +kernel
