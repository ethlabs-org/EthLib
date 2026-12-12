import EthLib.Consensus.Transition.EpochUpdates

open EthLib.Consensus EthLib.Consensus.Preset

namespace Task322.NonPartialControl

theorem mainnet_lookahead : mainnet.MIN_SEED_LOOKAHEAD = 1 := by decide

theorem minimal_lookahead : minimal.MIN_SEED_LOOKAHEAD = 1 := by decide

-- This checks the scalar update, not a reached branch or a complete BridgeFits instance.
theorem untouched :
    updatedEffectiveBalance mainnet 8192000000000 8192000000000 8192000000000 =
      .ok 8192000000000 := by rfl

theorem at_downward_margin :
    updatedEffectiveBalance mainnet 8192000000000 (8192000000000 - 250000000)
      8192000000000 = .ok 8192000000000 := by rfl

theorem one_gwei_beyond_margin :
    updatedEffectiveBalance mainnet 8192000000000 (8192000000000 - 250000001)
      8192000000000 = .ok 8191000000000 := by rfl

-- The first-update penalty amount already used by the PR 73 review gives the same bucket.
theorem first_update_control :
    updatedEffectiveBalance mainnet 8192000000000 (8192000000000 - 665900413)
      8192000000000 = .ok 8191000000000 := by rfl

theorem empty_origin_exposure :
    ¬ (0 < (0 : Nat) ∨ 250000000 < (8192000000000 - 8192000000000 : Nat)) := by decide

-- Conditional ledger accounting: admission on A weighs two, admission on B weighs one.
--
-- The other keys' price differences, departure credits and cohort uplift are all zero.
theorem conditional_admission_gap :
    (2 * 8192000000000 + 8192000000000 : Int) -
      (2 * 8191000000000 + 8191000000000) = 3000000000 := by decide

theorem positive_gap : ¬ (3000000000 : Int) ≤ 0 := by decide

#print axioms untouched
#print axioms at_downward_margin
#print axioms one_gwei_beyond_margin
#print axioms first_update_control
#print axioms empty_origin_exposure
#print axioms conditional_admission_gap
#print axioms positive_gap

end Task322.NonPartialControl
