import EthLib.Consensus.Proofs.HonestCoreQuorumLight
import EthLib.Consensus.Proofs.ForkSchedule
import EthLib.Consensus.Proofs.CoreEntryProgress

/-!
# The honest core quorum margins are not met by a light kernel-scale core on minimal

This is the first control of pq-orbit-swarm task 465.

`quorum_of_genesis` and `quorum_of_genesis_top` read `N` and `C` from the config.

On a member of the minimal `Config.ScheduledFrom` family, `N` is 1,024 slot members.

`C`, `coreEntryChurnCap`, is 4,194,304 ETH there, from 8,192 seats at the cap over the quotient 16.

The honest members are part of the core, so the margin bounds the core stake `B` at `x` from below.

`quorum_of_genesis_top` needs `B ≥ 5C`, which is `2,560 · MAX_EFFECTIVE_BALANCE_IZAR`.

`quorum_of_genesis` needs `B ≥ 2C + 3NM`, which is `4,096 · MAX_EFFECTIVE_BALANCE_IZAR`.

A member's weight is at most the cap on runs from genesis (`balanceAt_le_pq`).

So the core has at least 2,560 or 4,096 members, far above the 8 measured in the kernel.

The x-level forms `quorum_of_x` and `quorum_two_epochs_top` take `N` and `C` as parameters.

`N` is an upper bound on each successful committee read (`count`).

`C` is an upper bound on each applicable successful churn read at an update (`churns`).

So the genesis bounds do not apply to them.

`churn_floor` shows that a successful read is at least `MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA`, 64 ETH.

So `C` is at least 64 ETH once such a read applies; a failed or absent read imposes no lower bound.

`quorum_next_epoch_top`, the half at `e + 1`, has no churn term.

Its margin is met by 8 members at 32 ETH with one dishonest: 608 ETH against 672 ETH.

`xLevel_counts` is arithmetic on assumed values, not a witness of `count` or `churns`.

The core has `k` members at 32 ETH, one dishonest, zero carry, `R = F = 0` and `C = 64 ETH`.

`N` is `⌈k / 8⌉`, the size of the last slot's committees when all `k` members attest.

The cap form needs 13 members and the top form 22, so 8 light validators meet neither.

The cap form's charge takes `M = 32 ETH`.

`bounded` reads every run from `x`, so a valid `M` is no smaller, and the count only rises.

A core that is not light meets them in the same arithmetic: `heavy_meets` prices 8 members.

The light core is what the witness of task 465 needs, so it changes two churn constants instead.
-/

namespace EthLib.Consensus.HonestCoreQuorumMinimalControl

open Base Models

/-- The constants of `minimal_constants`, decided on `Config.minimal` itself. -/
theorem minimal_constants_base :
    let C := Models.Network.coreEntryChurnCap Config.minimal Preset.minimal
    let N := (Config.minimal.CORE_SIZE.toNat + Config.minimal.ORBIT_SIZE.toNat +
      (Preset.minimal.SLOTS_PER_EPOCH.toNat - 1)) / Preset.minimal.SLOTS_PER_EPOCH.toNat
    let M := Preset.minimal.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    C = 4194304 * 10 ^ 9 ∧ N = 1024 ∧ 5 * C = 2560 * M ∧ 2 * C + 3 * (N * M) = 4096 * M := by
  decide +kernel

/-- The core churn cap, slot members and cap of a member of the minimal family.

They are read from `Config.minimal`.

`5C` is 2,560 caps and `2C + 3NM` is 4,096 caps. -/
theorem minimal_constants {config : Config} (scheduled : config.ScheduledFrom Config.minimal) :
    let C := Models.Network.coreEntryChurnCap config Preset.minimal
    let N := (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
      (Preset.minimal.SLOTS_PER_EPOCH.toNat - 1)) / Preset.minimal.SLOTS_PER_EPOCH.toNat
    let M := Preset.minimal.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    C = 4194304 * 10 ^ 9 ∧ N = 1024 ∧ 5 * C = 2560 * M ∧ 2 * C + 3 * (N * M) = 4096 * M := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := scheduled.eq
  exact minimal_constants_base

/-- **The margin of `quorum_of_genesis_top` on the minimal family needs a core stake of `5C`.**

`C` is `coreEntryChurnCap`, 512 caps, so `5C` is 2,560 caps by `minimal_constants`. -/
theorem genesisTop_margin_needs {config : Config} (scheduled : config.ScheduledFrom Config.minimal)
    -- `x` is a state on the minimal preset, from PQ.
    {x : BeaconState Preset.minimal .pq} (honest : Finset ValidatorIndex) {R F : Nat}
    -- The margin of the theorem holds at `x`.
    (margin : 2 * stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config Preset.minimal) + (2 * R + 3 * F) +
        (2 * R + 3 * F + 3 * (topStake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1))
          ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
            (Preset.minimal.SLOTS_PER_EPOCH.toNat - 1)) / Preset.minimal.SLOTS_PER_EPOCH.toNat) +
          2 * R + (x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config Preset.minimal)) ≤
      3 * stake (fun v => balanceAt x v.toNat)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    -- The core stake is at least five churn caps.
    5 * Models.Network.coreEntryChurnCap config Preset.minimal ≤
        stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) ∧
      -- In balance caps, that is 2,560.
      2560 * Preset.minimal.MAX_EFFECTIVE_BALANCE_IZAR.toNat ≤
        stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) := by
  have constants := minimal_constants scheduled
  simp only at constants
  have part := stake_mono (w := fun v : ValidatorIndex => balanceAt x v.toNat)
    (S := honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))
    (fun _ member => (Finset.mem_filter.mp member).2)
  omega

/-- **The margin of `quorum_of_genesis` on the minimal family needs a core stake of `2C + 3NM`.**

That is 4,096 caps by `minimal_constants`. -/
theorem genesis_margin_needs {config : Config} (scheduled : config.ScheduledFrom Config.minimal)
    -- `x` is a state on the minimal preset, from PQ.
    {x : BeaconState Preset.minimal .pq} (honest : Finset ValidatorIndex) {R F : Nat}
    -- The margin of the theorem holds at `x`.
    (margin : 2 * stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config Preset.minimal) + (2 * R + 3 * F) +
        (2 * R + 3 * F + 3 * ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
          (Preset.minimal.SLOTS_PER_EPOCH.toNat - 1)) / Preset.minimal.SLOTS_PER_EPOCH.toNat *
            Preset.minimal.MAX_EFFECTIVE_BALANCE_IZAR.toNat)) ≤
      3 * stake (fun v => balanceAt x v.toNat)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    -- The core stake is at least 4,096 balance caps.
    4096 * Preset.minimal.MAX_EFFECTIVE_BALANCE_IZAR.toNat ≤
      stake (fun v => balanceAt x v.toNat)
        (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) := by
  have constants := minimal_constants scheduled
  simp only at constants
  have part := stake_mono (w := fun v : ValidatorIndex => balanceAt x v.toNat)
    (S := honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))
    (fun _ member => (Finset.mem_filter.mp member).2)
  omega

/-- **On the minimal family the core churn read at any state is at least 64 ETH.**

That is `MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA` of `Config.minimal`. -/
theorem churn_floor {config : Config} (scheduled : config.ScheduledFrom Config.minimal)
    {fork} {state : BeaconState Preset.minimal fork} {churn : Gwei}
    (read : getCoreEntryChurnLimit config state = .ok churn) :
    Config.minimal.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat ≤ churn.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := scheduled.eq
  -- The floor is a whole number of increments, so rounding down keeps it.
  have aligned : Config.minimal.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat %
      Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat = 0 := by decide
  exact getCoreEntryChurnLimit_ge read aligned

/-- The x-level top-form charge with `k` members at 32 ETH, zero carry, `R = F = 0`, churn `C`. -/
def topCharge (k C : Nat) : Nat :=
  let w := 32 * 10 ^ 9
  let N := (k + (Preset.minimal.SLOTS_PER_EPOCH.toNat - 1)) / Preset.minimal.SLOTS_PER_EPOCH.toNat
  2 * (k * w) + 5 * C + 3 * (N * w)

/-- The x-level cap-form charge with `k` members at `M = 32 ETH`, zero carry, `R = F = 0`. -/
def capCharge (k C : Nat) : Nat :=
  let w := 32 * 10 ^ 9
  let N := (k + (Preset.minimal.SLOTS_PER_EPOCH.toNat - 1)) / Preset.minimal.SLOTS_PER_EPOCH.toNat
  2 * (k * w) + 2 * C + 3 * (N * w)

/-- **The smallest light cores that meet the x-level margins on minimal, one member dishonest.**

At the churn floor the top form fails below 22 members and meets at 22.

The cap form fails below 13 members and meets at 13.

A larger churn only raises both charges.

At 8 members the top form's charge, 928 ETH, exceeds even three times the whole core, 768 ETH.

The cap form's, 736 ETH, exceeds three times the 7 honest members, 672 ETH. -/
theorem xLevel_counts :
    let C := Config.minimal.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
    let w := 32 * 10 ^ 9
    -- The churn floor.
    C = 64 * 10 ^ 9 ∧
      -- The top form: 22 members are the least that meet it.
      (∀ k < 22, 3 * ((k - 1) * w) < topCharge k C) ∧ topCharge 22 C ≤ 3 * (21 * w) ∧
      -- The cap form: 13 members are the least that meet it.
      (∀ k < 13, 3 * ((k - 1) * w) < capCharge k C) ∧ capCharge 13 C ≤ 3 * (12 * w) ∧
      -- At 8 members the top charge exceeds the whole core.
      topCharge 8 C = 928 * 10 ^ 9 ∧ 3 * (8 * w) = 768 * 10 ^ 9 ∧
      -- At 8 members the cap charge exceeds the 7 honest members.
      capCharge 8 C = 736 * 10 ^ 9 ∧ 3 * (7 * w) = 672 * 10 ^ 9 := by
  decide +kernel

/-- **A core that is not light meets the x-level margins on minimal, in arithmetic.**

Seven honest members at the cap and one dishonest member at 32 ETH have `T` = 57,376 ETH.

It prices `C = 3,586 ETH`, the churn formula `T / 16` rounded to an increment, and `N = 1`.

It executes no read of a state.

The top form charges `2T + 5C + 3 · 8,192` = 157,258 ETH.

The cap form charges 146,500 ETH (`M` = the cap).

Both are within three times the honest stake, 172,032 ETH. -/
theorem heavy_meets :
    -- The cap, the increment, the core stake, and the churn cap at that stake.
    let cap := Preset.minimal.MAX_EFFECTIVE_BALANCE_IZAR.toNat
    let inc := Preset.minimal.EFFECTIVE_BALANCE_INCREMENT.toNat
    let T := 7 * cap + 32 * 10 ^ 9
    let churn := max Config.minimal.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA.toNat
      (T / Config.minimal.CHURN_LIMIT_QUOTIENT_GLOAS.toNat)
    let C := churn - churn % inc
    -- The churn cap at this stake, and the top form.
    C = 3586 * 10 ^ 9 ∧ 2 * T + 5 * C + 3 * cap ≤ 3 * (7 * cap) ∧
      -- The cap form.
      2 * T + 2 * C + 3 * cap ≤ 3 * (7 * cap) := by
  decide +kernel

#print axioms minimal_constants
#print axioms churn_floor
#print axioms heavy_meets
#print axioms xLevel_counts
#print axioms genesisTop_margin_needs
#print axioms genesis_margin_needs

end EthLib.Consensus.HonestCoreQuorumMinimalControl
