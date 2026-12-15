import EthLib.Consensus.Proofs.HonestCoreQuorumLight
import EthLib.Consensus.Proofs.ForkSchedule

/-!
# The genesis margins of the honest core quorum cannot be met by a small core on minimal

This is the first control of pq-orbit-swarm task 465.

`quorum_of_genesis` and `quorum_of_genesis_top` read `N` and `C` from the config.

On a member of the minimal `Config.ScheduledFrom` family, `N` is 1,024 slot members.

`C`, `coreEntryChurnCap`, is 1,048,576 ETH there, from 8,192 seats at the cap over the quotient 16.

The honest members are part of the core, so the margin bounds the core stake `B` at `x` from below.

`quorum_of_genesis_top` needs `B ≥ 5C`, which is `2,560 · MAX_EFFECTIVE_BALANCE_ELECTRA`.

`quorum_of_genesis` needs `B ≥ 2C + 3NM`, which is `4,096 · MAX_EFFECTIVE_BALANCE_ELECTRA`.

A core of a few validators, as a kernel witness can hold, is far below either bound.

The x-level forms `quorum_of_x`, `quorum_next_epoch_top` and `quorum_two_epochs_top` differ.

They take `N` and `C` as parameters bounded on the run, so these bounds do not apply to them.

Their `churns` premise needs `C` at least the churn read at the update.

`churn_floor` shows that read is at least `MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA`, 64 ETH on minimal.

`xLevel_counts` then decides the smallest light cores that meet the x-level margins.

The core has `k` members at 32 ETH, one dishonest, zero carry, and `R = F = 0`.

The last slot's committees hold `⌈k / 8⌉` members, the smallest `N` that `count` admits.

The cap form needs 13 members and the top form 22, so 8 validators meet neither.
-/

namespace EthLib.Consensus.HonestCoreQuorumMinimalControl

open Base Models

/-- The constants of `minimal_constants`, decided on `Config.minimal` itself. -/
theorem minimal_constants_base :
    let C := Models.Network.coreEntryChurnCap Config.minimal Preset.minimal
    let N := (Config.minimal.CORE_SIZE.toNat + Config.minimal.ORBIT_SIZE.toNat +
      (Preset.minimal.SLOTS_PER_EPOCH.toNat - 1)) / Preset.minimal.SLOTS_PER_EPOCH.toNat
    let M := Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
    C = 1048576 * 10 ^ 9 ∧ N = 1024 ∧ 5 * C = 2560 * M ∧ 2 * C + 3 * (N * M) = 4096 * M := by
  decide +kernel

/-- The core churn cap, slot members and cap of a member of the minimal family.

They are read from `Config.minimal`.

`5C` is 2,560 caps and `2C + 3NM` is 4,096 caps. -/
theorem minimal_constants {config : Config} (scheduled : config.ScheduledFrom Config.minimal) :
    let C := Models.Network.coreEntryChurnCap config Preset.minimal
    let N := (config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
      (Preset.minimal.SLOTS_PER_EPOCH.toNat - 1)) / Preset.minimal.SLOTS_PER_EPOCH.toNat
    let M := Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat
    C = 1048576 * 10 ^ 9 ∧ N = 1024 ∧ 5 * C = 2560 * M ∧ 2 * C + 3 * (N * M) = 4096 * M := by
  obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := scheduled.eq
  exact minimal_constants_base

/-- **The margin of `quorum_of_genesis_top` on the minimal family needs a core stake of `5C`.**

`C` is `coreEntryChurnCap`, 2,560 caps by `minimal_constants`. -/
theorem genesisTop_margin_needs {config : Config} (scheduled : config.ScheduledFrom Config.minimal)
    {x : BeaconState Preset.minimal .pq} (honest : Finset ValidatorIndex) {R F : Nat}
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
    5 * Models.Network.coreEntryChurnCap config Preset.minimal ≤
      stake (fun v => balanceAt x v.toNat)
        (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) := by
  have _ := scheduled
  have part := stake_mono (w := fun v : ValidatorIndex => balanceAt x v.toNat)
    (S := honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))
    (fun _ member => (Finset.mem_filter.mp member).2)
  omega

/-- **The margin of `quorum_of_genesis` on the minimal family needs a core stake of `2C + 3NM`.**

That is 4,096 caps by `minimal_constants`. -/
theorem genesis_margin_needs {config : Config} (scheduled : config.ScheduledFrom Config.minimal)
    {x : BeaconState Preset.minimal .pq} (honest : Finset ValidatorIndex) {R F : Nat}
    (margin : 2 * stake (fun v => balanceAt x v.toNat)
          (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) +
        2 * ((x.coreEntryBalance (by decide)).toNat +
          Models.Network.coreEntryChurnCap config Preset.minimal) + (2 * R + 3 * F) +
        (2 * R + 3 * F + 3 * ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
          (Preset.minimal.SLOTS_PER_EPOCH.toNat - 1)) / Preset.minimal.SLOTS_PER_EPOCH.toNat *
            Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat)) ≤
      3 * stake (fun v => balanceAt x v.toNat)
        (honest.filter (· ∈ Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)))) :
    2 * Models.Network.coreEntryChurnCap config Preset.minimal +
        3 * ((config.CORE_SIZE.toNat + config.ORBIT_SIZE.toNat +
          (Preset.minimal.SLOTS_PER_EPOCH.toNat - 1)) / Preset.minimal.SLOTS_PER_EPOCH.toNat *
            Preset.minimal.MAX_EFFECTIVE_BALANCE_ELECTRA.toNat) ≤
      stake (fun v => balanceAt x v.toNat)
        (Models.Network.heldCore (by decide) x (getCurrentEpoch x + 1)) := by
  have _ := scheduled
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
  unfold getCoreEntryChurnLimit getExitChurnLimit at read
  cases total : getTotalActiveBalance state with
  | error e => simp [total, bind, Except.bind] at read
  | ok T =>
    simp only [total, bind, Except.bind, liftArith, Uint64.divChecked, Except.mapError, pure,
      Except.pure] at read
    split at read <;> simp at read
    subst read
    rw [← UInt64.le_iff_toNat_le]
    simp only [roundToIncrement]
    have e1 : Config.minimal.MIN_PER_EPOCH_CHURN_LIMIT_ELECTRA = 64000000000 := rfl
    have e2 : Preset.minimal.EFFECTIVE_BALANCE_INCREMENT = 1000000000 := rfl
    rw [e1, e2]
    simp only [Max.max]
    rename_i d _
    split
    · rename_i le
      have sub : d % 1000000000 ≤ d := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_mod]; exact Nat.mod_le _ _
      rw [UInt64.le_iff_toNat_le] at le ⊢
      rw [UInt64.toNat_sub_of_le _ _ sub, UInt64.toNat_mod]
      simp only [UInt64.reduceToNat] at le ⊢
      omega
    · decide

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
    C = 64 * 10 ^ 9 ∧
      (∀ k < 22, 3 * ((k - 1) * w) < topCharge k C) ∧ topCharge 22 C ≤ 3 * (21 * w) ∧
      (∀ k < 13, 3 * ((k - 1) * w) < capCharge k C) ∧ capCharge 13 C ≤ 3 * (12 * w) ∧
      topCharge 8 C = 928 * 10 ^ 9 ∧ 3 * (8 * w) = 768 * 10 ^ 9 ∧
      capCharge 8 C = 736 * 10 ^ 9 ∧ 3 * (7 * w) = 672 * 10 ^ 9 := by
  decide +kernel

#print axioms minimal_constants
#print axioms churn_floor
#print axioms xLevel_counts
#print axioms genesisTop_margin_needs
#print axioms genesis_margin_needs

end EthLib.Consensus.HonestCoreQuorumMinimalControl
