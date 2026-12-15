import KernelControls.LeakWitnessSteps

/-!
# The slots of the leaking-run witness that end no epoch, and the caching of every slot

Each `cachedN` checks `processSlot` at slot `N` in the kernel, at about 7 GiB and 1 min each.

Each `stepN` is then one slot from `N` to `N + 1` that ends no epoch.

The crossings at slots 87 and 95 start from `cached87` and `cached95`.

Their epoch transitions are in `LeakWitnessCross0` and `LeakWitnessCross1`.
-/

namespace EthLib.Consensus.LeakWitness

open Base Uint64 StatePrinter

set_option maxHeartbeats 0 in
/-- `processSlot` at slot 87. -/
theorem cached87 : processSlot s0 = .ok c87 :=
  ok_of_stateEq (d := s0) (by decide +kernel) (by unfold c87; rfl)

set_option maxHeartbeats 0 in
/-- `processSlot` at slot 88. -/
theorem cached88 : processSlot s88 = .ok c88 :=
  ok_of_stateEq (d := s88) (by decide +kernel) (by unfold c88; rfl)

/-- One slot from 88, which ends no epoch. -/
theorem step88 : advanceSlot config .acceptAll s88 = .ok s89 :=
  advanceSlot_inside cached88 (by rfl) (by decide)

set_option maxHeartbeats 0 in
/-- `processSlot` at slot 89. -/
theorem cached89 : processSlot s89 = .ok c89 :=
  ok_of_stateEq (d := s89) (by decide +kernel) (by unfold c89; rfl)

/-- One slot from 89, which ends no epoch. -/
theorem step89 : advanceSlot config .acceptAll s89 = .ok s90 :=
  advanceSlot_inside cached89 (by rfl) (by decide)

set_option maxHeartbeats 0 in
/-- `processSlot` at slot 90. -/
theorem cached90 : processSlot s90 = .ok c90 :=
  ok_of_stateEq (d := s90) (by decide +kernel) (by unfold c90; rfl)

/-- One slot from 90, which ends no epoch. -/
theorem step90 : advanceSlot config .acceptAll s90 = .ok s91 :=
  advanceSlot_inside cached90 (by rfl) (by decide)

set_option maxHeartbeats 0 in
/-- `processSlot` at slot 91. -/
theorem cached91 : processSlot s91 = .ok c91 :=
  ok_of_stateEq (d := s91) (by decide +kernel) (by unfold c91; rfl)

/-- One slot from 91, which ends no epoch. -/
theorem step91 : advanceSlot config .acceptAll s91 = .ok s92 :=
  advanceSlot_inside cached91 (by rfl) (by decide)

set_option maxHeartbeats 0 in
/-- `processSlot` at slot 92. -/
theorem cached92 : processSlot s92 = .ok c92 :=
  ok_of_stateEq (d := s92) (by decide +kernel) (by unfold c92; rfl)

/-- One slot from 92, which ends no epoch. -/
theorem step92 : advanceSlot config .acceptAll s92 = .ok s93 :=
  advanceSlot_inside cached92 (by rfl) (by decide)

set_option maxHeartbeats 0 in
/-- `processSlot` at slot 93. -/
theorem cached93 : processSlot s93 = .ok c93 :=
  ok_of_stateEq (d := s93) (by decide +kernel) (by unfold c93; rfl)

/-- One slot from 93, which ends no epoch. -/
theorem step93 : advanceSlot config .acceptAll s93 = .ok s94 :=
  advanceSlot_inside cached93 (by rfl) (by decide)

set_option maxHeartbeats 0 in
/-- `processSlot` at slot 94. -/
theorem cached94 : processSlot s94 = .ok c94 :=
  ok_of_stateEq (d := s94) (by decide +kernel) (by unfold c94; rfl)

/-- One slot from 94, which ends no epoch. -/
theorem step94 : advanceSlot config .acceptAll s94 = .ok s95 :=
  advanceSlot_inside cached94 (by rfl) (by decide)

set_option maxHeartbeats 0 in
/-- `processSlot` at slot 95. -/
theorem cached95 : processSlot s95 = .ok c95 :=
  ok_of_stateEq (d := s95) (by decide +kernel) (by unfold c95; rfl)

set_option maxHeartbeats 0 in
/-- `processSlot` at slot 96. -/
theorem cached96 : processSlot s96 = .ok c96 :=
  ok_of_stateEq (d := s96) (by decide +kernel) (by unfold c96; rfl)

/-- One slot from 96, which ends no epoch. -/
theorem step96 : advanceSlot config .acceptAll s96 = .ok s97 :=
  advanceSlot_inside cached96 (by rfl) (by decide)

set_option maxHeartbeats 0 in
/-- `processSlot` at slot 97. -/
theorem cached97 : processSlot s97 = .ok c97 :=
  ok_of_stateEq (d := s97) (by decide +kernel) (by unfold c97; rfl)

/-- One slot from 97, which ends no epoch. -/
theorem step97 : advanceSlot config .acceptAll s97 = .ok s98 :=
  advanceSlot_inside cached97 (by rfl) (by decide)

end EthLib.Consensus.LeakWitness
