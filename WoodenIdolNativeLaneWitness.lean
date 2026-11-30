import WoodenIdolTuringBridgeB12

/-!
One concrete native halt and two independent comparisons: an arbitrary lane
at a finite checkpoint, and a concrete simple loop that never halts.
Neither comparison implements IΣ₁ proof enumeration. In particular, the
finite checkpoint alone is not a nonhalting proof.
-/

namespace WoodenIdolNativeLaneWitness

open FoundationStoneTest16AF
open WoodenIdolTuringBridgePhase2B
open WoodenIdolTuringBridgePhase2C

def producer : Program := [inc false 1, halt]
def firstSeed : LinkedSeed := ⟨7, 0, 0⟩
def producerStart : HState := seedStart producer firstSeed
def producerTerminal : HState :=
  (hrun producer 1 producerStart).getD producerStart

theorem producer_native_halts :
    hrun producer 1 producerStart = some producerTerminal ∧
      hstep producer producerTerminal = none := by
  decide

theorem producer_helix_halts : HelixHalts (producer, (0, 0)) :=
  ⟨2, by decide⟩

def initialB12 : BreathState producer :=
  breathAt producer producerStart B12 .outward firstSeed
def atB3 : BreathState producer := intakeState initialB12 firstSeed
def atB6 : BreathState producer := completeState atB3 producerTerminal
def atB9 : BreathState producer := releaseBreathState atB6
def atB12 : BreathState producer := receiveState atB9

theorem producer_b6_b9_b12 :
    Making atB3 atB6 ∧ ReleaseBoundary atB6 atB9 ∧
      Reception atB9 atB12 ∧
      atB12.linked = some (outputSeed atB9.chamber) := by
  obtain ⟨hrunEq, haltEq⟩ := producer_native_halts
  refine ⟨?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
  have hstart : atB3.chamber.core = producerStart := rfl
  exact ⟨rfl, 1, producerTerminal, by simpa only [hstart] using hrunEq,
    haltEq, rfl⟩

/-- The concrete computation also occupies the full directed encounter,
including honest intake at the initial B12 boundary. -/
theorem producer_directed_breath : DirectedBreath initialB12 atB12 := by
  exact ⟨atB3, atB6, atB9,
    ⟨rfl, rfl, firstSeed, rfl, rfl⟩,
    ⟨rfl, producer_b6_b9_b12.1⟩,
    ⟨rfl, producer_b6_b9_b12.2.1⟩,
    ⟨rfl, producer_b6_b9_b12.2.2.1⟩⟩

def nextB3 : BreathState producer :=
  intakeState atB12 (outputSeed atB9.chamber)

theorem producer_result_starts_next_turn :
    atB12.linked = some (outputSeed atB9.chamber) ∧
      nextB3.chamber.core = seedStart producer (outputSeed atB9.chamber) :=
  ⟨rfl, rfl⟩

/-- The outgoing residue contains the concrete new A height, and the next
native intake installs that same height. -/
theorem producer_residue_content :
    outputSeed atB9.chamber = ⟨7, 1, 0⟩ ∧
      nextB3.chamber.core.bodyA.height = 1 := by
  decide

/-- This theorem does not inspect or change the search lane. A known native
producer halt is still released even when another program has only a finite
running checkpoint. -/
theorem producer_halt_independent_of_search_checkpoint
    (search : Program) (searchStart checkpoint : HState) (fuel : Nat)
    (checkpoint_trace : hrun search fuel searchStart = some checkpoint) :
    Making atB3 atB6 ∧ ReleaseBoundary atB6 atB9 ∧
      Reception atB9 atB12 ∧
      atB12.linked = some (outputSeed atB9.chamber) ∧
      hrun search fuel searchStart = some checkpoint :=
  ⟨producer_b6_b9_b12.1, producer_b6_b9_b12.2.1,
    producer_b6_b9_b12.2.2.1, producer_b6_b9_b12.2.2.2, checkpoint_trace⟩

/-! A second *actual* native program can run indefinitely, while the
producer's completed result crosses B9 and reaches the next B3. This loop is
simple and carries no Gödel proof-search meaning. -/

def loopProgram : Program := [inc false 0]

theorem loop_step (s : HState) (hpc : s.pc = 0) :
    ∃ next, hstep loopProgram s = some next ∧ next.pc = 0 := by
  cases s with
  | mk pc bodyA bodyB =>
    cases hpc
    exact ⟨_, rfl, rfl⟩

theorem loop_finite (n : Nat) (s : HState) (hpc : s.pc = 0) :
    ∃ next, hrun loopProgram n s = some next ∧ next.pc = 0 := by
  induction n generalizing s with
  | zero => exact ⟨s, rfl, hpc⟩
  | succ n ih =>
    obtain ⟨mid, hstepEq, midPc⟩ := loop_step s hpc
    obtain ⟨next, hrunEq, nextPc⟩ := ih mid midPc
    exact ⟨next, by simpa only [hrun, hstepEq] using hrunEq, nextPc⟩

theorem loop_never_halts : ¬ HelixHalts (loopProgram, (0, 0)) := by
  rintro ⟨n, hn⟩
  obtain ⟨next, hrunEq, _⟩ :=
    loop_finite n (helixStart (loopProgram, (0, 0))) rfl
  rw [hrunEq] at hn
  cases hn

theorem producer_releases_while_loop_runs :
    HelixHalts (producer, (0, 0)) ∧
      Making atB3 atB6 ∧ ReleaseBoundary atB6 atB9 ∧
      Reception atB9 atB12 ∧
      nextB3.chamber.core = seedStart producer (outputSeed atB9.chamber) ∧
      ¬ HelixHalts (loopProgram, (0, 0)) :=
  ⟨producer_helix_halts,
    producer_b6_b9_b12.1, producer_b6_b9_b12.2.1,
    producer_b6_b9_b12.2.2.1,
    producer_result_starts_next_turn.2, loop_never_halts⟩

#print axioms producer_native_halts
#print axioms producer_helix_halts
#print axioms producer_b6_b9_b12
#print axioms producer_directed_breath
#print axioms producer_residue_content
#print axioms producer_halt_independent_of_search_checkpoint
#print axioms loop_never_halts
#print axioms producer_releases_while_loop_runs

end WoodenIdolNativeLaneWitness
