import WoodenIdolTuringBridgeB12

/-!
# A halted carrier hands a linked seed to a different native program

An external B12 boundary may select a new native program while preserving
the received seed, source and honest route. A finite carrier halts, releases
its input A height at B9, and receives it at B12. The new program installs
that height at B3. No machine step or halt is attributed to the new program.
-/

namespace WoodenIdolCrossProgramHandoff

open FoundationStoneTest16AF
open WoodenIdolTuringBridgePhase2
open WoodenIdolTuringBridgePhase2B
open WoodenIdolTuringBridgePhase2C

/-- Retain the external encounter at a program-selection boundary. Only the
native status is reobserved for the newly selected program. -/
def selectProgram {old : Program} (s : BreathState old) (new : Program) :
    BreathState new where
  chamber := {
    core := s.chamber.core
    frame := s.chamber.frame
    status := observedStatus new s.chamber.core
    status_exact := rfl
    route_honest := s.chamber.route_honest }
  linked := s.linked
  linked_honest := s.linked_honest

theorem selectProgram_keeps_source_and_seed {old : Program}
    (s : BreathState old) (new : Program) :
    (selectProgram s new).chamber.frame.source = s.chamber.frame.source ∧
      (selectProgram s new).chamber.frame.route = s.chamber.frame.route ∧
      (selectProgram s new).linked = s.linked := by
  exact ⟨rfl, rfl, rfl⟩

/-- A carrier that takes no native steps and halts at its first instruction. -/
def carrier : Program := [halt]
def encodedSeed (source n : Nat) : LinkedSeed := ⟨source, n, 0⟩

def carrierB12Start (source n : Nat) : BreathState carrier :=
  breathAt carrier (seedStart carrier (encodedSeed source n))
    B12 .outward (encodedSeed source n)
def carrierB3 (source n : Nat) : BreathState carrier :=
  intakeState (carrierB12Start source n) (encodedSeed source n)
def carrierB6 (source n : Nat) : BreathState carrier :=
  completeState (carrierB3 source n) (carrierB3 source n).chamber.core
def carrierB9 (source n : Nat) : BreathState carrier :=
  releaseBreathState (carrierB6 source n)
def carrierB12Received (source n : Nat) : BreathState carrier :=
  receiveState (carrierB9 source n)

theorem carrier_native_halt (source n : Nat) :
    hstep carrier (carrierB3 source n).chamber.core = none := by
  have hpc : (carrierB3 source n).chamber.core.pc = 0 := rfl
  simp [hstep, fetch, carrier, hpc, halt]

theorem carrier_directed_breath (source n : Nat) :
    DirectedBreath (carrierB12Start source n)
      (carrierB12Received source n) := by
  refine ⟨carrierB3 source n, carrierB6 source n,
    carrierB9 source n, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, encodedSeed source n, rfl, rfl⟩
  · refine ⟨rfl, rfl, 0, (carrierB3 source n).chamber.core,
      rfl, carrier_native_halt source n, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem carrier_output_exact (source n : Nat) :
    outputSeed (carrierB9 source n).chamber = encodedSeed source n := by
  rfl

/-- Reinterpret the received B12 state for a new native program, retaining
the actual route and linked payload from the carrier. -/
def nextB12 (source n : Nat) (new : Program) : BreathState new :=
  selectProgram (carrierB12Received source n) new

def nextB3 (source n : Nat) (new : Program) : BreathState new :=
  intakeState (nextB12 source n new) (encodedSeed source n)

theorem carrier_to_next_intake (source n : Nat) (new : Program) :
    DirectedBreath (carrierB12Start source n)
        (carrierB12Received source n) ∧
      (carrierB12Received source n).linked = some (encodedSeed source n) ∧
      DirectedIntake (nextB12 source n new) (nextB3 source n new) ∧
      (nextB3 source n new).chamber.core = helixStart (new, (n, 0)) ∧
      (nextB12 source n new).chamber.frame.route =
        (carrierB12Received source n).chamber.frame.route := by
  refine ⟨carrier_directed_breath source n, ?_, ?_, rfl, rfl⟩
  · simp only [carrierB12Received, receiveState, carrier_output_exact]
  · exact ⟨rfl, rfl, encodedSeed source n,
      by simp [nextB12, selectProgram, carrierB12Received,
        receiveState, carrier_output_exact], rfl⟩

#print axioms carrier_directed_breath
#print axioms carrier_to_next_intake

end WoodenIdolCrossProgramHandoff
