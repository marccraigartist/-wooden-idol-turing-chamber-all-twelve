import WoodenIdolNativeLaneWitness

/-!
Native-only interface for connecting a coded proof search to the actual 16AF
helix machine. The accepted-code predicate and the halt-to-code simulation
must be supplied by an implementation. This module does not construct an
IΣ₁ proof-search program or claim the arithmetic Gödel theorem by itself.
-/

namespace WoodenIdolNativeSearchContract

open FoundationStoneTest16AF
open WoodenIdolTuringBridgePhase2B
open WoodenIdolTuringBridgePhase2C
open WoodenIdolNativeLaneWitness

/-- The obligation owed by a native proof-search compiler: a genuine 16AF
halt can only happen after accepting a coded proof. -/
def HaltingTraceProducesCode (search : Program) (input : Nat × Nat)
    (accepted : Nat → Prop) : Prop :=
  ∀ fuel, hrun search fuel (helixStart (search, input)) = none →
    ∃ code, accepted code

/-- If a proof checker rejects every code and a native compiled search meets
the soundness contract, that specific native program cannot halt. -/
theorem native_search_never_halts
    (search : Program) (input : Nat × Nat) (accepted : Nat → Prop)
    (noCode : ∀ code, ¬ accepted code)
    (sound : HaltingTraceProducesCode search input accepted) :
    ¬ HelixHalts (search, input) := by
  rintro ⟨fuel, halted⟩
  obtain ⟨code, acceptedCode⟩ := sound fuel halted
  exact noCode code acceptedCode

/-- The independent concrete producer halts, sends its changed A height
across B9 and opens the next B3 even when the sound native search never halts.
The `sound` and `noCode` arguments are implementation obligations. -/
theorem native_search_nonhalt_with_producer_release
    (search : Program) (input : Nat × Nat) (accepted : Nat → Prop)
    (noCode : ∀ code, ¬ accepted code)
    (sound : HaltingTraceProducesCode search input accepted) :
    ¬ HelixHalts (search, input) ∧
      HelixHalts (producer, (0, 0)) ∧
      DirectedBreath initialB12 atB12 ∧
      outputSeed atB9.chamber = ⟨7, 1, 0⟩ ∧
      nextB3.chamber.core = seedStart producer (outputSeed atB9.chamber) :=
  ⟨native_search_never_halts search input accepted noCode sound,
    producer_helix_halts, producer_directed_breath,
    producer_residue_content.1, producer_result_starts_next_turn.2⟩

#print axioms native_search_never_halts
#print axioms native_search_nonhalt_with_producer_release

end WoodenIdolNativeSearchContract
