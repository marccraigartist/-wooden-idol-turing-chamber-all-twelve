import B5ProofSearchCode
import FoundationStoneTest16BU
import WoodenIdolNativeLaneWitness
import WoodenIdolNativeB5Conditional
import WoodenIdolCrossProgramHandoff

/-!
# Gödel B5 search through the native helix compiler

`B5ProofSearchCode.proofSearchCode` codes the unbounded search for an
`IΣ₁` proof of its own internal consistency sentence. The previously proved
16BU compiler takes that partial-recursive code to a genuine finite 16AF
helix problem. The code and universal program are classically selected;
this proof does not print their instruction list or the encoded input.

The proof search never halts by Gödel II. Every finite native run therefore
retains a checkpoint. An independent concrete native program still halts at
B6 and transfers its finite output via B9/B12 to the next B3 intake.
This is a theorem for these particular programs, not a halting decider.
-/

namespace WoodenIdolNativeB5FullBridge

open FoundationStoneTest16AF
open WoodenIdolTuringBridgePhase2B
open WoodenIdolTuringBridgePhase2C
open WoodenIdolNativeLaneWitness

set_option autoImplicit false

noncomputable def nativeSearchProblem : Problem :=
  FoundationStoneTest16BU.sourceToHelixProblem
    B5ProofSearchCode.proofSearchCode

/-- The compiler's fixed native program receives the search code encoded in
the A entrance height; the B entrance height is zero. -/
theorem nativeSearchProblem_fields :
    nativeSearchProblem =
      (FoundationStoneTest16BU.fixedZeroRelayProgram,
        (FoundationStoneTest16BS.packedInput
          B5ProofSearchCode.proofSearchCode, 0)) := rfl

/-- The existing compiler transfers the *specific* proof-search halting
question to native helix halting with no newly assumed simulation rule. -/
theorem native_halts_iff_accepted_code :
    HelixHalts nativeSearchProblem ↔
      ∃ code, B5ProofCodeChecker.checkCode code = true := by
  have compiled : HelixHalts nativeSearchProblem ↔
      FoundationStoneTest16AH.SourceHalts
        B5ProofSearchCode.proofSearchCode := by
    change FoundationStoneTest16BU.FixedHelixHalts
        (FoundationStoneTest16BS.packedInput
          B5ProofSearchCode.proofSearchCode) ↔
          FoundationStoneTest16AH.SourceHalts
            B5ProofSearchCode.proofSearchCode
    exact (FoundationStoneTest16BU.source_halts_iff_fixed_helix _).symm
  have search : FoundationStoneTest16AH.SourceHalts
      B5ProofSearchCode.proofSearchCode ↔
        ∃ code, B5ProofCodeChecker.checkCode code = true := by
    exact B5ProofSearchCode.search_code_dom_iff_accepted
  exact compiled.trans search

/-- This *discharges* the native proof-search soundness obligation left
conditional in the earlier bridge. The guarantee is about complete native
halting behaviour, not one native instruction per proof-code check. -/
theorem native_proof_search_sound :
    WoodenIdolNativeB5Conditional.NativeProofSearchSound
      nativeSearchProblem.1 nativeSearchProblem.2 := by
  intro fuel halted
  have nativeHalt : HelixHalts nativeSearchProblem := ⟨fuel, halted⟩
  obtain ⟨code, accepted⟩ :=
    native_halts_iff_accepted_code.mp nativeHalt
  exact B5ProofCodeChecker.accepted_implies_provable code accepted

/-- Gödel II rules out the actual compiled search halting on its encoded
input. It places no restriction on unrelated halting programs. -/
theorem native_search_never_halts : ¬ HelixHalts nativeSearchProblem := by
  intro halted
  obtain ⟨code, accepted⟩ := native_halts_iff_accepted_code.mp halted
  have rejected : B5ProofCodeChecker.checkCode code = false :=
    B5ProofCodeChecker.rejects_every_code code
  rw [rejected] at accepted
  cases accepted

/-- The formerly conditional native theorem now applies to the concrete
compiled search instance. -/
theorem earlier_native_contract_is_fulfilled :
    ¬ HelixHalts nativeSearchProblem := by
  exact WoodenIdolNativeB5Conditional.native_search_never_halts
    nativeSearchProblem.1 nativeSearchProblem.2 native_proof_search_sound

/-- A nonhalting native run has a genuine state after every finite fuel,
not a timeout mislabeled as a proof of nonhalting. -/
theorem native_every_finite_window_has_checkpoint (fuel : Nat) :
    ∃ checkpoint,
      hrun nativeSearchProblem.1 fuel
          (helixStart nativeSearchProblem) = some checkpoint := by
  cases h : hrun nativeSearchProblem.1 fuel
      (helixStart nativeSearchProblem) with
  | none =>
      exact False.elim (native_search_never_halts ⟨fuel, h⟩)
  | some checkpoint =>
      exact ⟨checkpoint, rfl⟩

/-- B5's compiled search keeps an honest finite checkpoint while a separate
native computation completes, releases its A-height residue, and opens the
next intake. -/
theorem native_b5_checkpoint_and_b6_b9_b12_transfer (fuel : Nat) :
    (∃ checkpoint,
      hrun nativeSearchProblem.1 fuel
          (helixStart nativeSearchProblem) = some checkpoint) ∧
      HelixHalts (producer, (0, 0)) ∧
      DirectedBreath initialB12 atB12 ∧
      Making atB3 atB6 ∧
      ReleaseBoundary atB6 atB9 ∧
      Reception atB9 atB12 ∧
      outputSeed atB9.chamber = ⟨7, 1, 0⟩ ∧
      nextB3.chamber.core =
        seedStart producer (outputSeed atB9.chamber) :=
  ⟨native_every_finite_window_has_checkpoint fuel,
    producer_helix_halts, producer_directed_breath,
    producer_b6_b9_b12.1,
    producer_b6_b9_b12.2.1,
    producer_b6_b9_b12.2.2.1,
    producer_residue_content.1, producer_result_starts_next_turn.2⟩

/-- A different, halted native carrier passes the *actual encoded input* of
the Gödel search across B9/B12. Its received residue becomes the new
program's B3 core. The carrier's halt and the search's nonhalt belong to
different programs. The native search state need not reveal a proof-code
cursor: 16BU proves an extensional halting equivalence. -/
theorem carrier_releases_godel_input_into_next_b3 :
    let input := FoundationStoneTest16BS.packedInput
      B5ProofSearchCode.proofSearchCode
    DirectedBreath
        (WoodenIdolCrossProgramHandoff.carrierB12Start 7 input)
        (WoodenIdolCrossProgramHandoff.carrierB12Received 7 input) ∧
      (WoodenIdolCrossProgramHandoff.carrierB12Received 7 input).linked =
        some (WoodenIdolCrossProgramHandoff.encodedSeed 7 input) ∧
      DirectedIntake
        (WoodenIdolCrossProgramHandoff.nextB12 7 input
          FoundationStoneTest16BU.fixedZeroRelayProgram)
        (WoodenIdolCrossProgramHandoff.nextB3 7 input
          FoundationStoneTest16BU.fixedZeroRelayProgram) ∧
      (WoodenIdolCrossProgramHandoff.nextB3 7 input
        FoundationStoneTest16BU.fixedZeroRelayProgram).chamber.core =
          helixStart nativeSearchProblem ∧
      (WoodenIdolCrossProgramHandoff.nextB12 7 input
        FoundationStoneTest16BU.fixedZeroRelayProgram).chamber.frame.route =
          (WoodenIdolCrossProgramHandoff.carrierB12Received 7 input).chamber.frame.route ∧
      ¬ HelixHalts nativeSearchProblem := by
  let input := FoundationStoneTest16BS.packedInput
    B5ProofSearchCode.proofSearchCode
  obtain ⟨hbreath, hlinked, hintake, hcore, hroute⟩ :=
    WoodenIdolCrossProgramHandoff.carrier_to_next_intake 7 input
      FoundationStoneTest16BU.fixedZeroRelayProgram
  have hstart :
      (WoodenIdolCrossProgramHandoff.nextB3 7 input
        FoundationStoneTest16BU.fixedZeroRelayProgram).chamber.core =
        helixStart nativeSearchProblem := by
    simpa only [nativeSearchProblem,
      FoundationStoneTest16BU.sourceToHelixProblem,
      FoundationStoneTest16BU.fixedHelixProblem] using hcore
  exact ⟨hbreath, hlinked, hintake, hstart, hroute,
    native_search_never_halts⟩

#print axioms native_halts_iff_accepted_code
#print axioms native_proof_search_sound
#print axioms native_search_never_halts
#print axioms earlier_native_contract_is_fulfilled
#print axioms native_every_finite_window_has_checkpoint
#print axioms native_b5_checkpoint_and_b6_b9_b12_transfer
#print axioms carrier_releases_godel_input_into_next_b3

end WoodenIdolNativeB5FullBridge
