import WoodenIdolNativeLaneWitness
import B5ProofCodeChecker

/-!
This is the exact conditional bridge that a native proof-search compiler must
discharge.  The first hypothesis is deliberately explicit: no native program
implementing the IΣ₁ proof-code checker has yet been exhibited here.

The Foundation Gödel-II theorem supplies the contradiction once a *genuine*
native halting trace is shown to entail a derivation of the internal IΣ₁
consistency sentence.  This module neither assumes a program nonhalts nor
uses the B5 theorem to label arbitrary native programs nonhalting.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FoundationStoneTest16AF
open WoodenIdolTuringBridgePhase2B
open WoodenIdolNativeLaneWitness

namespace WoodenIdolNativeB5Conditional

set_option autoImplicit false

/-- Missing compiler/simulation contract: any halt of this chosen native
program on this input must correspond to an actual IΣ₁ proof. -/
def NativeProofSearchSound (p : Program) (input : Nat × Nat) : Prop :=
  ∀ n, hrun p n (helixStart (p, input)) = none →
    𝗜𝚺₁ ⊢ (𝗜𝚺₁).consistent.val

/-- Gödel-II plus a sound native proof-search implementation gives a specific
nonhalting instance of the helix machine.  A concrete implementation must
prove `NativeProofSearchSound` separately. -/
theorem native_search_never_halts (p : Program) (input : Nat × Nat)
    (sound : NativeProofSearchSound p input) :
    ¬ HelixHalts (p, input) := by
  rintro ⟨n, hn⟩
  exact TuringChamberGodelArithmetic.isigma1_consistency_unprovable
    (sound n hn)

/-- One theorem records the actual arithmetic B5 consistency and Gödel-II
facts, every finite window of the coded-proof search, and the completed native
producer's B6→B9→B12 transfer and next intake. The proof search itself has
not been compiled into a native `Program`; that would require a simulation
proof satisfying `NativeProofSearchSound`. -/
theorem arithmetic_search_runs_while_native_producer_releases
    (fuel cursor : Nat) :
    B5ProofCodeChecker.runWindow fuel cursor =
        .running (cursor + fuel) ∧
      HelixHalts (producer, (0, 0)) ∧
      Making atB3 atB6 ∧ ReleaseBoundary atB6 atB9 ∧
      Reception atB9 atB12 ∧
      outputSeed atB9.chamber = ⟨7, 1, 0⟩ ∧
      nextB3.chamber.core = seedStart producer (outputSeed atB9.chamber) ∧
      (𝗜𝚺₁ ⊬ (⊥ : ArithmeticSentence)) ∧
      (𝗜𝚺₁ ⊬ (𝗜𝚺₁).consistent.val) :=
  ⟨B5ProofCodeChecker.every_window_running fuel cursor,
   producer_helix_halts,
   producer_b6_b9_b12.1,
   producer_b6_b9_b12.2.1,
   producer_b6_b9_b12.2.2.1,
   producer_residue_content.1,
   producer_result_starts_next_turn.2,
   TuringChamberGodelArithmetic.isigma1_falsum_unprovable,
   TuringChamberGodelArithmetic.isigma1_consistency_unprovable⟩

#print axioms native_search_never_halts
#print axioms arithmetic_search_runs_while_native_producer_releases

end WoodenIdolNativeB5Conditional
