import B5FoundationArithmetic
import Foundation.FirstOrder.Incompleteness.Speedup

/-!
An arithmetic proof-search lane for the internal consistency sentence of IΣ₁.

`ComputablePred` supplies a computable decision procedure for Foundation's
actual coded-proof predicate.  Its witness is selected noncomputably here, so
`#eval checkCode` is not an extraction of a concrete implementation.  The
`checkCode_computable` theorem certifies that the selected Boolean function is
computable.  A native Chamber program still requires a compiler and a
simulation theorem relating its halting trace to this checker.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace B5ProofCodeChecker

set_option autoImplicit false

private noncomputable def conCode : ℕ :=
  ⌜(𝗜𝚺₁).consistent.val⌝

private theorem proofPredicateComputable :
    ComputablePred (fun p : ℕ × ℕ => Proof 𝗜𝚺₁ p.1 p.2) :=
  computablePred_proof

@[instance_reducible] private noncomputable def proofDecidable :
    DecidablePred (fun p : ℕ × ℕ => Proof 𝗜𝚺₁ p.1 p.2) :=
  proofPredicateComputable.choose

/-- The coded-proof test for the actual IΣ₁ consistency sentence. -/
noncomputable def checkCode (code : ℕ) : Bool :=
  @decide (Proof 𝗜𝚺₁ code conCode) (proofDecidable (code, conCode))

/-- The checker is computable, even though this definition chooses the
computability witness abstractly and cannot currently be evaluated by `#eval`. -/
theorem checkCode_computable : Computable checkCode := by
  have hc : Computable (fun p : ℕ × ℕ =>
      @decide (Proof 𝗜𝚺₁ p.1 p.2) (proofDecidable p)) := by
    exact proofPredicateComputable.choose_spec
  exact hc.comp (Computable.id.pair (Computable.const conCode))

/-- Passing the code test gives a derivation, using Foundation's proof coding
and the completeness of its internal provability predicate. -/
theorem accepted_implies_provable (code : ℕ)
    (h : checkCode code = true) :
    𝗜𝚺₁ ⊢ (𝗜𝚺₁).consistent.val := by
  have hp : Proof 𝗜𝚺₁ code conCode := by
    simpa only [checkCode, decide_eq_true_eq] using h
  exact provable_iff_provable.mp ⟨code, hp⟩

/-- Gödel II rules out an accepted code for this specific proof search. -/
theorem rejects_every_code (code : ℕ) : checkCode code = false := by
  cases h : checkCode code with
  | false => rfl
  | true =>
    exact False.elim
      (TuringChamberGodelArithmetic.isigma1_consistency_unprovable
        (accepted_implies_provable code h))

/-- One proof-search step reports `none` only when a coded proof is accepted. -/
noncomputable def searchStep (code : ℕ) : Option ℕ :=
  if checkCode code then none else some (code + 1)

theorem searchStep_progress (code : ℕ) :
    searchStep code = some (code + 1) := by
  simp [searchStep, rejects_every_code]

theorem searchStep_computable : Computable searchStep := by
  exact (Computable.option_some.comp Computable.succ).of_eq
    (fun code => (searchStep_progress code).symm)

inductive SearchState where
  | running (nextCode : ℕ)
  | halted (acceptedCode : ℕ)
  deriving DecidableEq

/-- An operational proof search checks one code per step and records its
next cursor when the allotted finite window ends. -/
noncomputable def runWindow : ℕ → ℕ → SearchState
  | 0, code => .running code
  | fuel + 1, code =>
    if checkCode code then .halted code
    else runWindow fuel (code + 1)

/-- Every finite window of this particular Gödel proof search is still
running, with the exact cursor after that window. -/
theorem every_window_running (fuel start : ℕ) :
    runWindow fuel start = .running (start + fuel) := by
  induction fuel generalizing start with
  | zero => simp [runWindow]
  | succ n ih =>
    simp [runWindow, rejects_every_code start, ih (start + 1), Nat.add_assoc,
      Nat.add_comm, Nat.add_left_comm]

end B5ProofCodeChecker

#print axioms B5ProofCodeChecker.checkCode_computable
#print axioms B5ProofCodeChecker.accepted_implies_provable
#print axioms B5ProofCodeChecker.searchStep_progress
#print axioms B5ProofCodeChecker.searchStep_computable
#print axioms B5ProofCodeChecker.every_window_running
