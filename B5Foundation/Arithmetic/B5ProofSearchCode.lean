import B5ProofCodeChecker
import Mathlib.Computability.RE

/-!
# A partial-recursive code for the IΣ₁ consistency-proof search

Foundation supplies a computable Boolean checker for a coded proof of the
internal IΣ₁ consistency sentence.  Unbounded search for a code accepted by
that checker is partial recursive.  Mathlib's code-existence theorem therefore
supplies one particular `Nat.Partrec.Code` with exactly this halting behaviour.

The selected code is a classical existence witness: this theorem does not print
an instruction table.  Its domain and the checker are related by an actual
halting equivalence, rather than by an assumed soundness contract.
-/

namespace B5ProofSearchCode

set_option autoImplicit false

open B5ProofCodeChecker

/-- The result is the first accepted proof code, if one exists.  The initial
argument is ignored so that Mathlib's unary code evaluator can run it at 0. -/
noncomputable def proofSearch (_input : ℕ) : Part ℕ :=
  Nat.rfind (fun code => Part.some (checkCode code))

theorem proofSearch_partrec : Nat.Partrec proofSearch := by
  have hc : Computable (fun p : ℕ × ℕ => checkCode p.2) :=
    checkCode_computable.comp Computable.snd
  exact Partrec.nat_iff.mp (Partrec.rfind hc.partrec.to₂)

private theorem proofSearch_code_exists :
    ∃ c : Nat.Partrec.Code, Nat.Partrec.Code.eval c = proofSearch :=
  Nat.Partrec.Code.exists_code.mp proofSearch_partrec

/-- A fixed partial-recursive program that searches for an accepted coded
proof.  Choice selects a code proved to exist; it does not extract its digits. -/
noncomputable def proofSearchCode : Nat.Partrec.Code :=
  Classical.choose proofSearch_code_exists

theorem proofSearchCode_spec :
    Nat.Partrec.Code.eval proofSearchCode = proofSearch :=
  Classical.choose_spec proofSearch_code_exists

/-- Exact behaviour of the search, before appealing to Gödel II. -/
theorem proofSearch_dom_iff_accepted :
    (proofSearch 0).Dom ↔ ∃ code, checkCode code = true := by
  change (Nat.rfind (fun code => Part.some (checkCode code))).Dom ↔ _
  constructor
  · intro h
    obtain ⟨code, hc, _⟩ := Nat.rfind_dom.mp h
    exact ⟨code, by simpa using hc⟩
  · rintro ⟨code, hc⟩
    apply Nat.rfind_dom.mpr
    exact ⟨code, by simpa using hc, by simp⟩

/-- The selected code halts at input zero exactly when the checker accepts
some coded proof of the internal consistency sentence. -/
theorem search_code_dom_iff_accepted :
    (Nat.Partrec.Code.eval proofSearchCode 0).Dom ↔
      ∃ code, checkCode code = true := by
  rw [proofSearchCode_spec]
  exact proofSearch_dom_iff_accepted

/-- Gödel II proves that this particular code's search does not halt. -/
theorem no_search_code_halt :
    ¬ (Nat.Partrec.Code.eval proofSearchCode 0).Dom := by
  intro h
  obtain ⟨code, accepted⟩ := search_code_dom_iff_accepted.mp h
  simp [rejects_every_code code] at accepted

#print axioms proofSearch_partrec
#print axioms search_code_dom_iff_accepted
#print axioms no_search_code_halt

end B5ProofSearchCode
