import SFVFSMartiniThreeBThreeC
import WoodenIdolNativeB5FullBridge
import WoodenIdolScheduledHandoff

/-!
Canonical binding to the actual proved compiled IΣ₁ consistency search.
No new axiom and no executable extraction claim.
Requires the pinned B5Foundation Lake package from the 3A audit.
-/
namespace SFVFSCanonicalGodelBinding
open SFVFSMartini
open FoundationStoneTest16AF
open WoodenIdolNativeB5FullBridge
set_option autoImplicit false

noncomputable def godelRun (p : GinTonic3B.Policy) (base : Sphere)
    (xs : List GinTonic3C.Action) : GinTonic3C.System nativeSearchProblem :=
  GinTonic3C.run nativeSearchProblem native_search_never_halts p base
    (GinTonic3C.initial nativeSearchProblem) xs

theorem godel_run_is_safe (p : GinTonic3B.Policy) (base : Sphere)
    (xs : List GinTonic3C.Action) :
    hrun nativeSearchProblem.1 (GinTonic3C.searchCount xs)
      (helixStart nativeSearchProblem) = some (godelRun p base xs).search.core ∧
    hstep nativeSearchProblem.1 (godelRun p base xs).search.core ≠ none ∧
    (godelRun p base xs).finite =
      GinTonic3B.execute p base GinTonic3B.initialSystem (GinTonic3C.finiteActions xs) ∧
    GinTonic3B.Valid p base (godelRun p base xs).finite := by
  refine ⟨GinTonic3C.every_schedule_has_native_checkpoint _ native_search_never_halts p base xs,
    GinTonic3C.every_schedule_search_unfinished _ native_search_never_halts p base xs,
    GinTonic3C.run_finite_projection _ native_search_never_halts p base _ xs,
    GinTonic3C.every_schedule_finite_valid _ native_search_never_halts p base xs⟩

theorem genuine_godel_and_finite_experience (p : GinTonic3B.Policy) (base : Sphere)
    (xs : List GinTonic3B.Action) :
    let s := godelRun p base (GinTonic3C.interleave xs)
    s.finite = GinTonic3B.execute p base GinTonic3B.initialSystem xs ∧
    s.search.fuel = xs.length ∧ hstep nativeSearchProblem.1 s.search.core ≠ none ∧
    GinTonic3B.Valid p base s.finite :=
  GinTonic3C.open_search_and_finite_experience nativeSearchProblem native_search_never_halts p base xs

theorem genuine_godel_B6_impossible :
    ¬ ∃ (fuel : Nat) (core : HState),
      hrun nativeSearchProblem.1 fuel (helixStart nativeSearchProblem) = some core ∧
      hstep nativeSearchProblem.1 core = none :=
  GinTonic3C.search_B6_impossible nativeSearchProblem native_search_never_halts

-- Reuse the already compiled search-specific Making/B6 bridge directly.
theorem genuine_godel_cannot_make_B6
    {start finish : WoodenIdolTuringBridgePhase2B.BreathState nativeSearchProblem.1}
    (hstart : start.chamber.core = helixStart nativeSearchProblem)
    (making : WoodenIdolTuringBridgePhase2B.Making start finish) : False :=
  WoodenIdolScheduledHandoff.search_cannot_make_B6 hstart making

#print axioms godel_run_is_safe
#print axioms genuine_godel_and_finite_experience
#print axioms genuine_godel_B6_impossible
#print axioms genuine_godel_cannot_make_B6
theorem genuine_godel_3d_integrated_certificate :
    let e := GinTonic3D.earlySystem nativeSearchProblem native_search_never_halts
    let l := GinTonic3D.lateSystem nativeSearchProblem native_search_never_halts
    GinTonic3D.earlyMixed.Perm GinTonic3D.lateMixed ∧
    e.finite = GinTonic3B.execute GinTonic3B.programPolicy SFVFSMartini.initial
      GinTonic3B.initialSystem GinTonic3D.early ∧
    l.finite = GinTonic3B.execute GinTonic3B.programPolicy SFVFSMartini.initial
      GinTonic3B.initialSystem GinTonic3D.late ∧
    e.search.fuel = l.search.fuel ∧
    hstep nativeSearchProblem.1 e.search.core ≠ none ∧ hstep nativeSearchProblem.1 l.search.core ≠ none ∧
    GinTonic3B.Valid GinTonic3B.programPolicy SFVFSMartini.initial e.finite ∧
    GinTonic3B.Valid GinTonic3B.programPolicy SFVFSMartini.initial l.finite :=
  GinTonic3D.integrated_certificate nativeSearchProblem native_search_never_halts

#print axioms genuine_godel_3d_integrated_certificate

end SFVFSCanonicalGodelBinding
