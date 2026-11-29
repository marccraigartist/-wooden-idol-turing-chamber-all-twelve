import WoodenIdolTuringThreeAxisUnit

/-!
# Local MAX3 seat anchors for the live three-axis unit

This adapter reproduces the four marked seat locations of the MAX3 drawing
on the active unit's X/Y/Z axis and A/X face types. Seat 0 is B1 and seat 11
is B12. B12/B6 lie at the A/X ends of the current main-axis B13 diameter;
B3/B9 lie at the A/X ends of its perpendicular cross-axis B14 diameter.

These are same-site positions and mirror laws. No canonical B predicate, K
quantity, or transport between distinct sphere sites is asserted here.
-/

namespace WoodenIdolTuringThreeAxisAnchors

open WoodenIdolTuringThreeAxisUnit

abbrev Seat := Fin 12

def opposite (n : Seat) : Seat :=
  ⟨(n.val + 6) % 12, Nat.mod_lt _ (by decide)⟩

def nextSeat (n : Seat) : Seat :=
  ⟨(n.val + 1) % 12, Nat.mod_lt _ (by decide)⟩

theorem six_opposite_pairs :
    opposite 0 = 6 ∧ opposite 1 = 7 ∧ opposite 2 = 8 ∧
    opposite 3 = 9 ∧ opposite 4 = 10 ∧ opposite 5 = 11 := by decide

theorem opposite_twice (n : Seat) : opposite (opposite n) = n := by
  apply Fin.ext
  simp only [opposite, Fin.val_mk]
  have hn := n.isLt
  omega

theorem B12_next_is_B1 : nextSeat 11 = 0 := by decide

/-! The same four anchor seats as MAX3, using the active unit's body faces. -/

def anchor (main : Axis) (n : Seat) : Option (Axis × Face) :=
  if n.val = 11 then some (main, .A)           -- B12 / positive B13 pole
  else if n.val = 2 then some (crossAxis main, .A) -- B3 / positive B14 pole
  else if n.val = 5 then some (main, .X)        -- B6 / negative B13 pole
  else if n.val = 8 then some (crossAxis main, .X) -- B9 / negative B14 pole
  else none

theorem four_anchors (main : Axis) :
    anchor main 11 = some (main, .A) ∧
    anchor main 5 = some (main, .X) ∧
    anchor main 2 = some (crossAxis main, .A) ∧
    anchor main 8 = some (crossAxis main, .X) := by
  cases main <;> decide

def anchorPoint (site : Nat) (main : Axis) (n : Seat) : Option Point3 :=
  (anchor main n).map fun (axis, face) => b13Point site axis face

theorem marked_points (site : Nat) (main : Axis) :
    anchorPoint site main 11 = some (b13Point site main .A) ∧
    anchorPoint site main 5 = some (b13Point site main .X) ∧
    anchorPoint site main 2 = some (b14Point site main .A) ∧
    anchorPoint site main 8 = some (b14Point site main .X) := by
  cases main <;> simp [anchorPoint, anchor, b13Point, b14Point, crossAxis]

theorem B14_to_next_B13_same_site (site : Nat) (main : Axis) (face : Face) :
    b14Point site main face = b13Point site (crossAxis main) face :=
  b14_meets_next_b13 site main face

/-- B14 changes the local axis and keeps the A/X face. -/
def routeExterior (exterior : Axis × Face) : Axis × Face :=
  (crossAxis exterior.1, exterior.2)

theorem B14_keeps_face (exterior : Axis × Face) :
    (routeExterior exterior).2 = exterior.2 := rfl

theorem B14_route_has_next_B13_point (site : Nat) (exterior : Axis × Face) :
    b14Point site exterior.1 exterior.2 =
      b13Point site (routeExterior exterior).1 (routeExterior exterior).2 := rfl

/-! Relative integer coordinates for a unit sphere centred at this site.
They do not encode MAX3's physical `Real` site coordinates or contact graph. -/

def dot3 (u v : Point3) : Int :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

def normSq (point : Point3) : Int := dot3 point point

theorem three_axis_basis_orthogonal :
    dot3 (axisPoint .X) (axisPoint .Y) = 0 ∧
    dot3 (axisPoint .Y) (axisPoint .Z) = 0 ∧
    dot3 (axisPoint .Z) (axisPoint .X) = 0 := by decide

theorem all_six_poles_on_local_unit_sphere :
    allPolePoints.length = 6 ∧
      allPolePoints.all (fun point => decide (normSq point = 1)) = true := by decide

theorem every_pole_on_local_unit_sphere (axis : Axis) (face : Face) :
    normSq (polePoint axis face) = 1 := by
  cases axis <;> cases face <;> decide

def mirrorFace : Face → Face
  | .A => .X
  | .X => .A

theorem mirror_twice (face : Face) : mirrorFace (mirrorFace face) = face := by
  cases face <;> rfl

def negatePoint (p : Point3) : Point3 :=
  (-p.1, -p.2.1, -p.2.2)

theorem A_X_opposite_poles (main : Axis) (face : Face) :
    polePoint main (mirrorFace face) = negatePoint (polePoint main face) := by
  cases main <;> cases face <;> rfl

theorem A_X_distinct_poles (main : Axis) :
    b13Point 0 main .A ≠ b13Point 0 main .X := by
  exact opposite_faces main

#print axioms six_opposite_pairs
#print axioms opposite_twice
#print axioms B12_next_is_B1
#print axioms four_anchors
#print axioms marked_points
#print axioms B14_to_next_B13_same_site
#print axioms B14_keeps_face
#print axioms B14_route_has_next_B13_point
#print axioms three_axis_basis_orthogonal
#print axioms all_six_poles_on_local_unit_sphere
#print axioms every_pole_on_local_unit_sphere
#print axioms A_X_opposite_poles

end WoodenIdolTuringThreeAxisAnchors
