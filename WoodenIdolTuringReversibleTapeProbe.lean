import FoundationStoneTest16AF

/-!
A small reversible carrier probe for an active native transition.

An integer-indexed tape has no first cell. A step evaluates a total local
function at the current cell, adds the result to the following cell, and
advances the head. The inverse subtracts that exact contribution. On an
initial tape whose future cells are blank, successive cells hold successive
applications of the local function. This is a design probe, not a canonical
B1–B12 certificate or a serialization of the complete native HState.
-/

namespace WoodenIdolTuringReversibleTapeProbe

def setAt (tape : Int → Int) (index value : Int) : Int → Int :=
  fun j => if j = index then value else tape j

structure State where
  anchor : Nat
  head : Int
  tape : Int → Int

theorem State.ext (s t : State)
    (hanchor : s.anchor = t.anchor) (hhead : s.head = t.head)
    (htape : s.tape = t.tape) : s = t := by
  cases s with
  | mk a h tape =>
    cases t with
    | mk a' h' tape' =>
      cases hanchor
      cases hhead
      cases htape
      rfl

def advance (f : Nat → Int → Int) (s : State) : State :=
  { s with
    head := s.head + 1
    tape := setAt s.tape (s.head + 1)
      (s.tape (s.head + 1) + f s.anchor (s.tape s.head)) }

def retreat (f : Nat → Int → Int) (s : State) : State :=
  { s with
    head := s.head - 1
    tape := setAt s.tape s.head
      (s.tape s.head - f s.anchor (s.tape (s.head - 1))) }

theorem retreat_advance (f : Nat → Int → Int) (s : State) :
    retreat f (advance f s) = s := by
  rcases s with ⟨a, h, t⟩
  apply State.ext
  · rfl
  · simp [advance, retreat]
  · funext j
    by_cases hj : j = h + 1
    · subst j
      simp [advance, retreat, setAt, show h ≠ h + 1 by omega]
    · simp [advance, retreat, setAt, hj, show h ≠ h + 1 by omega]

theorem advance_retreat (f : Nat → Int → Int) (s : State) :
    advance f (retreat f s) = s := by
  rcases s with ⟨a, h, t⟩
  apply State.ext
  · rfl
  · simp [advance, retreat]
  · funext j
    by_cases hj : j = h
    · subst j
      simp [advance, retreat, setAt, show h - 1 ≠ h by omega]
    · simp [advance, retreat, setAt, hj, show h - 1 ≠ h by omega]

theorem advance_injective (f : Nat → Int → Int) :
    Function.Injective (advance f) := by
  intro x y h
  have := congrArg (retreat f) h
  simpa [retreat_advance] using this

theorem anchor_invariant (f : Nat → Int → Int) (P : Nat → Prop) :
    ∀ s, P s.anchor → P (advance f s).anchor := by
  intro s hs
  exact hs

theorem anchor_backward_stable (f : Nat → Int → Int)
    (P : Nat → Prop) :
    ∀ s, P s.anchor → ∃ previous, P previous.anchor ∧
      advance f previous = s := by
  intro s hs
  exact ⟨retreat f s, hs, advance_retreat f s⟩

theorem advance_no_fixed_point (f : Nat → Int → Int) (s : State) :
    advance f s ≠ s := by
  intro h
  have hh := congrArg State.head h
  simp [advance] at hh

def blankTape (initial : Int) (j : Int) : Int :=
  if j = 0 then initial else 0

def initialState (anchor : Nat) (initial : Int) : State :=
  ⟨anchor, 0, blankTape initial⟩

theorem first_cell_computes (f : Nat → Int → Int) (a : Nat) (x : Int) :
    (advance f (initialState a x)).tape 1 = f a x := by
  simp [advance, initialState, setAt, blankTape]

theorem second_cell_computes (f : Nat → Int → Int) (a : Nat) (x : Int) :
    (advance f (advance f (initialState a x))).tape 2 = f a (f a x) := by
  simp [advance, initialState, setAt, blankTape]

/-! ## A concrete native two-counter local function -/

open FoundationStoneTest16AF

def encodeCounter (s : CState) : Int :=
  Int.ofNat (Nat.pair s.pc (Nat.pair s.a s.b))

def decodeCounter (code : Int) : CState :=
  let first := Nat.unpair code.toNat
  let heights := Nat.unpair first.2
  ⟨first.1, heights.1, heights.2⟩

theorem decode_encode_counter (s : CState) :
    decodeCounter (encodeCounter s) = s := by
  rcases s with ⟨pc,a,b⟩
  simp [decodeCounter, encodeCounter, Nat.unpair_pair]

/-- The local function computes a native counter step. At a halt instruction
it returns the previous encoding; this probe does not claim a halt packet. -/
def nativeLocal (p : Program) (code : Int) : Int :=
  match cstep p (decodeCounter code) with
  | some next => encodeCounter next
  | none => code

theorem native_local_step (p : Program) (s next : CState)
    (h : cstep p s = some next) :
    nativeLocal p (encodeCounter s) = encodeCounter next := by
  simp [nativeLocal, decode_encode_counter, h]

theorem first_tape_cell_is_native_step (p : Program) (s next : CState)
    (h : cstep p s = some next) :
    (advance (fun _ => nativeLocal p)
      (initialState 0 (encodeCounter s))).tape 1 = encodeCounter next := by
  rw [first_cell_computes, native_local_step p s next h]

theorem second_tape_cell_is_native_step (p : Program)
    (s middle last : CState)
    (h1 : cstep p s = some middle)
    (h2 : cstep p middle = some last) :
    (advance (fun _ => nativeLocal p)
      (advance (fun _ => nativeLocal p)
        (initialState 0 (encodeCounter s)))).tape 2 = encodeCounter last := by
  rw [second_cell_computes, native_local_step p s middle h1,
    native_local_step p middle last h2]

#print axioms advance_injective
#print axioms anchor_backward_stable
#print axioms first_cell_computes
#print axioms second_cell_computes
#print axioms decode_encode_counter
#print axioms first_tape_cell_is_native_step
#print axioms second_tape_cell_is_native_step

end WoodenIdolTuringReversibleTapeProbe
