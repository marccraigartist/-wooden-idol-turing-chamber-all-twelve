import Mathlib
import FoundationStoneTest16AF
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
namespace SFVFSMartini
inductive Axis where | x | y | z
  deriving DecidableEq, Repr
inductive Body where | A | X
  deriving DecidableEq, Repr
abbrev Lane := Axis × Body
abbrev Seat := Fin 12
def otherBody : Body → Body
  | .A => .X
  | .X => .A
def crossAxis : Axis → Axis
  | .x => .y
  | .y => .z
  | .z => .x
def previousAxis : Axis → Axis
  | .x => .z
  | .y => .x
  | .z => .y
theorem previous_cross (a : Axis) : previousAxis (crossAxis a) = a := by cases a <;> rfl
theorem cross_previous (a : Axis) : crossAxis (previousAxis a) = a := by cases a <;> rfl
def strands : List Lane := [(.x,.A),(.x,.X),(.y,.A),(.y,.X),(.z,.A),(.z,.X)]
theorem exactly_six_strands : strands.length = 6 ∧ strands.Nodup := by decide
structure Receipt where
  epoch : Nat
  sourceAxis : Axis
  targetAxis : Axis
  body : Body
  value : Nat
  deriving DecidableEq, Repr
structure Sphere where
  epoch : Nat
  exterior : Axis → Body → Nat
  externalB13 : Axis → Body → List Nat
  internalB13 : Axis → List (Body × Nat)
  inbox : Axis → Body → Nat
  receipts : Axis → Body → List Receipt
def initial : Sphere where
  epoch := 0
  exterior := fun _ _ => 1
  externalB13 := fun _ _ => []
  internalB13 := fun _ => []
  inbox := fun _ _ => 0
  receipts := fun _ _ => []
def stepAt (s : Sphere) (a : Axis) (b : Body) (seat value : Nat) : Nat :=
  if seat = 2 then value + s.exterior a (otherBody b) + s.inbox a b + 1 else value + 1
def walk (s : Sphere) (a : Axis) (b : Body) : Nat → Nat
  | 0 => s.exterior a b
  | n+1 => stepAt s a b n (walk s a b n)
def B9 (s : Sphere) (a : Axis) (b : Body) := walk s a b 9
def B12 (s : Sphere) (a : Axis) (b : Body) := walk s a b 12
def newReceipt (s : Sphere) (a : Axis) (b : Body) : Receipt :=
  ⟨s.epoch,a,crossAxis a,b,B9 s a b⟩
def advance (s : Sphere) : Sphere where
  epoch := s.epoch + 1
  exterior := fun a b => B12 s a b
  externalB13 := fun a b => s.externalB13 a b ++ [B12 s a b]
  internalB13 := fun a => s.internalB13 a ++ [(.A,B12 s a .A),(.X,B12 s a .X)]
  inbox := fun a b => B9 s (previousAxis a) b
  receipts := fun a b => s.receipts a b ++ [newReceipt s (previousAxis a) b]
theorem B12_to_B1 (s : Sphere) (a : Axis) (b : Body) :
    walk (advance s) a b 0 = B12 s a b := rfl
theorem external_memory (s : Sphere) (a : Axis) (b : Body) :
    (advance s).externalB13 a b = s.externalB13 a b ++ [B12 s a b] := rfl
theorem internal_memory (s : Sphere) (a : Axis) :
    (advance s).internalB13 a = s.internalB13 a ++ [(.A,B12 s a .A),(.X,B12 s a .X)] := rfl
theorem nine_memory_lines (s : Sphere) :
    (∀ a b, (advance s).externalB13 a b = s.externalB13 a b ++ [B12 s a b]) ∧
    (∀ a, (advance s).internalB13 a = s.internalB13 a ++ [(.A,B12 s a .A),(.X,B12 s a .X)]) :=
  ⟨external_memory s,internal_memory s⟩
theorem B14_transfer (s : Sphere) (a : Axis) (b : Body) :
    (advance s).inbox (crossAxis a) b = B9 s a b := by simp [advance,previous_cross]
theorem ghost_retained (s : Sphere) (a : Axis) (b : Body) :
    newReceipt s a b ∈ (advance s).receipts (crossAxis a) b := by simp [advance,previous_cross]
theorem B3_reads_memory (s : Sphere) (a : Axis) (b : Body) :
    walk s a b 3 = walk s a b 2 + s.exterior a (otherBody b) + s.inbox a b + 1 := rfl
theorem ghost_enables_future (s : Sphere) (a : Axis) (b : Body) :
    walk (advance s) (crossAxis a) b 3 =
    walk (advance s) (crossAxis a) b 2 + (advance s).exterior (crossAxis a) (otherBody b) +
    (newReceipt s a b).value + 1 := by
  rw [B3_reads_memory,B14_transfer]
  rfl
def shadow (seat : Seat) : Seat := ⟨(seat.val+1)%12,Nat.mod_lt _ (by decide)⟩
theorem shadow_one_ahead (seat : Seat) (h : seat.val < 11) :
    (shadow seat).val = seat.val + 1 := by
  change (seat.val+1)%12 = seat.val+1
  omega
theorem shadow_B12_to_B1 : shadow (⟨11,by decide⟩ : Seat) = ⟨0,by decide⟩ := by decide
def sphereChain (s : Sphere) : Nat → Sphere
  | 0 => s
  | n+1 => advance (sphereChain s n)
theorem chain_next (s : Sphere) (n : Nat) :
    sphereChain s (n+1) = advance (sphereChain s n) := rfl
theorem modular_ghost_certificate (s : Sphere) :
    ∀ n : Nat, ∀ a : Axis, ∀ b : Body,
      walk (sphereChain s (n+1)) a b 0 = B12 (sphereChain s n) a b ∧
      (sphereChain s (n+1)).externalB13 a b = (sphereChain s n).externalB13 a b ++ [B12 (sphereChain s n) a b] ∧
      (sphereChain s (n+1)).internalB13 a = (sphereChain s n).internalB13 a ++ [(.A,B12 (sphereChain s n) a .A),(.X,B12 (sphereChain s n) a .X)] ∧
      (sphereChain s (n+1)).inbox (crossAxis a) b = B9 (sphereChain s n) a b ∧
      newReceipt (sphereChain s n) a b ∈ (sphereChain s (n+1)).receipts (crossAxis a) b ∧
      walk (sphereChain s (n+1)) (crossAxis a) b 3 =
      walk (sphereChain s (n+1)) (crossAxis a) b 2 +
      (sphereChain s (n+1)).exterior (crossAxis a) (otherBody b) + (newReceipt (sphereChain s n) a b).value + 1 := by
  intro n a b
  rw [chain_next]
  exact ⟨B12_to_B1 _ a b,external_memory _ a b,internal_memory _ a,B14_transfer _ a b,ghost_retained _ a b,ghost_enables_future _ a b⟩

-- MARTINI 2A
structure LocalState where
  cursor : Nat
  value : Nat
  released : Option Nat
  deriving Repr
abbrev AsyncState := Lane → LocalState
def start (s : Sphere) : AsyncState := fun i => ⟨0,s.exterior i.1 i.2,none⟩
def localTick (s : Sphere) (i : Lane) (p : LocalState) : LocalState :=
  if p.cursor < 12 then
    let v := stepAt s i.1 i.2 p.cursor p.value
    ⟨p.cursor+1,v,if p.cursor = 8 then some v else p.released⟩
  else p
def tick (s : Sphere) (q : AsyncState) (i : Lane) : AsyncState :=
  fun j => if j = i then localTick s i (q i) else q j
def run (s : Sphere) (q : AsyncState) : List Lane → AsyncState
  | [] => q
  | i::rest => run s (tick s q i) rest
def LocalValid (s : Sphere) (i : Lane) (p : LocalState) : Prop :=
  p.cursor ≤ 12 ∧ p.value = walk s i.1 i.2 p.cursor ∧
  p.released = (if p.cursor < 9 then none else some (B9 s i.1 i.2))
def Valid (s : Sphere) (q : AsyncState) : Prop := ∀ i, LocalValid s i (q i)
theorem start_valid (s : Sphere) : Valid s (start s) := by
  intro i
  exact ⟨by change 0 ≤ 12; omega,rfl,rfl⟩
theorem local_tick_valid (s : Sphere) (i : Lane) (p : LocalState) (hp : LocalValid s i p) :
    LocalValid s i (localTick s i p) := by
  rcases hp with ⟨hb,hv,hr⟩
  by_cases h : p.cursor < 12
  · have hnext : p.cursor + 1 ≤ 12 := by omega
    have hwalk : stepAt s i.1 i.2 p.cursor p.value = walk s i.1 i.2 (p.cursor+1) := by rw [hv] <;> rfl
    refine ⟨?_,?_,?_⟩
    · simpa only [localTick,if_pos h] using hnext
    · simpa only [localTick,if_pos h] using hwalk
    · by_cases h8 : p.cursor = 8
      · have h9 : ¬ p.cursor+1 < 9 := by omega
        have hv9 : stepAt s i.1 i.2 p.cursor p.value = B9 s i.1 i.2 := by rw [hwalk,h8] <;> rfl
        simp only [localTick,if_pos h,if_pos h8,if_neg h9,hv9]
      · have hsame : (p.cursor+1 < 9) ↔ (p.cursor < 9) := by omega
        simpa only [localTick,if_pos h,if_neg h8,hsame] using hr
  · have unchanged : localTick s i p = p := by simp [localTick,h]
    rw [unchanged]
    exact ⟨hb,hv,hr⟩
theorem tick_valid (s : Sphere) (q : AsyncState) (i : Lane) (h : Valid s q) : Valid s (tick s q i) := by
  intro j
  by_cases e : j = i
  · subst j
    have updated : tick s q i i = localTick s i (q i) := by simp [tick]
    rw [updated]
    exact local_tick_valid s i (q i) (h i)
  · have unchanged : tick s q i j = q j := by simp [tick,e]
    rw [unchanged]
    exact h j
theorem run_valid (s : Sphere) (q : AsyncState) (schedule : List Lane) (h : Valid s q) :
    Valid s (run s q schedule) := by
  induction schedule generalizing q with
  | nil => exact h
  | cons i rest ih => exact ih (tick s q i) (tick_valid s q i h)
theorem every_schedule_valid (s : Sphere) (schedule : List Lane) : Valid s (run s (start s) schedule) :=
  run_valid s (start s) schedule (start_valid s)
theorem tick_other_lane (s : Sphere) (q : AsyncState) (i j : Lane) (h : j ≠ i) : tick s q i j = q j := by simp [tick,h]
theorem distinct_ticks_commute (s : Sphere) (q : AsyncState) (i j : Lane) (h : i ≠ j) :
    tick s (tick s q i) j = tick s (tick s q j) i := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [tick,h]
  · by_cases hj : k = j
    · subst k
      simp [tick,Ne.symm h]
    · simp [tick,hi,hj]
theorem concrete_asymmetry (s : Sphere) :
    (run s (start s) [(.x,.A)] (.x,.A)).cursor = 1 ∧
    (run s (start s) [(.x,.A)] (.y,.X)).cursor = 0 := ⟨rfl,rfl⟩
abbrev CursorState := Lane → Nat
def bump (c : CursorState) (i : Lane) : CursorState :=
  fun j => if j = i then if c j < 12 then c j+1 else c j else c j
def cursorRun (c : CursorState) : List Lane → CursorState
  | [] => c
  | i::rest => cursorRun (bump c i) rest
theorem local_tick_cursor (s : Sphere) (i : Lane) (p : LocalState) :
    (localTick s i p).cursor = (if p.cursor < 12 then p.cursor+1 else p.cursor) := by
  by_cases h : p.cursor < 12
  · simp [localTick,h]
  · simp [localTick,h]
theorem cursor_tick (s : Sphere) (q : AsyncState) (i : Lane) :
    (fun j => (tick s q i j).cursor) = bump (fun j => (q j).cursor) i := by
  funext j
  by_cases e : j = i
  · subst j
    simpa [tick,bump] using local_tick_cursor s i (q i)
  · simp [tick,bump,e]
theorem run_cursor (s : Sphere) (q : AsyncState) (schedule : List Lane) :
    (fun j => (run s q schedule j).cursor) = cursorRun (fun j => (q j).cursor) schedule := by
  induction schedule generalizing q with
  | nil => rfl
  | cons i rest ih =>
    change (fun j => (run s (tick s q i) rest j).cursor) = cursorRun (bump (fun j => (q j).cursor) i) rest
    rw [ih,cursor_tick]
def Full (q : AsyncState) : Prop := ∀ i, (q i).cursor = 12
def serialSchedule : List Lane := strands.flatMap (fun i => List.replicate 12 i)
theorem serial_schedule_finishes (s : Sphere) : Full (run s (start s) serialSchedule) := by
  rintro ⟨a,b⟩
  have hc := congrFun (run_cursor s (start s) serialSchedule) (a,b)
  rw [hc]
  change cursorRun (fun _ => 0) serialSchedule (a,b) = 12
  cases a <;> cases b <;> decide
theorem completed_values (s : Sphere) (q : AsyncState) (valid : Valid s q) (full : Full q) (a : Axis) (b : Body) :
    (q (a,b)).value = B12 s a b ∧ (q (a,b)).released = some (B9 s a b) := by
  have hc := full (a,b)
  have hw := (valid (a,b)).2.1
  have hr := (valid (a,b)).2.2
  rw [hc] at hw hr
  exact ⟨hw,by simpa using hr⟩
def commitFrom (s : Sphere) (values releases : Axis → Body → Nat) : Sphere where
  epoch := s.epoch+1
  exterior := values
  externalB13 := fun a b => s.externalB13 a b ++ [values a b]
  internalB13 := fun a => s.internalB13 a ++ [(.A,values a .A),(.X,values a .X)]
  inbox := fun a b => releases (previousAxis a) b
  receipts := fun a b => s.receipts a b ++ [⟨s.epoch,previousAxis a,crossAxis (previousAxis a),b,releases (previousAxis a) b⟩]
def commit (s : Sphere) (q : AsyncState) (_ : Full q) : Sphere :=
  commitFrom s (fun a b => (q (a,b)).value) (fun a b => (q (a,b)).released.getD 0)
theorem completed_refines_beer (s : Sphere) (q : AsyncState) (valid : Valid s q) (full : Full q) :
    commit s q full = advance s := by
  have hv : (fun a b => (q (a,b)).value) = B12 s := by
    funext a b
    exact (completed_values s q valid full a b).1
  have hr : (fun a b => (q (a,b)).released.getD 0) = B9 s := by
    funext a b
    rw [(completed_values s q valid full a b).2] <;> rfl
  unfold commit
  rw [hv,hr] <;> rfl
theorem scheduled_boundary (s : Sphere) (schedule : List Lane) (full : Full (run s (start s) schedule)) :
    commit s (run s (start s) schedule) full = advance s :=
  completed_refines_beer s _ (every_schedule_valid s schedule) full
theorem scheduled_ghost (s : Sphere) (schedule : List Lane) (full : Full (run s (start s) schedule)) (a : Axis) (b : Body) :
    (run s (start s) schedule (a,b)).released = some (B9 s a b) ∧
    let t := commit s (run s (start s) schedule) full
    newReceipt s a b ∈ t.receipts (crossAxis a) b ∧
    walk t (crossAxis a) b 3 = walk t (crossAxis a) b 2 + t.exterior (crossAxis a) (otherBody b) + (newReceipt s a b).value + 1 := by
  refine ⟨(completed_values s _ (every_schedule_valid s schedule) full a b).2,?_⟩
  dsimp only
  rw [scheduled_boundary s schedule full]
  exact ⟨ghost_retained s a b,ghost_enables_future s a b⟩
#print axioms exactly_six_strands
#print axioms nine_memory_lines
#print axioms shadow_B12_to_B1
#print axioms distinct_ticks_commute
#print axioms concrete_asymmetry
#print axioms run_cursor
#print axioms serial_schedule_finishes
#print axioms scheduled_boundary
#print axioms modular_ghost_certificate
#print axioms completed_refines_beer
#print axioms every_schedule_valid
#print axioms scheduled_ghost
end SFVFSMartini
#eval "BEER AND MARTINI 2A AUDIT COMPLETE"

namespace SFVFSMartini.Martini2B
open SFVFSMartini
set_option autoImplicit false
structure Event where
  axis : Axis
  body : Body
  epoch : Nat
  pos : Nat
  deriving DecidableEq, Repr
abbrev Ledger := Event → Option Nat
def emptyLedger : Ledger := fun _ => none
def referenceValue (s : Sphere) (e : Event) := walk (sphereChain s e.epoch) e.axis e.body e.pos
def Matches (x : Option Nat) (expected : Nat) : Prop := ∀ v, x = some v → v = expected
def Sound (s : Sphere) (d : Ledger) : Prop := ∀ e, Matches (d e) (referenceValue s e)
theorem empty_sound (s : Sphere) : Sound s emptyLedger := by
  intro e v h
  simp [emptyLedger] at h
def ownInput (s : Sphere) (d : Ledger) (a : Axis) (b : Body) : Nat → Option Nat
  | 0 => some (s.exterior a b)
  | n+1 => d ⟨a,b,n,12⟩
theorem ownInput_sound (s : Sphere) (d : Ledger) (h : Sound s d) (a : Axis) (b : Body) (n : Nat) :
    Matches (ownInput s d a b n) ((sphereChain s n).exterior a b) := by
  cases n with
  | zero => intro v hv; exact (Option.some.inj hv).symm
  | succ n => exact h ⟨a,b,n,12⟩
def ghostInput (s : Sphere) (d : Ledger) (a : Axis) (b : Body) : Nat → Option Nat
  | 0 => some (s.inbox a b)
  | n+1 => d ⟨previousAxis a,b,n,9⟩
theorem ghostInput_sound (s : Sphere) (d : Ledger) (h : Sound s d) (a : Axis) (b : Body) (n : Nat) :
    Matches (ghostInput s d a b n) ((sphereChain s n).inbox a b) := by
  cases n with
  | zero => intro v hv; exact (Option.some.inj hv).symm
  | succ n => exact h ⟨previousAxis a,b,n,9⟩
def addOne : Option Nat → Option Nat
  | none => none
  | some v => some (v+1)
def arrivalInputs (x y z : Option Nat) : Option Nat :=
  match x,y,z with
  | some u,some v,some w => some (u+v+w+1)
  | _,_,_ => none
theorem addOne_sound (x : Option Nat) (u : Nat) (hx : Matches x u) : Matches (addOne x) (u+1) := by
  cases x <;> simp_all [Matches,addOne]
theorem arrivalInputs_sound (x y z : Option Nat) (u v w : Nat)
    (hx : Matches x u) (hy : Matches y v) (hz : Matches z w) :
    Matches (arrivalInputs x y z) (u+v+w+1) := by
  cases x <;> cases y <;> cases z <;> simp_all [Matches,arrivalInputs]
def eventValue (s : Sphere) (d : Ledger) (a : Axis) (b : Body) (n : Nat) : Nat → Option Nat
  | 0 => ownInput s d a b n
  | k+1 => if k = 2 then arrivalInputs (d ⟨a,b,n,k⟩) (ownInput s d a (otherBody b) n) (ghostInput s d a b n) else addOne (d ⟨a,b,n,k⟩)
theorem eventValue_sound (s : Sphere) (d : Ledger) (h : Sound s d) (a : Axis) (b : Body) (n k : Nat) :
    Matches (eventValue s d a b n k) (walk (sphereChain s n) a b k) := by
  cases k with
  | zero => exact ownInput_sound s d h a b n
  | succ k =>
    change Matches
      (if k = 2 then arrivalInputs (d ⟨a,b,n,k⟩) (ownInput s d a (otherBody b) n) (ghostInput s d a b n) else addOne (d ⟨a,b,n,k⟩))
      (stepAt (sphereChain s n) a b k (walk (sphereChain s n) a b k))
    by_cases hk : k = 2
    · simp only [stepAt,if_pos hk]
      exact arrivalInputs_sound _ _ _ _ _ _ (h ⟨a,b,n,k⟩) (ownInput_sound s d h a (otherBody b) n) (ghostInput_sound s d h a b n)
    · simp only [stepAt,if_neg hk]
      exact addOne_sound _ _ (h ⟨a,b,n,k⟩)
def tick (s : Sphere) (d : Ledger) (e : Event) : Ledger :=
  if d e = none ∧ e.pos ≤ 12 then
    match eventValue s d e.axis e.body e.epoch e.pos with
    | none => d
    | some v => fun f => if f = e then some v else d f
  else d
theorem tick_sound (s : Sphere) (d : Ledger) (h : Sound s d) (e : Event) : Sound s (tick s d e) := by
  by_cases hr : d e = none ∧ e.pos ≤ 12
  · cases hv : eventValue s d e.axis e.body e.epoch e.pos with
    | none => simpa [tick,hr,hv] using h
    | some v =>
      intro f
      by_cases he : f = e
      · subst f
        have ht : tick s d e e = some v := by simp [tick,hr,hv]
        rw [ht]
        intro w hw
        have heq : v = w := Option.some.inj hw
        rw [← heq]
        exact eventValue_sound s d h e.axis e.body e.epoch e.pos v hv
      · have ht : tick s d e f = d f := by simp [tick,hr,hv,he]
        rw [ht]
        exact h f
  · simpa [tick,hr] using h
theorem tick_preserves_memory (s : Sphere) (d : Ledger) (e f : Event) (v : Nat) (h : d f = some v) :
    tick s d e f = some v := by
  by_cases he : f = e
  · subst f
    simp [tick,h]
  · by_cases hr : d e = none ∧ e.pos ≤ 12
    · cases hv : eventValue s d e.axis e.body e.epoch e.pos <;> simp [tick,hr,hv,he,h]
    · simp [tick,hr,h]
def execute (s : Sphere) (d : Ledger) : List Event → Ledger
  | [] => d
  | e::rest => execute s (tick s d e) rest
theorem execute_sound (s : Sphere) (d : Ledger) (h : Sound s d) (schedule : List Event) : Sound s (execute s d schedule) := by
  induction schedule generalizing d with
  | nil => exact h
  | cons e rest ih => exact ih (tick s d e) (tick_sound s d h e)
theorem every_cross_epoch_schedule_sound (s : Sphere) (schedule : List Event) : Sound s (execute s emptyLedger schedule) :=
  execute_sound s emptyLedger (empty_sound s) schedule
theorem execute_preserves_memory (s : Sphere) (d : Ledger) (schedule : List Event) (f : Event) (v : Nat) (h : d f = some v) :
    execute s d schedule f = some v := by
  induction schedule generalizing d with
  | nil => exact h
  | cons e rest ih => exact ih (tick s d e) (tick_preserves_memory s d e f v h)
theorem B3_waits_without_ghost (s : Sphere) (d : Ledger) (a : Axis) (b : Body) (n : Nat)
    (missing : d ⟨previousAxis a,b,n,9⟩ = none) : eventValue s d a b (n+1) 3 = none := by
  change arrivalInputs (d ⟨a,b,n+1,2⟩) (ownInput s d a (otherBody b) (n+1)) (d ⟨previousAxis a,b,n,9⟩) = none
  rw [missing]
  cases h1 : d ⟨a,b,n+1,2⟩ <;> cases h2 : ownInput s d a (otherBody b) (n+1) <;> rfl
theorem B3_waits_without_peer (s : Sphere) (d : Ledger) (a : Axis) (b : Body) (n : Nat)
    (missing : d ⟨a,otherBody b,n,12⟩ = none) : eventValue s d a b (n+1) 3 = none := by
  change arrivalInputs (d ⟨a,b,n+1,2⟩) (d ⟨a,otherBody b,n,12⟩) (ghostInput s d a b (n+1)) = none
  rw [missing]
  cases h1 : d ⟨a,b,n+1,2⟩ <;> rfl
theorem B3_uses_available_ghost (s : Sphere) (d : Ledger) (a : Axis) (b : Body) (n u v w : Nat)
    (hl : d ⟨a,b,n+1,2⟩ = some u) (hp : d ⟨a,otherBody b,n,12⟩ = some v)
    (hg : d ⟨previousAxis a,b,n,9⟩ = some w) :
    eventValue s d a b (n+1) 3 = some (u+v+w+1) := by
  change arrivalInputs (d ⟨a,b,n+1,2⟩) (d ⟨a,otherBody b,n,12⟩) (d ⟨previousAxis a,b,n,9⟩) = _
  simp [hl,hp,hg,arrivalInputs]
theorem B3_requires_recorded_ghost (s : Sphere) (d : Ledger) (a : Axis) (b : Body) (n v : Nat)
    (h : eventValue s d a b (n+1) 3 = some v) : ∃ g : Nat, d ⟨previousAxis a,b,n,9⟩ = some g := by
  cases hg : d ⟨previousAxis a,b,n,9⟩ with
  | none =>
    have hw := B3_waits_without_ghost s d a b n hg
    rw [hw] at h
    contradiction
  | some g => exact ⟨g,rfl⟩
def ghostReceipt (d : Ledger) (a : Axis) (b : Body) (n : Nat) : Option Receipt :=
  match d ⟨a,b,n,9⟩ with
  | none => none
  | some v => some ⟨n,a,crossAxis a,b,v⟩
theorem ghostReceipt_preserved (s : Sphere) (d : Ledger) (schedule : List Event) (a : Axis) (b : Body) (n v : Nat)
    (released : d ⟨a,b,n,9⟩ = some v) :
    ghostReceipt (execute s d schedule) a b n = ghostReceipt d a b n := by
  unfold ghostReceipt
  rw [execute_preserves_memory s d schedule ⟨a,b,n,9⟩ v released,released]
def externalHistory (d : Ledger) (a : Axis) (b : Body) (count : Nat) :=
  (List.range count).map (fun n => d ⟨a,b,n,12⟩)
def internalHistory (d : Ledger) (a : Axis) (count : Nat) :=
  (List.range count).map (fun n => (d ⟨a,.A,n,12⟩,d ⟨a,.X,n,12⟩))
theorem completed_B13_never_forgotten (s : Sphere) (d : Ledger) (schedule : List Event) (a : Axis) (b : Body) (n v : Nat)
    (h : d ⟨a,b,n,12⟩ = some v) : execute s d schedule ⟨a,b,n,12⟩ = some v :=
  execute_preserves_memory s d schedule ⟨a,b,n,12⟩ v h
def localSuccessor (e : Event) : Event :=
  if e.pos = 12 then ⟨e.axis,e.body,e.epoch+1,0⟩ else ⟨e.axis,e.body,e.epoch,e.pos+1⟩
theorem forward_shadow_crosses_epoch (a : Axis) (b : Body) (n : Nat) :
    localSuccessor ⟨a,b,n,12⟩ = ⟨a,b,n+1,0⟩ := rfl
-- Causal dependency graph
def Present (d : Ledger) (e : Event) : Prop := ∃ v : Nat, d e = some v
def dependencies (e : Event) : List Event :=
  match e.pos with
  | 0 => match e.epoch with
    | 0 => []
    | n+1 => [⟨e.axis,e.body,n,12⟩]
  | k+1 => if k = 2 then
      match e.epoch with
      | 0 => [⟨e.axis,e.body,0,k⟩]
      | n+1 => [⟨e.axis,e.body,n+1,k⟩,⟨e.axis,otherBody e.body,n,12⟩,⟨previousAxis e.axis,e.body,n,9⟩]
    else [⟨e.axis,e.body,e.epoch,k⟩]
def DependenciesReady (d : Ledger) (e : Event) : Prop := ∀ f : Event, f ∈ dependencies e → Present d f
def Enabled (s : Sphere) (d : Ledger) (e : Event) : Prop := ∃ v : Nat, eventValue s d e.axis e.body e.epoch e.pos = some v
theorem addOne_available (x : Option Nat) : (∃ v : Nat, addOne x = some v) ↔ (∃ v : Nat, x = some v) := by
  cases x <;> simp [addOne]
theorem arrival_available (x y z : Option Nat) :
    (∃ v : Nat, arrivalInputs x y z = some v) ↔
    (∃ u : Nat, x = some u) ∧ (∃ v : Nat, y = some v) ∧ (∃ w : Nat, z = some w) := by
  cases x <;> cases y <;> cases z <;> simp [arrivalInputs]
theorem enabled_iff_dependencies (s : Sphere) (d : Ledger) (e : Event) :
    Enabled s d e ↔ DependenciesReady d e := by
  rcases e with ⟨a,b,n,k⟩
  cases k with
  | zero =>
    cases n with
    | zero => simp [Enabled,DependenciesReady,dependencies,eventValue,ownInput]
    | succ n => simp [Enabled,DependenciesReady,dependencies,eventValue,ownInput,Present]
  | succ k =>
    by_cases hk : k = 2
    · subst k
      cases n with
      | zero => simp [Enabled,DependenciesReady,dependencies,eventValue,ownInput,ghostInput,arrival_available,Present]
      | succ n => simp [Enabled,DependenciesReady,dependencies,eventValue,ownInput,ghostInput,arrival_available,Present]
    · simp [Enabled,DependenciesReady,dependencies,eventValue,hk,addOne_available,Present]
def causalRank (e : Event) := 13 * e.epoch + e.pos
theorem admissible_dependencies_precede (e f : Event) (bound : e.pos ≤ 12) (h : f ∈ dependencies e) :
    f.pos ≤ 12 ∧ causalRank f < causalRank e := by
  rcases e with ⟨a,b,n,k⟩
  cases k with
  | zero =>
    cases n with
    | zero => simp [dependencies] at h
    | succ n =>
      have hf : f = ⟨a,b,n,12⟩ := by simpa [dependencies] using h
      subst f
      change 12 ≤ 12 ∧ 13*n+12 < 13*(n+1)+0
      omega
  | succ k =>
    by_cases hk : k = 2
    · subst k
      cases n with
      | zero =>
        have hf : f = ⟨a,b,0,2⟩ := by simpa [dependencies] using h
        subst f
        change 2 ≤ 12 ∧ 13*0+2 < 13*0+3
        omega
      | succ n =>
        have hf : f = ⟨a,b,n+1,2⟩ ∨ f = ⟨a,otherBody b,n,12⟩ ∨ f = ⟨previousAxis a,b,n,9⟩ := by simpa [dependencies] using h
        rcases hf with hf | hf | hf
        · subst f
          change 2 ≤ 12 ∧ 13*(n+1)+2 < 13*(n+1)+3
          omega
        · subst f
          change 12 ≤ 12 ∧ 13*n+12 < 13*(n+1)+3
          omega
        · subst f
          change 9 ≤ 12 ∧ 13*n+9 < 13*(n+1)+3
          omega
    · have hf : f = ⟨a,b,n,k⟩ := by simpa [dependencies,hk] using h
      subst f
      change k+1 ≤ 12 at bound
      change k ≤ 12 ∧ 13*n+k < 13*n+(k+1)
      omega
def Causal (d : Ledger) : Prop := ∀ e : Event, Present d e → e.pos ≤ 12 ∧ DependenciesReady d e
theorem empty_causal : Causal emptyLedger := by
  intro e h
  rcases h with ⟨v,hv⟩
  simp [emptyLedger] at hv
theorem tick_preserves_presence (s : Sphere) (d : Ledger) (e f : Event) (h : Present d f) : Present (tick s d e) f := by
  rcases h with ⟨v,hv⟩
  exact ⟨v,tick_preserves_memory s d e f v hv⟩
theorem tick_only_changes_selected (s : Sphere) (d : Ledger) (e f : Event) (h : f ≠ e) : tick s d e f = d f := by
  by_cases hr : d e = none ∧ e.pos ≤ 12
  · cases hv : eventValue s d e.axis e.body e.epoch e.pos <;> simp [tick,hr,hv,h]
  · simp [tick,hr]
theorem tick_causal (s : Sphere) (d : Ledger) (h : Causal d) (e : Event) : Causal (tick s d e) := by
  intro f hf
  by_cases old : Present d f
  · obtain ⟨hb,hd⟩ := h f old
    refine ⟨hb,?_⟩
    intro g hg
    exact tick_preserves_presence s d e g (hd g hg)
  · have he : f = e := by
      by_contra hne
      have ht := tick_only_changes_selected s d e f hne
      apply old
      rcases hf with ⟨v,hv⟩
      exact ⟨v,ht.symm.trans hv⟩
    subst f
    have hn : d e = none := by
      cases hd : d e with
      | none => rfl
      | some v => exact False.elim (old ⟨v,hd⟩)
    have hb : e.pos ≤ 12 := by
      by_contra hbound
      rcases hf with ⟨v,hv⟩
      simp [tick,hn,hbound] at hv
    have henabled : Enabled s d e := by
      cases hv : eventValue s d e.axis e.body e.epoch e.pos with
      | none =>
        rcases hf with ⟨v,hf⟩
        simp [tick,hn,hb,hv] at hf
      | some v => exact ⟨v,hv⟩
    refine ⟨hb,?_⟩
    intro g hg
    exact tick_preserves_presence s d e g ((enabled_iff_dependencies s d e).1 henabled g hg)
theorem execute_causal (s : Sphere) (d : Ledger) (schedule : List Event) (h : Causal d) :
    Causal (execute s d schedule) := by
  induction schedule generalizing d with
  | nil => exact h
  | cons e rest ih => exact ih (tick s d e) (tick_causal s d h e)
theorem every_schedule_causal (s : Sphere) (schedule : List Event) : Causal (execute s emptyLedger schedule) :=
  execute_causal s emptyLedger schedule empty_causal
theorem recorded_B3_has_earlier_B9 (s : Sphere) (schedule : List Event) (a : Axis) (b : Body) (n : Nat)
    (h : Present (execute s emptyLedger schedule) ⟨a,b,n+1,3⟩) :
    Present (execute s emptyLedger schedule) ⟨previousAxis a,b,n,9⟩ := by
  have hd := (every_schedule_causal s schedule ⟨a,b,n+1,3⟩ h).2
  apply hd
  simp [dependencies]
theorem execute_append (s : Sphere) (d : Ledger) (xs ys : List Event) :
    execute s d (xs++ys) = execute s (execute s d xs) ys := by
  induction xs generalizing d with
  | nil => rfl
  | cons e rest ih => exact ih (tick s d e)
theorem execute_preserves_presence (s : Sphere) (d : Ledger) (schedule : List Event) (e : Event) (h : Present d e) :
    Present (execute s d schedule) e := by
  rcases h with ⟨v,hv⟩
  exact ⟨v,execute_preserves_memory s d schedule e v hv⟩
theorem tick_finishes_enabled (s : Sphere) (d : Ledger) (e : Event) (hb : e.pos ≤ 12) (h : Enabled s d e) :
    Present (tick s d e) e := by
  cases hd : d e with
  | some v => exact tick_preserves_presence s d e e ⟨v,hd⟩
  | none =>
    rcases h with ⟨v,hv⟩
    refine ⟨v,?_⟩
    simp [tick,hd,hb,hv]
def Reachable (s : Sphere) (e : Event) : Prop := ∀ d : Ledger, ∃ schedule : List Event, Present (execute s d schedule) e
theorem reach_finite_list (s : Sphere) (events : List Event) (h : ∀ e : Event, e ∈ events → Reachable s e) (d : Ledger) :
    ∃ schedule : List Event, ∀ e : Event, e ∈ events → Present (execute s d schedule) e := by
  induction events generalizing d with
  | nil =>
    refine ⟨[],?_⟩
    intro e he
    simp at he
  | cons e rest ih =>
    obtain ⟨first,hfirst⟩ := h e (by simp) d
    have hrest : ∀ f : Event, f ∈ rest → Reachable s f := by
      intro f hf
      exact h f (by simp [hf])
    obtain ⟨later,hlater⟩ := ih hrest (execute s d first)
    refine ⟨first++later,?_⟩
    intro f hf
    rw [execute_append]
    simp only [List.mem_cons] at hf
    rcases hf with he | hr
    · subst f
      exact execute_preserves_presence s (execute s d first) later e hfirst
    · exact hlater f hr
theorem reachable_from_dependencies (s : Sphere) (e : Event) (hb : e.pos ≤ 12)
    (h : ∀ f : Event, f ∈ dependencies e → Reachable s f) : Reachable s e := by
  intro d
  obtain ⟨schedule,hs⟩ := reach_finite_list s (dependencies e) h d
  have hready : DependenciesReady (execute s d schedule) e := hs
  have henabled := (enabled_iff_dependencies s (execute s d schedule) e).2 hready
  refine ⟨schedule++[e],?_⟩
  rw [execute_append]
  change Present (tick s (execute s d schedule) e) e
  exact tick_finishes_enabled s (execute s d schedule) e hb henabled
theorem all_finite_events_reachable (s : Sphere) (r : Nat) :
    ∀ e : Event, causalRank e = r → e.pos ≤ 12 → Reachable s e := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro e hr hb
    apply reachable_from_dependencies s e hb
    intro f hf
    obtain ⟨fb,fr⟩ := admissible_dependencies_precede e f hb hf
    have hlt : causalRank f < r := by omega
    exact ih (causalRank f) hlt f rfl fb
theorem arbitrary_epoch_reachable (s : Sphere) (a : Axis) (b : Body) (n : Nat) :
    ∃ schedule : List Event, Present (execute s emptyLedger schedule) ⟨a,b,n,12⟩ := by
  let e : Event := ⟨a,b,n,12⟩
  have hb : e.pos ≤ 12 := by change 12 ≤ 12; omega
  have h : Reachable s e := all_finite_events_reachable s (causalRank e) e rfl hb
  exact h emptyLedger
theorem arbitrary_epoch_earned (s : Sphere) (a : Axis) (b : Body) (n : Nat) :
    ∃ schedule : List Event, execute s emptyLedger schedule ⟨a,b,n,12⟩ = some (B12 (sphereChain s n) a b) := by
  obtain ⟨schedule,v,hv⟩ := arbitrary_epoch_reachable s a b n
  have he := every_cross_epoch_schedule_sound s schedule ⟨a,b,n,12⟩ v hv
  refine ⟨schedule,?_⟩
  rw [hv]
  exact congrArg some he
def trace (s : Sphere) (schedule : Nat → Event) : Nat → Ledger
  | 0 => emptyLedger
  | t+1 => tick s (trace s schedule t) (schedule t)
theorem trace_preserves_presence (s : Sphere) (schedule : Nat → Event) (e : Event) (t k : Nat)
    (h : Present (trace s schedule t) e) : Present (trace s schedule (t+k)) e := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    change Present (tick s (trace s schedule (t+k)) (schedule (t+k))) e
    exact tick_preserves_presence s (trace s schedule (t+k)) (schedule (t+k)) e ih
def EventuallyPresent (s : Sphere) (schedule : Nat → Event) (e : Event) : Prop := ∃ t : Nat, Present (trace s schedule t) e
def Fair (s : Sphere) (schedule : Nat → Event) : Prop :=
  ∀ (t : Nat) (e : Event), e.pos ≤ 12 → Enabled s (trace s schedule t) e →
    ∃ u : Nat, t ≤ u ∧ Present (trace s schedule u) e
theorem finite_events_coexist (s : Sphere) (schedule : Nat → Event) (events : List Event)
    (h : ∀ e : Event, e ∈ events → EventuallyPresent s schedule e) :
    ∃ t : Nat, ∀ e : Event, e ∈ events → Present (trace s schedule t) e := by
  induction events with
  | nil =>
    refine ⟨0,?_⟩
    intro e he
    simp at he
  | cons e rest ih =>
    obtain ⟨t,ht⟩ := h e (by simp)
    have hr : ∀ f : Event, f ∈ rest → EventuallyPresent s schedule f := by
      intro f hf
      exact h f (by simp [hf])
    obtain ⟨u,hu⟩ := ih hr
    refine ⟨max t u,?_⟩
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with he | hf
    · subst f
      have hle : t ≤ max t u := Nat.le_max_left t u
      have hp := trace_preserves_presence s schedule e t (max t u-t) ht
      have heq : t+(max t u-t) = max t u := by omega
      simpa [heq] using hp
    · have hle : u ≤ max t u := Nat.le_max_right t u
      have hp := trace_preserves_presence s schedule f u (max t u-u) (hu f hf)
      have heq : u+(max t u-u) = max t u := by omega
      simpa [heq] using hp
theorem fair_progress_from_dependencies (s : Sphere) (schedule : Nat → Event) (fair : Fair s schedule) (e : Event)
    (hb : e.pos ≤ 12) (h : ∀ f : Event, f ∈ dependencies e → EventuallyPresent s schedule f) :
    EventuallyPresent s schedule e := by
  obtain ⟨t,ht⟩ := finite_events_coexist s schedule (dependencies e) h
  have ready : DependenciesReady (trace s schedule t) e := ht
  have enabled := (enabled_iff_dependencies s (trace s schedule t) e).2 ready
  obtain ⟨u,_,hu⟩ := fair t e hb enabled
  exact ⟨u,hu⟩
theorem fair_all_finite_events_progress (s : Sphere) (schedule : Nat → Event) (fair : Fair s schedule) (r : Nat) :
    ∀ e : Event, causalRank e = r → e.pos ≤ 12 → EventuallyPresent s schedule e := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro e hr hb
    apply fair_progress_from_dependencies s schedule fair e hb
    intro f hf
    obtain ⟨fb,fr⟩ := admissible_dependencies_precede e f hb hf
    have hlt : causalRank f < r := by omega
    exact ih (causalRank f) hlt f rfl fb
theorem fair_arbitrary_epoch_progress (s : Sphere) (schedule : Nat → Event) (fair : Fair s schedule) (a : Axis) (b : Body) (n : Nat) :
    EventuallyPresent s schedule ⟨a,b,n,12⟩ := by
  let e : Event := ⟨a,b,n,12⟩
  have hb : e.pos ≤ 12 := by change 12 ≤ 12; omega
  exact fair_all_finite_events_progress s schedule fair (causalRank e) e rfl hb
def RepeatedAttempts (schedule : Nat → Event) : Prop :=
  ∀ (t : Nat) (e : Event), e.pos ≤ 12 → ∃ u : Nat, t ≤ u ∧ schedule u = e
theorem repeated_attempts_are_fair (s : Sphere) (schedule : Nat → Event) (h : RepeatedAttempts schedule) : Fair s schedule := by
  intro t e hb henabled
  obtain ⟨u,htu,hu⟩ := h t e hb
  have hready := (enabled_iff_dependencies s (trace s schedule t) e).1 henabled
  have hreadyU : DependenciesReady (trace s schedule u) e := by
    intro f hf
    have hp := trace_preserves_presence s schedule f t (u-t) (hready f hf)
    have heq : t+(u-t) = u := by omega
    simpa [heq] using hp
  have henabledU := (enabled_iff_dependencies s (trace s schedule u) e).2 hreadyU
  have hp := tick_finishes_enabled s (trace s schedule u) e hb henabledU
  refine ⟨u+1,by omega,?_⟩
  change Present (tick s (trace s schedule u) (schedule u)) e
  rw [hu]
  exact hp
theorem repeated_attempts_progress (s : Sphere) (schedule : Nat → Event) (h : RepeatedAttempts schedule) (a : Axis) (b : Body) (n : Nat) :
    EventuallyPresent s schedule ⟨a,b,n,12⟩ :=
  fair_arbitrary_epoch_progress s schedule (repeated_attempts_are_fair s schedule h) a b n
theorem martini_2b_certificate (s : Sphere) (schedule : List Event) :
    Sound s (execute s emptyLedger schedule) ∧ Causal (execute s emptyLedger schedule) :=
  ⟨every_cross_epoch_schedule_sound s schedule,every_schedule_causal s schedule⟩
theorem martini_2b_progress_certificate (s : Sphere) (a : Axis) (b : Body) (n : Nat) :
    ∃ schedule : List Event, execute s emptyLedger schedule ⟨a,b,n,12⟩ = some (B12 (sphereChain s n) a b) :=
  arbitrary_epoch_earned s a b n

-- IMPORTANT: general formal audit comes BEFORE numerical demonstrations.
#print axioms tick_sound
#print axioms every_cross_epoch_schedule_sound
#print axioms execute_preserves_memory
#print axioms B3_waits_without_ghost
#print axioms B3_waits_without_peer
#print axioms B3_uses_available_ghost
#print axioms B3_requires_recorded_ghost
#print axioms ghostReceipt_preserved
#print axioms completed_B13_never_forgotten
#print axioms forward_shadow_crosses_epoch
#print axioms enabled_iff_dependencies
#print axioms admissible_dependencies_precede
#print axioms every_schedule_causal
#print axioms recorded_B3_has_earlier_B9
#print axioms all_finite_events_reachable
#print axioms arbitrary_epoch_earned
#print axioms martini_2b_certificate
#print axioms martini_2b_progress_certificate
#print axioms fair_arbitrary_epoch_progress
#print axioms repeated_attempts_progress
#eval "MARTINI 2B GENERAL AUDIT COMPLETE"


def laneSchedule (a : Axis) (b : Body) (n count : Nat) : List Event :=
  (List.range count).map (fun k => ⟨a,b,n,k⟩)
end SFVFSMartini.Martini2B

namespace SFVFSMartini.Martini2C
open SFVFSMartini
open SFVFSMartini.Martini2B (Event laneSchedule)
set_option autoImplicit false
set_option maxHeartbeats 8000000

/- MARTINI 2C: fixed policy, variable encounter availability.
For a positive epoch, prefer the immediately preceding crossed-axis B9.
If absent, use the B9 two epochs back (if any).
No receipt is invented, and a committed choice never changes. -/

structure Entry where
  value : Nat
  ghost : Option Receipt
  deriving DecidableEq, Repr

abbrev Store := List (Event × Entry)

def read : Store → Event → Option Entry
  | [], _ => none
  | (e,v)::rest, f => if f = e then some v else read rest f

def valueAt (d : Store) (e : Event) : Option Nat :=
  (read d e).map Entry.value

def seed (s : Sphere) (d : Store) (a : Axis) (b : Body) : Nat → Option Nat
  | 0 => some (s.exterior a b)
  | n+1 => valueAt d ⟨a,b,n,12⟩

def candidate (d : Store) (a : Axis) (b : Body) (n : Nat) : Option Receipt :=
  (valueAt d ⟨previousAxis a,b,n,9⟩).map
    (fun v => ⟨n,previousAxis a,a,b,v⟩)

def chooseGhost (d : Store) (a : Axis) (b : Body) : Nat → Option Receipt
  | 0 => none
  | 1 => candidate d a b 0
  | n+2 => match candidate d a b (n+1) with
    | some r => some r
    | none => candidate d a b n

def ValidGhost (d : Store) (a : Axis) (b : Body) (n : Nat) (r : Receipt) : Prop :=
  r.sourceAxis = previousAxis a ∧ r.targetAxis = a ∧ r.body = b ∧
  (r.epoch+1 = n ∨ r.epoch+2 = n) ∧
  valueAt d ⟨r.sourceAxis,r.body,r.epoch,9⟩ = some r.value

theorem candidate_valid (d : Store) (a : Axis) (b : Body) (n m : Nat) (r : Receipt)
    (h : candidate d a b n = some r)
    (hw : n+1 = m ∨ n+2 = m) : ValidGhost d a b m r := by
  unfold candidate at h
  cases hv : valueAt d ⟨previousAxis a,b,n,9⟩ with
  | none => simp [hv] at h
  | some v =>
    simp only [hv,Option.map_some,Option.some.injEq] at h
    subst r
    exact ⟨rfl,rfl,rfl,hw,hv⟩

theorem chosen_ghost_valid (d : Store) (a : Axis) (b : Body) (n : Nat) (r : Receipt)
    (h : chooseGhost d a b n = some r) : ValidGhost d a b n r := by
  cases n with
  | zero => simp [chooseGhost] at h
  | succ n =>
    cases n with
    | zero => exact candidate_valid d a b 0 1 r h (Or.inl rfl)
    | succ n =>
      cases hc : candidate d a b (n+1) with
      | none =>
        have hh : candidate d a b n = some r := by simpa [chooseGhost,hc] using h
        exact candidate_valid d a b n (n+2) r hh (Or.inr rfl)
      | some q =>
        have he : q = r := by simpa [chooseGhost,hc] using h
        exact candidate_valid d a b (n+1) (n+2) r (hc.trans (congrArg some he)) (Or.inl rfl)

def ordinary (x : Option Nat) : Option Entry :=
  x.map (fun v => ⟨v+1,none⟩)

def arrival (x y : Option Nat) (g : Option Receipt) : Option Entry :=
  match x,y,g with
  | some u,some v,some r => some ⟨u+v+r.value+1,some r⟩
  | _,_,_ => none

def initialArrival (s : Sphere) (a : Axis) (b : Body) (x : Option Nat) : Option Entry :=
  x.map (fun u => ⟨u+s.exterior a (otherBody b)+s.inbox a b+1,none⟩)

def evaluate (s : Sphere) (d : Store) (e : Event) : Option Entry :=
  match e.pos with
  | 0 => (seed s d e.axis e.body e.epoch).map (fun v => ⟨v,none⟩)
  | k+1 =>
    if k = 2 then
      match e.epoch with
      | 0 => initialArrival s e.axis e.body (valueAt d ⟨e.axis,e.body,0,k⟩)
      | n+1 => arrival (valueAt d ⟨e.axis,e.body,n+1,k⟩)
          (seed s d e.axis (otherBody e.body) (n+1))
          (chooseGhost d e.axis e.body (n+1))
    else ordinary (valueAt d ⟨e.axis,e.body,e.epoch,k⟩)

-- This law remembers the receipt actually chosen at execution time,
-- not the potentially newer receipt available at a later observation.
def Law (s : Sphere) (d : Store) (e : Event) (out : Entry) : Prop :=
  match e.pos with
  | 0 => ∃ v, seed s d e.axis e.body e.epoch = some v ∧ out = ⟨v,none⟩
  | k+1 =>
    if k = 2 then
      match e.epoch with
      | 0 => ∃ u, valueAt d ⟨e.axis,e.body,0,k⟩ = some u ∧
          out = ⟨u+s.exterior e.axis (otherBody e.body)+s.inbox e.axis e.body+1,none⟩
      | n+1 => ∃ u v r, valueAt d ⟨e.axis,e.body,n+1,k⟩ = some u ∧
          seed s d e.axis (otherBody e.body) (n+1) = some v ∧
          ValidGhost d e.axis e.body (n+1) r ∧ out = ⟨u+v+r.value+1,some r⟩
    else ∃ u, valueAt d ⟨e.axis,e.body,e.epoch,k⟩ = some u ∧ out = ⟨u+1,none⟩

theorem evaluate_law (s : Sphere) (d : Store) (e : Event) (out : Entry)
    (h : evaluate s d e = some out) : Law s d e out := by
  rcases e with ⟨a,b,n,k⟩
  cases k with
  | zero =>
    cases hv : seed s d a b n with
    | none => simp [evaluate,hv] at h
    | some v =>
      have he : (⟨v,none⟩ : Entry) = out := by simpa [evaluate,hv] using h
      exact ⟨v,hv,he.symm⟩
  | succ k =>
    by_cases hk : k = 2
    · subst k
      cases n with
      | zero =>
        cases hu : valueAt d ⟨a,b,0,2⟩ with
        | none => simp [evaluate,initialArrival,hu] at h
        | some u =>
          have he : (⟨u+s.exterior a (otherBody b)+s.inbox a b+1,none⟩ : Entry) = out := by
            simpa [evaluate,initialArrival,hu] using h
          exact ⟨u,hu,he.symm⟩
      | succ n =>
        cases hu : valueAt d ⟨a,b,n+1,2⟩ with
        | none => simp [evaluate,arrival,hu] at h
        | some u =>
          cases hv : seed s d a (otherBody b) (n+1) with
          | none => simp [evaluate,arrival,hu,hv] at h
          | some v =>
            cases hg : chooseGhost d a b (n+1) with
            | none => simp [evaluate,arrival,hu,hv,hg] at h
            | some r =>
              have he : (⟨u+v+r.value+1,some r⟩ : Entry) = out := by
                simpa [evaluate,arrival,hu,hv,hg] using h
              exact ⟨u,v,r,hu,hv,chosen_ghost_valid d a b (n+1) r hg,he.symm⟩
    · cases hu : valueAt d ⟨a,b,n,k⟩ with
      | none => simp [evaluate,ordinary,hk,hu] at h
      | some u =>
        have he : (⟨u+1,none⟩ : Entry) = out := by simpa [evaluate,ordinary,hk,hu] using h
        simpa [Law,hk] using (show ∃ u, valueAt d ⟨a,b,n,k⟩ = some u ∧ out = ⟨u+1,none⟩ from ⟨u,hu,he.symm⟩)

def tick (s : Sphere) (d : Store) (e : Event) : Store :=
  if read d e = none ∧ e.pos ≤ 12 then
    match evaluate s d e with
    | none => d
    | some out => (e,out)::d
  else d

def Preserves (d d' : Store) : Prop :=
  ∀ e out, read d e = some out → read d' e = some out

theorem tick_preserves (s : Sphere) (d : Store) (e : Event) : Preserves d (tick s d e) := by
  intro f v h
  by_cases hf : f = e
  · subst f
    simp [tick,h]
  · by_cases hg : read d e = none ∧ e.pos ≤ 12
    · cases hv : evaluate s d e <;> simp [tick,hg,hv,read,hf,h]
    · simp [tick,hg,h]

theorem preserves_value (d d' : Store) (h : Preserves d d') (e : Event) (v : Nat)
    (hv : valueAt d e = some v) : valueAt d' e = some v := by
  unfold valueAt at *
  cases hr : read d e with
  | none => simp [hr] at hv
  | some r =>
    rw [h e r hr]
    simpa [hr] using hv

theorem preserves_seed (s : Sphere) (d d' : Store) (h : Preserves d d') (a : Axis) (b : Body) (n v : Nat)
    (hv : seed s d a b n = some v) : seed s d' a b n = some v := by
  cases n with
  | zero => exact hv
  | succ n => exact preserves_value d d' h ⟨a,b,n,12⟩ v hv

theorem preserves_ghost (d d' : Store) (h : Preserves d d') (a : Axis) (b : Body) (n : Nat) (r : Receipt)
    (hv : ValidGhost d a b n r) : ValidGhost d' a b n r := by
  rcases hv with ⟨ha,ht,hb,hn,hv⟩
  exact ⟨ha,ht,hb,hn,preserves_value d d' h _ _ hv⟩

theorem law_preserved (s : Sphere) (d d' : Store) (h : Preserves d d') (e : Event) (out : Entry)
    (hl : Law s d e out) : Law s d' e out := by
  rcases e with ⟨a,b,n,k⟩
  cases k with
  | zero =>
    obtain ⟨v,hv,he⟩ := hl
    exact ⟨v,preserves_seed s d d' h a b n v hv,he⟩
  | succ k =>
    by_cases hk : k = 2
    · subst k
      cases n with
      | zero =>
        obtain ⟨v,hv,he⟩ := hl
        exact ⟨v,preserves_value d d' h _ _ hv,he⟩
      | succ n =>
        obtain ⟨u,v,r,hu,hv,hg,he⟩ := hl
        exact ⟨u,v,r,preserves_value d d' h _ _ hu,preserves_seed s d d' h a (otherBody b) (n+1) v hv,
          preserves_ghost d d' h a b (n+1) r hg,he⟩
    · simp only [Law,if_neg hk] at hl ⊢
      obtain ⟨v,hv,he⟩ := hl
      exact ⟨v,preserves_value d d' h _ _ hv,he⟩

def Valid (s : Sphere) (d : Store) : Prop :=
  ∀ e out, read d e = some out → e.pos ≤ 12 ∧ Law s d e out

theorem empty_valid (s : Sphere) : Valid s [] := by
  intro e out h
  simp [read] at h

theorem tick_valid (s : Sphere) (d : Store) (e : Event) (h : Valid s d) : Valid s (tick s d e) := by
  intro f out hf
  by_cases old : read d f = some out
  · exact ⟨(h f out old).1,law_preserved s d _ (tick_preserves s d e) f out (h f out old).2⟩
  · by_cases hg : read d e = none ∧ e.pos ≤ 12
    · cases hv : evaluate s d e with
      | none => exact False.elim (old (by simpa [tick,hg,hv] using hf))
      | some v =>
        by_cases he : f = e
        · subst f
          have heq : v = out := by simpa [tick,hg,hv,read] using hf
          subst out
          exact ⟨hg.2,law_preserved s d _ (tick_preserves s d e) e v (evaluate_law s d e v hv)⟩
        · exact False.elim (old (by simpa [tick,hg,hv,read,he] using hf))
    · exact False.elim (old (by simpa [tick,hg] using hf))

def execute (s : Sphere) (d : Store) : List Event → Store
  | [] => d
  | e::rest => execute s (tick s d e) rest

theorem execute_valid (s : Sphere) (d : Store) (schedule : List Event) (h : Valid s d) :
    Valid s (execute s d schedule) := by
  induction schedule generalizing d with
  | nil => exact h
  | cons e rest ih => exact ih (tick s d e) (tick_valid s d e h)

theorem every_schedule_valid (s : Sphere) (schedule : List Event) : Valid s (execute s [] schedule) :=
  execute_valid s [] schedule (empty_valid s)

theorem execute_preserves (s : Sphere) (d : Store) (schedule : List Event) : Preserves d (execute s d schedule) := by
  induction schedule generalizing d with
  | nil => intro e out h; exact h
  | cons e rest ih =>
    intro f out h
    exact ih (tick s d e) f out (tick_preserves s d e f out h)

theorem B12_B1_preserved (s : Sphere) (schedule : List Event) (a : Axis) (b : Body) (n : Nat) (out : Entry)
    (h : read (execute s [] schedule) ⟨a,b,n+1,0⟩ = some out) :
    valueAt (execute s [] schedule) ⟨a,b,n,12⟩ = some out.value := by
  obtain ⟨v,hv,he⟩ := (every_schedule_valid s schedule _ _ h).2
  subst out
  exact hv

theorem B13_preserved (s : Sphere) (d : Store) (schedule : List Event) (a : Axis) (b : Body) (n : Nat) (out : Entry)
    (h : read d ⟨a,b,n,12⟩ = some out) :
    read (execute s d schedule) ⟨a,b,n,12⟩ = some out :=
  execute_preserves s d schedule _ _ h

theorem B3_provenance (s : Sphere) (schedule : List Event) (a : Axis) (b : Body) (n : Nat) (out : Entry)
    (h : read (execute s [] schedule) ⟨a,b,n+1,3⟩ = some out) :
    ∃ r : Receipt, out.ghost = some r ∧ ValidGhost (execute s [] schedule) a b (n+1) r := by
  obtain ⟨u,v,r,hu,hv,hg,he⟩ := (every_schedule_valid s schedule _ _ h).2
  subst out
  exact ⟨r,rfl,hg⟩

-- The receipt is in the PRE-state when the arrival is evaluated.
theorem B3_uses_prior_record (s : Sphere) (d : Store) (a : Axis) (b : Body) (n : Nat) (out : Entry)
    (h : evaluate s d ⟨a,b,n+1,3⟩ = some out) :
    ∃ r : Receipt, out.ghost = some r ∧ ValidGhost d a b (n+1) r := by
  obtain ⟨u,v,r,hu,hv,hg,he⟩ := evaluate_law s d ⟨a,b,n+1,3⟩ out h
  subst out
  exact ⟨r,rfl,hg⟩

-- Same fixed policy always prefers the newer available ghost.
theorem recent_ghost_priority (d : Store) (a : Axis) (b : Body) (n : Nat) (r : Receipt)
    (h : candidate d a b (n+1) = some r) :
    chooseGhost d a b (n+2) = some r := by simp [chooseGhost,h]
theorem older_ghost_fallback (d : Store) (a : Axis) (b : Body) (n : Nat)
    (h : candidate d a b (n+1) = none) :
    chooseGhost d a b (n+2) = candidate d a b n := by simp [chooseGhost,h]

#print axioms every_schedule_valid
#print axioms execute_preserves
#print axioms B12_B1_preserved
#print axioms B13_preserved
#print axioms B3_provenance
#print axioms B3_uses_prior_record
#print axioms recent_ghost_priority
#print axioms older_ghost_fallback
#eval "MARTINI 2C STRUCTURAL AUDIT COMPLETE"

-- Same initial data, same event multiset, same fixed selection policy.
-- Only the ordering of Z-A's epoch-one B9 and X-A's epoch-two B3 differs.
def commonSchedule : List Event :=
  laneSchedule .x .A 0 13 ++ laneSchedule .x .X 0 13 ++
  laneSchedule .z .A 0 13 ++ laneSchedule .z .X 0 13 ++
  laneSchedule .y .A 0 10 ++
  laneSchedule .x .A 1 13 ++ laneSchedule .x .X 1 13

def donorSchedule : List Event := laneSchedule .z .A 1 10
def receiverSchedule : List Event := laneSchedule .x .A 2 13 ++ laneSchedule .x .A 3 1

def earlySchedule : List Event := commonSchedule ++ donorSchedule ++ receiverSchedule
def lateSchedule : List Event := commonSchedule ++ receiverSchedule ++ donorSchedule

def earlyStore : Store := execute initial [] earlySchedule
def lateStore : Store := execute initial [] lateSchedule

#eval read earlyStore ⟨.x,.A,2,3⟩
#eval read lateStore ⟨.x,.A,2,3⟩
#eval read earlyStore ⟨.z,.A,1,9⟩
#eval read lateStore ⟨.z,.A,1,9⟩
#eval valueAt earlyStore ⟨.x,.A,2,12⟩
#eval valueAt lateStore ⟨.x,.A,2,12⟩
#eval valueAt earlyStore ⟨.x,.A,3,0⟩
#eval valueAt lateStore ⟨.x,.A,3,0⟩




-- Progress: the original immediately preceding 2B dependencies are
-- sufficient for 2C, even though 2C may also accept an older ghost.
def Present (d : Store) (e : Event) : Prop := ∃ v : Nat, valueAt d e = some v
def Ready (d : Store) (e : Event) : Prop :=
  ∀ f : Event, f ∈ SFVFSMartini.Martini2B.dependencies e → Present d f
def Enabled (s : Sphere) (d : Store) (e : Event) : Prop := ∃ out : Entry, evaluate s d e = some out

theorem immediate_ghost_available (d : Store) (a : Axis) (b : Body) (n : Nat) (r : Receipt)
    (h : candidate d a b n = some r) : chooseGhost d a b (n+1) = some r := by
  cases n with
  | zero => exact h
  | succ n => exact recent_ghost_priority d a b n r h

theorem ready_enabled (s : Sphere) (d : Store) (e : Event) (h : Ready d e) : Enabled s d e := by
  rcases e with ⟨a,b,n,k⟩
  cases k with
  | zero =>
    cases n with
    | zero => exact ⟨⟨s.exterior a b,none⟩,rfl⟩
    | succ n =>
      obtain ⟨v,hv⟩ := h ⟨a,b,n,12⟩ (by simp [SFVFSMartini.Martini2B.dependencies])
      exact ⟨⟨v,none⟩,by simp [evaluate,seed,hv]⟩
  | succ k =>
    by_cases hk : k = 2
    · subst k
      cases n with
      | zero =>
        obtain ⟨u,hu⟩ := h ⟨a,b,0,2⟩ (by simp [SFVFSMartini.Martini2B.dependencies])
        exact ⟨⟨u+s.exterior a (otherBody b)+s.inbox a b+1,none⟩,by simp [evaluate,initialArrival,hu]⟩
      | succ n =>
        obtain ⟨u,hu⟩ := h ⟨a,b,n+1,2⟩ (by simp [SFVFSMartini.Martini2B.dependencies])
        obtain ⟨v,hv⟩ := h ⟨a,otherBody b,n,12⟩ (by simp [SFVFSMartini.Martini2B.dependencies])
        obtain ⟨w,hw⟩ := h ⟨previousAxis a,b,n,9⟩ (by simp [SFVFSMartini.Martini2B.dependencies])
        let r : Receipt := ⟨n,previousAxis a,a,b,w⟩
        have hc : candidate d a b n = some r := by simp [candidate,hw,r]
        have hg := immediate_ghost_available d a b n r hc
        exact ⟨⟨u+v+r.value+1,some r⟩,by simp [evaluate,arrival,seed,hu,hv,hg]⟩
    · obtain ⟨u,hu⟩ := h ⟨a,b,n,k⟩ (by simp [SFVFSMartini.Martini2B.dependencies,hk])
      exact ⟨⟨u+1,none⟩,by simp [evaluate,ordinary,hk,hu]⟩

theorem execute_append (s : Sphere) (d : Store) (xs ys : List Event) :
    execute s d (xs++ys) = execute s (execute s d xs) ys := by
  induction xs generalizing d with
  | nil => rfl
  | cons e rest ih => exact ih (tick s d e)

theorem tick_finishes_enabled (s : Sphere) (d : Store) (e : Event)
    (hb : e.pos ≤ 12) (h : Enabled s d e) : Present (tick s d e) e := by
  cases hd : read d e with
  | some r =>
    exact ⟨r.value,preserves_value d _ (tick_preserves s d e) e r.value (by simp [valueAt,hd])⟩
  | none =>
    obtain ⟨out,ho⟩ := h
    exact ⟨out.value,by simp [valueAt,tick,hd,hb,ho,read]⟩

def Reachable (s : Sphere) (e : Event) : Prop :=
  ∀ d : Store, ∃ schedule : List Event, Present (execute s d schedule) e

theorem reach_list (s : Sphere) (events : List Event)
    (h : ∀ e : Event, e ∈ events → Reachable s e) (d : Store) :
    ∃ schedule : List Event, ∀ e : Event, e ∈ events → Present (execute s d schedule) e := by
  induction events generalizing d with
  | nil =>
    refine ⟨[],?_⟩
    intro e he
    simp at he
  | cons e rest ih =>
    obtain ⟨first,v,hv⟩ := h e (by simp) d
    have hr : ∀ f : Event, f ∈ rest → Reachable s f := by
      intro f hf
      exact h f (by simp [hf])
    obtain ⟨later,hl⟩ := ih hr (execute s d first)
    refine ⟨first++later,?_⟩
    intro f hf
    rw [execute_append]
    simp only [List.mem_cons] at hf
    rcases hf with he | he
    · subst f
      exact ⟨v,preserves_value _ _ (execute_preserves s (execute s d first) later) e v hv⟩
    · exact hl f he

theorem reachable_from_dependencies (s : Sphere) (e : Event) (hb : e.pos ≤ 12)
    (h : ∀ f : Event, f ∈ SFVFSMartini.Martini2B.dependencies e → Reachable s f) :
    Reachable s e := by
  intro d
  obtain ⟨schedule,hs⟩ := reach_list s (SFVFSMartini.Martini2B.dependencies e) h d
  have he := ready_enabled s (execute s d schedule) e hs
  refine ⟨schedule++[e],?_⟩
  rw [execute_append]
  change Present (tick s (execute s d schedule) e) e
  exact tick_finishes_enabled s (execute s d schedule) e hb he

open SFVFSMartini.Martini2B (causalRank admissible_dependencies_precede)

theorem all_finite_events_reachable (s : Sphere) (r : Nat) :
    ∀ e : Event, causalRank e = r → e.pos ≤ 12 → Reachable s e := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro e hr hb
    apply reachable_from_dependencies s e hb
    intro f hf
    obtain ⟨fb,fr⟩ := admissible_dependencies_precede e f hb hf
    have hlt : causalRank f < r := by omega
    exact ih (causalRank f) hlt f rfl fb

theorem every_finite_generation_reachable (s : Sphere) (a : Axis) (b : Body) (n : Nat) :
    ∃ schedule : List Event, Present (execute s [] schedule) ⟨a,b,n,12⟩ := by
  let e : Event := ⟨a,b,n,12⟩
  have hb : e.pos ≤ 12 := by change 12 ≤ 12; omega
  exact all_finite_events_reachable s (causalRank e) e rfl hb []

#print axioms every_finite_generation_reachable

-- Same multiset of attempted events, not merely same schedule length.
theorem schedules_are_permutations : earlySchedule.Perm lateSchedule := by
  have h : (donorSchedule ++ receiverSchedule).Perm (receiverSchedule ++ donorSchedule) := List.perm_append_comm
  simpa [earlySchedule,lateSchedule,List.append_assoc] using (List.Perm.append_left commonSchedule h)
#print axioms schedules_are_permutations


end SFVFSMartini.Martini2C

/-!
# THE TURING CHAMBER — TEST 16AF: THE EFFECTIVE HELIX DOOR

Lean 4.35.0-rc2 / Mathlib.

Test 16AC proved that forgetting the clock faces commutes with every relay run.
Test 16AE then required more: the translation used in an undecidability argument
must itself be computable.  This file supplies that missing certificate for the
relay-to-helix half of the chamber.

To prevent computability being hidden inside a custom encoding, instructions use
only Mathlib `Primcodable` components:

    Unit ⊕ ((Bool × Nat) ⊕ (Bool × Nat × Nat)).

These are respectively HALT, INC, and DEC/zero-branch.  `false` is body A and
`true` is body B.  A problem instance is a program plus two initial heights.

Lean certifies:

1. forgetting clocks commutes with one step and every finite run;
2. counter halting and helix halting agree on every encoded instance;
3. the identity translation between those two questions is computable;
4. hence relay halting is computably many-one reducible to helix halting;
5. any noncomputability theorem for relay halting transfers to the helix;
6. red control: twelve climbs return the clock to B12 but not the helix height.

No universality theorem is claimed here.  This closes the EFFECTIVE BACK DOOR.
The remaining front door is the computable partial-recursive/Turing-to-MM2
compiler isolated by 16AE, followed by the effective certification of 16AB.
-/



namespace SFVFSMartini.GinTonic3B
open SFVFSMartini
open SFVFSMartini.Martini2B (Event laneSchedule)
open FoundationStoneTest16AF (Program HState hrun hstep helixStart inc halt)
set_option autoImplicit false
set_option maxHeartbeats 8000000

abbrev Store := Martini2C.Store
abbrev Entry := Martini2C.Entry
abbrev Policy := Axis → SFVFSMartini.Body → Program
def B5key (e : Event) : Event := ⟨e.axis,e.body,e.epoch,5⟩
def B6key (e : Event) : Event := ⟨e.axis,e.body,e.epoch,6⟩

-- A job is a native computational witness, not a stored completion flag.
structure Job where
  program : Program
  input : Nat
  fuel : Nat
  core : HState
  earned : hrun program fuel (helixStart (program,(input,0))) = some core

def startJob (p : Program) (v : Nat) : Job :=
  ⟨p,v,0,helixStart (p,(v,0)),rfl⟩

theorem hrun_succ (p : Program) (n : Nat) (start : HState) :
    hrun p (n+1) start = (hrun p n start).bind (hstep p) := by
  induction n generalizing start with
  | zero => cases h : hstep p start <;> simp [hrun,h]
  | succ n ih =>
    cases h : hstep p start with
    | none => simp [hrun,h]
    | some next => simpa [hrun,h] using ih next

def advanceJob (j : Job) : Job :=
  match h : hstep j.program j.core with
  | none => j
  | some next =>
    ⟨j.program,j.input,j.fuel+1,next,by rw [hrun_succ,j.earned]; exact h⟩

theorem advanceJob_step (j : Job) (next : HState)
    (h : hstep j.program j.core = some next) :
    (advanceJob j).core = next ∧ (advanceJob j).fuel = j.fuel+1 := by
  unfold advanceJob
  split <;> simp_all

theorem halted_job_stays (j : Job) (h : hstep j.program j.core = none) :
    advanceJob j = j := by
  unfold advanceJob
  split <;> simp_all

abbrev Jobs := Event → Option Job
structure System where
  store : Store
  jobs : Jobs
def initialSystem : System := ⟨[],fun _ => none⟩

-- Work is independently attempted at the lane/epoch B5 job.
def work (p : Policy) (s : System) (e : Event) : System :=
  let k := B5key e
  let next := match s.jobs k with
    | some j => some (advanceJob j)
    | none => (Martini2C.valueAt s.store k).map (startJob (p e.axis e.body))
  ⟨s.store,fun f => if f = k then next else s.jobs f⟩

theorem work_preserves_store (p : Policy) (s : System) (e : Event) :
    (work p s e).store = s.store := rfl

theorem work_other_job (p : Policy) (s : System) (e f : Event)
    (h : f ≠ B5key e) : (work p s e).jobs f = s.jobs f := by simp [work,h]

-- B6 uses the actual A-height of a halted native core.
-- A B5 value and exact program binding are required, and B6 is write-once.
def completion (p : Policy) (s : System) (e : Event) : Option Entry :=
  match s.jobs (B5key e) with
  | none => none
  | some j =>
    if j.program = p e.axis e.body ∧
       Martini2C.valueAt s.store (B5key e) = some j.input ∧
       hstep j.program j.core = none then
      some ⟨j.core.bodyA.height,none⟩
    else none

def commitB6 (p : Policy) (s : System) (e : Event) : Store :=
  if Martini2C.read s.store e = none then
    match completion p s e with
    | none => s.store
    | some out => (e,out)::s.store
  else s.store

def eventTick (p : Policy) (base : Sphere) (s : System) (e : Event) : System :=
  if e.pos = 6 then ⟨commitB6 p s e,s.jobs⟩
  else ⟨Martini2C.tick base s.store e,s.jobs⟩

theorem events_preserve_jobs (p : Policy) (base : Sphere) (s : System) (e : Event) :
    (eventTick p base s e).jobs = s.jobs := by
  by_cases h : e.pos = 6 <;> simp [eventTick,h]

theorem no_job_no_completion (p : Policy) (s : System) (e : Event)
    (h : s.jobs (B5key e) = none) : completion p s e = none := by
  simp [completion,h]

theorem running_job_no_completion (p : Policy) (s : System) (e : Event)
    (j : Job) (h : s.jobs (B5key e) = some j)
    (running : hstep j.program j.core ≠ none) :
    completion p s e = none := by simp [completion,h,running]

-- The witness remains meaningful even after other events run.
def Earned (p : Policy) (d : Store) (e : Event) (out : Entry) : Prop :=
  ∃ (input fuel : Nat) (core : HState),
    Martini2C.valueAt d (B5key e) = some input ∧
    hrun (p e.axis e.body) fuel (helixStart (p e.axis e.body,(input,0))) = some core ∧
    hstep (p e.axis e.body) core = none ∧
    out = ⟨core.bodyA.height,none⟩

theorem completion_earned (p : Policy) (s : System) (e : Event) (out : Entry)
    (h : completion p s e = some out) : Earned p s.store e out := by
  unfold completion at h
  cases hj : s.jobs (B5key e) with
  | none => simp [hj] at h
  | some j =>
    by_cases good : j.program = p e.axis e.body ∧
       Martini2C.valueAt s.store (B5key e) = some j.input ∧ hstep j.program j.core = none
    · have he : (⟨j.core.bodyA.height,none⟩ : Entry) = out := by
        simp only [hj,if_pos good,Option.some.injEq] at h
        exact h
      refine ⟨j.input,j.fuel,j.core,good.2.1,?_,?_,he.symm⟩
      · rw [← good.1]
        exact j.earned
      · rw [← good.1]
        exact good.2.2
    · simp [hj,good] at h

theorem commit_preserves (p : Policy) (s : System) (e : Event) :
    Martini2C.Preserves s.store (commitB6 p s e) := by
  intro f out hf
  by_cases he : f = e
  · subst f
    simp [commitB6,hf]
  · cases h : Martini2C.read s.store e with
    | none => cases hc : completion p s e <;> simp [commitB6,h,hc,Martini2C.read,he,hf]
    | some v => simp [commitB6,h,hf]

theorem event_preserves (p : Policy) (base : Sphere) (s : System) (e : Event) :
    Martini2C.Preserves s.store (eventTick p base s e).store := by
  by_cases h : e.pos = 6
  · simpa [eventTick,h] using commit_preserves p s e
  · simpa [eventTick,h] using Martini2C.tick_preserves base s.store e

theorem earned_preserved (p : Policy) (d d' : Store) (h : Martini2C.Preserves d d')
    (e : Event) (out : Entry) (he : Earned p d e out) : Earned p d' e out := by
  obtain ⟨v,n,c,hv,hr,hh,ho⟩ := he
  exact ⟨v,n,c,Martini2C.preserves_value d d' h _ _ hv,hr,hh,ho⟩

-- All positions other than B6 retain exactly Martini 2C's causal laws.
def Valid (p : Policy) (base : Sphere) (s : System) : Prop :=
  ∀ e out, Martini2C.read s.store e = some out →
    e.pos ≤ 12 ∧ (if e.pos = 6 then Earned p s.store e out else Martini2C.Law base s.store e out)

theorem initial_valid (p : Policy) (base : Sphere) : Valid p base initialSystem := by
  intro e out h
  simp [initialSystem,Martini2C.read] at h

theorem event_valid (p : Policy) (base : Sphere) (s : System) (e : Event)
    (valid : Valid p base s) : Valid p base (eventTick p base s e) := by
  intro f out hf
  have hp := event_preserves p base s e
  by_cases old : Martini2C.read s.store f = some out
  · obtain ⟨hb,hl⟩ := valid f out old
    refine ⟨hb,?_⟩
    by_cases h6 : f.pos = 6
    · simp only [if_pos h6] at hl ⊢
      exact earned_preserved p s.store _ hp f out hl
    · simp only [if_neg h6] at hl ⊢
      exact Martini2C.law_preserved base s.store _ hp f out hl
  · by_cases h6 : e.pos = 6
    · have hh : Martini2C.read (commitB6 p s e) f = some out := by simpa [eventTick,h6] using hf
      cases h : Martini2C.read s.store e with
      | some v => exact False.elim (old (by simpa [commitB6,h] using hh))
      | none =>
        cases hc : completion p s e with
        | none => exact False.elim (old (by simpa [commitB6,h,hc] using hh))
        | some v =>
          by_cases he : f = e
          · subst f
            have hv : v = out := by simpa [commitB6,h,hc,Martini2C.read] using hh
            subst out
            refine ⟨by omega,?_⟩
            simp only [if_pos h6]
            exact earned_preserved p s.store _ hp e v (completion_earned p s e v hc)
          · exact False.elim (old (by simpa [commitB6,h,hc,Martini2C.read,he] using hh))
    · have hh : Martini2C.read (Martini2C.tick base s.store e) f = some out := by simpa [eventTick,h6] using hf
      by_cases hg : Martini2C.read s.store e = none ∧ e.pos ≤ 12
      · cases hv : Martini2C.evaluate base s.store e with
        | none => exact False.elim (old (by simpa [Martini2C.tick,hg,hv] using hh))
        | some v =>
          by_cases he : f = e
          · subst f
            have heq : v = out := by simpa [Martini2C.tick,hg,hv,Martini2C.read] using hh
            subst out
            refine ⟨hg.2,?_⟩
            simp only [if_neg h6]
            exact Martini2C.law_preserved base s.store _ hp e v (Martini2C.evaluate_law base s.store e v hv)
          · exact False.elim (old (by simpa [Martini2C.tick,hg,hv,Martini2C.read,he] using hh))
      · exact False.elim (old (by simpa [Martini2C.tick,hg] using hh))

inductive Action where
  | event (e : Event)
  | compute (e : Event)

def act (p : Policy) (base : Sphere) (s : System) : Action → System
  | .event e => eventTick p base s e
  | .compute e => work p s e

def execute (p : Policy) (base : Sphere) (s : System) : List Action → System
  | [] => s
  | a::rest => execute p base (act p base s a) rest

theorem act_valid (p : Policy) (base : Sphere) (s : System) (a : Action)
    (h : Valid p base s) : Valid p base (act p base s a) := by
  cases a with
  | event e => exact event_valid p base s e h
  | compute e => exact h

theorem execute_valid (p : Policy) (base : Sphere) (s : System) (xs : List Action)
    (h : Valid p base s) : Valid p base (execute p base s xs) := by
  induction xs generalizing s with
  | nil => exact h
  | cons a rest ih => exact ih (act p base s a) (act_valid p base s a h)

theorem every_schedule_valid (p : Policy) (base : Sphere) (xs : List Action) :
    Valid p base (execute p base initialSystem xs) :=
  execute_valid p base initialSystem xs (initial_valid p base)

theorem every_recorded_B6_earned (p : Policy) (base : Sphere) (xs : List Action)
    (a : Axis) (b : SFVFSMartini.Body) (n : Nat) (out : Entry)
    (h : Martini2C.read (execute p base initialSystem xs).store ⟨a,b,n,6⟩ = some out) :
    Earned p (execute p base initialSystem xs).store ⟨a,b,n,6⟩ out := by
  exact (every_schedule_valid p base xs _ _ h).2

theorem every_recorded_B9_uses_predecessor (p : Policy) (base : Sphere) (xs : List Action)
    (a : Axis) (b : SFVFSMartini.Body) (n : Nat) (out : Entry)
    (h : Martini2C.read (execute p base initialSystem xs).store ⟨a,b,n,9⟩ = some out) :
    ∃ v, Martini2C.valueAt (execute p base initialSystem xs).store ⟨a,b,n,8⟩ = some v ∧ out = ⟨v+1,none⟩ :=
  (every_schedule_valid p base xs _ _ h).2

theorem B12_enters_B1 (p : Policy) (base : Sphere) (xs : List Action)
    (a : Axis) (b : SFVFSMartini.Body) (n : Nat) (out : Entry)
    (h : Martini2C.read (execute p base initialSystem xs).store ⟨a,b,n+1,0⟩ = some out) :
    Martini2C.valueAt (execute p base initialSystem xs).store ⟨a,b,n,12⟩ = some out.value := by
  obtain ⟨v,hv,he⟩ := (every_schedule_valid p base xs _ _ h).2
  subst out
  exact hv

theorem execute_preserves (p : Policy) (base : Sphere) (s : System) (xs : List Action) :
    Martini2C.Preserves s.store (execute p base s xs).store := by
  induction xs generalizing s with
  | nil => intro e out h; exact h
  | cons a rest ih =>
    intro e out h
    cases a with
    | event f => exact ih (eventTick p base s f) e out (event_preserves p base s f e out h)
    | compute f => exact ih (work p s f) e out h

theorem B3_provenance (p : Policy) (base : Sphere) (xs : List Action)
    (a : Axis) (b : SFVFSMartini.Body) (n : Nat) (out : Entry)
    (h : Martini2C.read (execute p base initialSystem xs).store ⟨a,b,n+1,3⟩ = some out) :
    ∃ r : Receipt, out.ghost = some r ∧
      Martini2C.ValidGhost (execute p base initialSystem xs).store a b (n+1) r := by
  obtain ⟨u,v,r,hu,hv,hg,he⟩ := (every_schedule_valid p base xs _ _ h).2
  subst out
  exact ⟨r,rfl,hg⟩

theorem value_has_record (d : Store) (e : Event) (v : Nat)
    (h : Martini2C.valueAt d e = some v) :
    ∃ out : Entry, Martini2C.read d e = some out ∧ out.value = v := by
  unfold Martini2C.valueAt at h
  cases hr : Martini2C.read d e with
  | none => simp [hr] at h
  | some out => exact ⟨out,rfl,by simpa [hr] using h⟩

theorem ordinary_predecessor (p : Policy) (base : Sphere) (s : System)
    (h : Valid p base s) (a : Axis) (b : SFVFSMartini.Body) (n k v : Nat)
    (hk : k ≠ 2) (h6 : k+1 ≠ 6)
    (hv : Martini2C.valueAt s.store ⟨a,b,n,k+1⟩ = some v) :
    ∃ u : Nat, Martini2C.valueAt s.store ⟨a,b,n,k⟩ = some u ∧ v = u+1 := by
  obtain ⟨out,hr,he⟩ := value_has_record s.store _ v hv
  have hl := (h ⟨a,b,n,k+1⟩ out hr).2
  change (if k+1 = 6 then Earned p s.store ⟨a,b,n,k+1⟩ out
    else Martini2C.Law base s.store ⟨a,b,n,k+1⟩ out) at hl
  rw [if_neg h6] at hl
  have hh : ∃ u, Martini2C.valueAt s.store ⟨a,b,n,k⟩ = some u ∧ out = ⟨u+1,none⟩ := by
    simpa [Martini2C.Law,hk] using hl
  obtain ⟨u,hu,ho⟩ := hh
  exact ⟨u,hu,by rw [← he,ho]⟩

theorem B9_has_earned_B6 (p : Policy) (base : Sphere) (xs : List Action)
    (a : Axis) (b : SFVFSMartini.Body) (n v : Nat)
    (h : Martini2C.valueAt (execute p base initialSystem xs).store ⟨a,b,n,9⟩ = some v) :
    ∃ out : Entry, Martini2C.read (execute p base initialSystem xs).store ⟨a,b,n,6⟩ = some out ∧
      Earned p (execute p base initialSystem xs).store ⟨a,b,n,6⟩ out ∧ v = out.value+3 := by
  let s := execute p base initialSystem xs
  have hs : Valid p base s := every_schedule_valid p base xs
  obtain ⟨v8,h8,e8⟩ := ordinary_predecessor p base s hs a b n 8 v (by decide) (by decide) h
  obtain ⟨v7,h7,e7⟩ := ordinary_predecessor p base s hs a b n 7 v8 (by decide) (by decide) h8
  obtain ⟨v6,h6,e6⟩ := ordinary_predecessor p base s hs a b n 6 v7 (by decide) (by decide) h7
  obtain ⟨out,hr,he⟩ := value_has_record s.store ⟨a,b,n,6⟩ v6 h6
  refine ⟨out,hr,(hs ⟨a,b,n,6⟩ out hr).2,?_⟩
  omega

#print axioms execute_preserves
#print axioms B3_provenance
#print axioms B9_has_earned_B6

#print axioms advanceJob_step
#print axioms work_other_job
#print axioms running_job_no_completion
#print axioms every_schedule_valid
#print axioms every_recorded_B6_earned
#print axioms B12_enters_B1

-- Nontrivial finite producer and independently running climber.
def finiteProducer : Program := [inc false 1,inc false 2,halt]
def programPolicy : Policy :=
  fun a b => if a = .y ∧ b = .X then [inc false 0] else finiteProducer
def events (a : Axis) (b : SFVFSMartini.Body) (n count : Nat) : List Action :=
  (laneSchedule a b n count).map Action.event
def comp (a : Axis) (b : SFVFSMartini.Body) (n count : Nat) : List Action :=
  List.replicate count (.compute ⟨a,b,n,5⟩)
def experiment : List Action :=
  events .y .X 0 6 ++ comp .y .X 0 3 ++ [.event ⟨.y,.X,0,6⟩] ++
  events .x .A 0 6 ++ comp .x .A 0 3 ++
  (List.range 7).map (fun k => .event ⟨.x,.A,0,k+6⟩) ++
  [.event ⟨.x,.A,1,0⟩]
def result : System := execute programPolicy initial initialSystem experiment
#eval Martini2C.valueAt result.store ⟨.y,.X,0,5⟩
#eval Martini2C.valueAt result.store ⟨.y,.X,0,6⟩
#eval (result.jobs ⟨.y,.X,0,5⟩).map (fun j => (j.fuel,j.core.bodyA.height))
#eval Martini2C.valueAt result.store ⟨.x,.A,0,5⟩
#eval Martini2C.valueAt result.store ⟨.x,.A,0,6⟩
#eval Martini2C.valueAt result.store ⟨.x,.A,0,9⟩
#eval Martini2C.valueAt result.store ⟨.x,.A,0,12⟩
#eval Martini2C.valueAt result.store ⟨.x,.A,1,0⟩
#eval "GIN AND TONIC 3B AUDIT COMPLETE"
end SFVFSMartini.GinTonic3B

namespace SFVFSMartini.GinTonic3C
open FoundationStoneTest16AF (Problem HState HelixHalts hstep hrun helixStart)
open SFVFSMartini.GinTonic3B (Policy)
set_option autoImplicit false
set_option maxHeartbeats 8000000

-- The specific nonhalting theorem is an explicit argument, not an axiom.
structure Search (q : Problem) where
  fuel : Nat
  core : HState
  exact_run : hrun q.1 fuel (helixStart q) = some core

def startSearch (q : Problem) : Search q := ⟨0,helixStart q,rfl⟩

theorem search_cannot_halt (q : Problem) (nh : ¬ HelixHalts q) (s : Search q) :
    hstep q.1 s.core ≠ none := by
  intro halt
  apply nh
  refine ⟨s.fuel+1,?_⟩
  rw [GinTonic3B.hrun_succ,s.exact_run]
  exact halt

theorem search_has_next (q : Problem) (nh : ¬ HelixHalts q) (s : Search q) :
    ∃ next, hstep q.1 s.core = some next := by
  cases h : hstep q.1 s.core with
  | none => exact False.elim (search_cannot_halt q nh s h)
  | some next => exact ⟨next,rfl⟩

def advanceSearch (q : Problem) (nh : ¬ HelixHalts q) (s : Search q) : Search q :=
  match h : hstep q.1 s.core with
  | none => False.elim (search_cannot_halt q nh s h)
  | some next => ⟨s.fuel+1,next,by rw [GinTonic3B.hrun_succ,s.exact_run]; exact h⟩

theorem search_advances_one (q : Problem) (nh : ¬ HelixHalts q) (s : Search q) :
    (advanceSearch q nh s).fuel = s.fuel+1 ∧
    hstep q.1 s.core = some (advanceSearch q nh s).core := by
  unfold advanceSearch
  split
  · rename_i h
    exact False.elim (search_cannot_halt q nh s h)
  · simp_all

-- Independent proof-search scheduling. No B6 event is available for Search.
-- A finite action remains the original 3B operation.
structure System (q : Problem) where
  search : Search q
  finite : GinTonic3B.System

def initial (q : Problem) : System q := ⟨startSearch q,GinTonic3B.initialSystem⟩

inductive Action where
  | search
  | finite (a : GinTonic3B.Action)

def tick (q : Problem) (nh : ¬ HelixHalts q) (p : Policy) (base : Sphere) (s : System q) : Action → System q
  | .search => ⟨advanceSearch q nh s.search,s.finite⟩
  | .finite a => ⟨s.search,GinTonic3B.act p base s.finite a⟩

def run (q : Problem) (nh : ¬ HelixHalts q) (p : Policy) (base : Sphere) (s : System q) : List Action → System q
  | [] => s
  | a::rest => run q nh p base (tick q nh p base s a) rest

def finiteActions : List Action → List GinTonic3B.Action
  | [] => []
  | .search::rest => finiteActions rest
  | .finite a::rest => a::finiteActions rest

def searchCount : List Action → Nat
  | [] => 0
  | .search::rest => 1+searchCount rest
  | .finite _::rest => searchCount rest

theorem search_tick_preserves_finite (q : Problem) (nh : ¬ HelixHalts q)
    (p : Policy) (base : Sphere) (s : System q) :
    (tick q nh p base s .search).finite = s.finite := rfl

theorem finite_tick_preserves_search (q : Problem) (nh : ¬ HelixHalts q)
    (p : Policy) (base : Sphere) (s : System q) (a : GinTonic3B.Action) :
    (tick q nh p base s (.finite a)).search = s.search := rfl

theorem run_finite_projection (q : Problem) (nh : ¬ HelixHalts q) (p : Policy) (base : Sphere)
    (s : System q) (xs : List Action) :
    (run q nh p base s xs).finite = GinTonic3B.execute p base s.finite (finiteActions xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | search => exact ih (tick q nh p base s .search)
    | finite a => exact ih (tick q nh p base s (.finite a))

theorem run_search_count (q : Problem) (nh : ¬ HelixHalts q) (p : Policy) (base : Sphere)
    (s : System q) (xs : List Action) :
    (run q nh p base s xs).search.fuel = s.search.fuel + searchCount xs := by
  induction xs generalizing s with
  | nil => simp [run,searchCount]
  | cons a rest ih =>
    cases a with
    | search =>
      rw [run,ih]
      change (advanceSearch q nh s.search).fuel + searchCount rest = s.search.fuel + (1+searchCount rest)
      rw [(search_advances_one q nh s.search).1]
      omega
    | finite a => exact ih (tick q nh p base s (.finite a))

theorem every_schedule_has_native_checkpoint (q : Problem) (nh : ¬ HelixHalts q)
    (p : Policy) (base : Sphere) (xs : List Action) :
    hrun q.1 (searchCount xs) (helixStart q) =
      some (run q nh p base (initial q) xs).search.core := by
  have h := (run q nh p base (initial q) xs).search.exact_run
  rw [run_search_count] at h
  simpa [initial,startSearch] using h

theorem every_schedule_search_unfinished (q : Problem) (nh : ¬ HelixHalts q)
    (p : Policy) (base : Sphere) (xs : List Action) :
    hstep q.1 (run q nh p base (initial q) xs).search.core ≠ none :=
  search_cannot_halt q nh _

theorem every_schedule_finite_valid (q : Problem) (nh : ¬ HelixHalts q)
    (p : Policy) (base : Sphere) (xs : List Action) :
    GinTonic3B.Valid p base (run q nh p base (initial q) xs).finite := by
  rw [run_finite_projection]
  exact GinTonic3B.every_schedule_valid p base (finiteActions xs)

-- Any alleged B6 for the specific search must exhibit an actual halted core.
theorem search_B6_impossible (q : Problem) (nh : ¬ HelixHalts q) :
    ¬ ∃ (fuel : Nat) (core : HState),
      hrun q.1 fuel (helixStart q) = some core ∧ hstep q.1 core = none := by
  rintro ⟨fuel,core,hr,hh⟩
  exact search_cannot_halt q nh ⟨fuel,core,hr⟩ hh

-- Search and finite operations commute as operations on independent state.
theorem search_finite_commute (q : Problem) (nh : ¬ HelixHalts q) (p : Policy) (base : Sphere)
    (s : System q) (a : GinTonic3B.Action) :
    tick q nh p base (tick q nh p base s .search) (.finite a) =
      tick q nh p base (tick q nh p base s (.finite a)) .search := rfl

def interleave : List GinTonic3B.Action → List Action
  | [] => []
  | a::rest => .search :: .finite a :: interleave rest

theorem interleave_finite (xs : List GinTonic3B.Action) :
    finiteActions (interleave xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [interleave,finiteActions,ih]

theorem interleave_count (xs : List GinTonic3B.Action) :
    searchCount (interleave xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [interleave,searchCount,ih,Nat.add_comm]

-- The genuine nonhalting instance may be substituted for q. This preserves
-- every finite 3B result, while giving one native search instruction per attempt.
theorem open_search_and_finite_experience (q : Problem) (nh : ¬ HelixHalts q)
    (p : Policy) (base : Sphere) (xs : List GinTonic3B.Action) :
    let s := run q nh p base (initial q) (interleave xs)
    s.finite = GinTonic3B.execute p base GinTonic3B.initialSystem xs ∧
    s.search.fuel = xs.length ∧ hstep q.1 s.search.core ≠ none ∧
    GinTonic3B.Valid p base s.finite := by
  dsimp only
  refine ⟨?_,?_,every_schedule_search_unfinished q nh p base _,every_schedule_finite_valid q nh p base _⟩
  · rw [run_finite_projection,interleave_finite]
    rfl
  · rw [run_search_count,interleave_count]
    simp [initial,startSearch]

#print axioms search_cannot_halt
#print axioms search_advances_one
#print axioms run_finite_projection
#print axioms every_schedule_has_native_checkpoint
#print axioms every_schedule_finite_valid
#print axioms search_B6_impossible
#print axioms search_finite_commute
#print axioms open_search_and_finite_experience
#eval "GIN AND TONIC 3C PARAMETRIC SCHEDULER AUDIT COMPLETE"
end SFVFSMartini.GinTonic3C

namespace SFVFSMartini.GinTonic3D
open SFVFSMartini
open SFVFSMartini.Martini2B (Event)
open FoundationStoneTest16AF (Problem HState HelixHalts hstep hrun helixStart climber climbProblem bget bset climb fetch inc)
set_option autoImplicit false
set_option maxHeartbeats 8000000

-- An executable control with a proved nonhalting native loop.
-- This is NOT the arithmetic Gödel search.
theorem climber_step (h : HState) (pc : h.pc = 0) :
    hstep climber h = some (bset h 0 false (climb (bget h false))) := by
  simp [hstep,fetch,climber,pc,inc]

theorem climber_checkpoint (n : Nat) (h : HState) (pc : h.pc = 0) :
    ∃ next : HState, hrun climber n h = some next ∧ next.pc = 0 := by
  induction n generalizing h with
  | zero => exact ⟨h,rfl,pc⟩
  | succ n ih =>
    let next := bset h 0 false (climb (bget h false))
    have hn : next.pc = 0 := rfl
    obtain ⟨last,hl,hpc⟩ := ih next hn
    refine ⟨last,?_,hpc⟩
    change (match hstep climber h with | none => none | some t => hrun climber n t) = some last
    rw [climber_step h pc]
    exact hl

theorem control_nonhalting : ¬ HelixHalts climbProblem := by
  rintro ⟨n,hn⟩
  obtain ⟨core,hc,_⟩ := climber_checkpoint n (helixStart climbProblem) rfl
  change hrun climber n (helixStart climbProblem) = none at hn
  rw [hc] at hn
  contradiction

abbrev FA := GinTonic3B.Action
abbrev MA := GinTonic3C.Action

-- 13 event attempts (positions 0 through 12), plus three native work attempts.
-- The initial work attempt binds B5; the next two execute native increments.
def completeLane (a : Axis) (b : SFVFSMartini.Body) (n : Nat) : List FA :=
  GinTonic3B.events a b n 6 ++ GinTonic3B.comp a b n 3 ++
    (List.range 7).map (fun k => .event ⟨a,b,n,k+6⟩)

def openLane : List FA :=
  GinTonic3B.events .y .X 0 6 ++ GinTonic3B.comp .y .X 0 3 ++
    [.event ⟨.y,.X,0,6⟩,.event ⟨.y,.X,0,9⟩,.event ⟨.y,.X,0,12⟩]

def common : List FA :=
  openLane ++ completeLane .x .A 0 ++ completeLane .x .X 0 ++
  completeLane .y .A 0 ++ completeLane .z .A 0 ++ completeLane .z .X 0 ++
  completeLane .x .A 1 ++ completeLane .x .X 1

def donor : List FA := completeLane .z .A 1
def receiver : List FA :=
  completeLane .x .A 2 ++ [.event ⟨.x,.A,3,0⟩]
def tailWork : List FA := GinTonic3B.comp .y .X 0 3
def early : List FA := common ++ donor ++ receiver ++ tailWork
def late : List FA := common ++ receiver ++ donor ++ tailWork

theorem same_finite_events : early.Perm late := by
  have h : (donor ++ receiver).Perm (receiver ++ donor) := List.perm_append_comm
  have ht := List.Perm.append_right tailWork h
  simpa [early,late,List.append_assoc] using List.Perm.append_left common ht

theorem interleave_append (xs ys : List FA) :
    GinTonic3C.interleave (xs++ys) =
      GinTonic3C.interleave xs ++ GinTonic3C.interleave ys := by
  induction xs with
  | nil => rfl
  | cons a rest ih => simp [GinTonic3C.interleave,ih]

def earlyMixed : List MA := GinTonic3C.interleave early
def lateMixed : List MA := GinTonic3C.interleave late

theorem same_mixed_events : earlyMixed.Perm lateMixed := by
  have h : (GinTonic3C.interleave donor ++ GinTonic3C.interleave receiver).Perm
      (GinTonic3C.interleave receiver ++ GinTonic3C.interleave donor) := List.perm_append_comm
  have ht := List.Perm.append_right (GinTonic3C.interleave tailWork) h
  simpa [earlyMixed,lateMixed,early,late,interleave_append,List.append_assoc] using
    List.Perm.append_left (GinTonic3C.interleave common) ht

def earlySystem (q : Problem) (nh : ¬ HelixHalts q) : GinTonic3C.System q :=
  GinTonic3C.run q nh GinTonic3B.programPolicy SFVFSMartini.initial (GinTonic3C.initial q) earlyMixed
def lateSystem (q : Problem) (nh : ¬ HelixHalts q) : GinTonic3C.System q :=
  GinTonic3C.run q nh GinTonic3B.programPolicy SFVFSMartini.initial (GinTonic3C.initial q) lateMixed

-- This applies to EVERY specified nonhalting native problem, including the
-- actual Gödel problem once its verified theorem is imported.
theorem integrated_certificate (q : Problem) (nh : ¬ HelixHalts q) :
    let e := earlySystem q nh
    let l := lateSystem q nh
    earlyMixed.Perm lateMixed ∧
    e.finite = GinTonic3B.execute GinTonic3B.programPolicy SFVFSMartini.initial
      GinTonic3B.initialSystem early ∧
    l.finite = GinTonic3B.execute GinTonic3B.programPolicy SFVFSMartini.initial
      GinTonic3B.initialSystem late ∧
    e.search.fuel = l.search.fuel ∧
    hstep q.1 e.search.core ≠ none ∧ hstep q.1 l.search.core ≠ none ∧
    GinTonic3B.Valid GinTonic3B.programPolicy SFVFSMartini.initial e.finite ∧
    GinTonic3B.Valid GinTonic3B.programPolicy SFVFSMartini.initial l.finite := by
  have he := GinTonic3C.open_search_and_finite_experience q nh GinTonic3B.programPolicy SFVFSMartini.initial early
  have hl := GinTonic3C.open_search_and_finite_experience q nh GinTonic3B.programPolicy SFVFSMartini.initial late
  change earlyMixed.Perm lateMixed ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  refine ⟨same_mixed_events,he.1,hl.1,?_,he.2.2.1,hl.2.2.1,he.2.2.2,hl.2.2.2⟩
  change (earlySystem q nh).search.fuel = (lateSystem q nh).search.fuel
  calc
    (earlySystem q nh).search.fuel = early.length := he.2.1
    _ = late.length := same_finite_events.length_eq
    _ = (lateSystem q nh).search.fuel := hl.2.1.symm

#print axioms control_nonhalting
#print axioms same_mixed_events
#print axioms integrated_certificate
#eval "GIN AND TONIC 3D GENERAL INTEGRATION AUDIT COMPLETE"

def earlyControl := earlySystem climbProblem control_nonhalting
def lateControl := lateSystem climbProblem control_nonhalting

def view (s : GinTonic3C.System climbProblem) :=
  let d := s.finite.store
  (s.search.fuel,
   (SFVFSMartini.strands.map (fun i => Martini2C.valueAt d ⟨i.1,i.2,0,12⟩)),
   Martini2C.valueAt d ⟨.y,.X,0,5⟩,
   Martini2C.valueAt d ⟨.y,.X,0,6⟩,
   Martini2C.read d ⟨.x,.A,2,3⟩,
   Martini2C.valueAt d ⟨.x,.A,2,6⟩,
   Martini2C.valueAt d ⟨.x,.A,2,9⟩,
   Martini2C.valueAt d ⟨.x,.A,2,12⟩,
   Martini2C.valueAt d ⟨.x,.A,3,0⟩,
   (s.finite.jobs ⟨.y,.X,0,5⟩).map (fun j => (j.fuel,j.core.bodyA.height)))
#eval view earlyControl
#eval view lateControl
#eval "GIN AND TONIC 3D EXECUTABLE INTEGRATION COMPLETE"
end SFVFSMartini.GinTonic3D
