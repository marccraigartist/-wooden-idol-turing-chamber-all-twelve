import WoodenIdolTuringLiveTick

/-!
# Three-axis live unit: witnessed halt or resumable checkpoint

This is a new operational model at one fixed site. It uses MAX3's X→Y→Z→X
same-site B14 orientation and opposite A/X poles. Six distinct B13 histories
are indexed by axis and face. A finite window yields either an observed halt
or an exact paused native core; the next temporal unit reads the routed record.

The canonical B1–B12 theorem is about a different step and is not imported as
a certificate for this new transition. No physical energy quantity is defined.
-/

namespace WoodenIdolTuringThreeAxisUnit

open FoundationStoneTest16AF
open WoodenIdolTuringBridgePhase2B
open WoodenIdolTuringLiveTick

inductive Axis where
  | X | Y | Z
deriving DecidableEq, Repr

inductive Face where
  | A | X
deriving DecidableEq, Repr

def crossAxis : Axis → Axis
  | .X => .Y
  | .Y => .Z
  | .Z => .X

def allExteriors : List (Axis × Face) :=
  [(.X,.A),(.X,.X),(.Y,.A),(.Y,.X),(.Z,.A),(.Z,.X)]

theorem six_distinct_exteriors :
    allExteriors.length = 6 ∧ allExteriors.Nodup := by decide

theorem exteriors_exhaustive (a : Axis) (b : Face) :
    (a,b) ∈ allExteriors := by
  cases a <;> cases b <;> decide

theorem crossAxis_three_turns (a : Axis) :
    crossAxis (crossAxis (crossAxis a)) = a := by
  cases a <;> rfl

theorem crossAxis_changes_axis (a : Axis) : crossAxis a ≠ a := by
  cases a <;> decide

abbrev Point3 := Int × Int × Int

def axisPoint : Axis → Point3
  | .X => (1,0,0)
  | .Y => (0,1,0)
  | .Z => (0,0,1)

def polePoint (a : Axis) : Face → Point3
  | .A => axisPoint a
  | .X => (-(axisPoint a).1, -(axisPoint a).2.1, -(axisPoint a).2.2)

def allPolePoints : List Point3 :=
  allExteriors.map fun (a,b) => polePoint a b

def dot3 (u v : Point3) : Int :=
  u.1*v.1 + u.2.1*v.2.1 + u.2.2*v.2.2

theorem pole_on_unit_sphere (a : Axis) (b : Face) :
    dot3 (polePoint a b) (polePoint a b) = 1 := by
  cases a <;> cases b <;> decide

theorem axes_perpendicular :
    dot3 (axisPoint .X) (axisPoint .Y) = 0 ∧
    dot3 (axisPoint .Y) (axisPoint .Z) = 0 ∧
    dot3 (axisPoint .Z) (axisPoint .X) = 0 := by decide

theorem six_distinct_poles :
    allPolePoints.length = 6 ∧ allPolePoints.Nodup := by decide

theorem opposite_faces (a : Axis) : polePoint a .A ≠ polePoint a .X := by
  cases a <;> decide

def b13Point (_site : Nat) (a : Axis) (b : Face) : Point3 := polePoint a b
def b14Point (_site : Nat) (a : Axis) (b : Face) : Point3 :=
  polePoint (crossAxis a) b

/-- Same-site B14 of one axis coincides with B13 of the next axis, with
the same A or X pole. This is a point identity, not a flow theorem. -/
theorem b14_meets_next_b13 (site : Nat) (a : Axis) (b : Face) :
    b14Point site a b = b13Point site (crossAxis a) b := rfl

/-! ## Finite native window: neither fuel exhaustion nor pause means nonhalting -/

inductive WindowPhase where
  | paused | finished
deriving DecidableEq, Repr

inductive WindowOutcome where
  | paused (core : HState)
  | finished (terminal : HState)
deriving DecidableEq, Repr

def windowCore : WindowOutcome → HState
  | .paused h => h
  | .finished h => h

def windowPhase : WindowOutcome → WindowPhase
  | .paused _ => .paused
  | .finished _ => .finished

/-- Fuel counts probes of the current instruction. On exhaustion, preserve
pc, both counter heights, and both clock seats exactly. -/
def runWindow (p : Program) : Nat → HState → WindowOutcome
  | 0, h => .paused h
  | fuel + 1, h =>
      match hstep p h with
      | none => .finished h
      | some h' => runWindow p fuel h'

/-- A paused window has executed exactly its fuel without a halt. -/
theorem paused_sound (p : Program) (fuel : Nat) (start checkpoint : HState)
    (hpause : runWindow p fuel start = .paused checkpoint) :
    hrun p fuel start = some checkpoint := by
  induction fuel generalizing start with
  | zero =>
      simpa [runWindow,hrun] using hpause
  | succ n ih =>
      cases hfirst : hstep p start with
      | none => simp [runWindow,hfirst] at hpause
      | some core =>
          have htail : runWindow p n core = .paused checkpoint := by
            simpa [runWindow,hfirst] using hpause
          simpa [hrun,hfirst] using ih core htail

/-- A finished window has a finite native witness and a genuinely halted
terminal core; a timer expiring never creates this case. -/
theorem finished_sound (p : Program) (fuel : Nat) (start terminal : HState)
    (hfinish : runWindow p fuel start = .finished terminal) :
    ∃ n, n < fuel ∧ hrun p n start = some terminal ∧
      hstep p terminal = none := by
  induction fuel generalizing start with
  | zero => simp [runWindow] at hfinish
  | succ n ih =>
      cases hfirst : hstep p start with
      | none =>
          have ht : start = terminal := by
            simpa [runWindow,hfirst] using hfinish
          subst terminal
          exact ⟨0,by omega,rfl,hfirst⟩
      | some core =>
          have htail : runWindow p n core = .finished terminal := by
            simpa [runWindow,hfirst] using hfinish
          obtain ⟨k,hk,hrunEq,hh⟩ := ih core htail
          refine ⟨k+1,by omega,?_,hh⟩
          simpa [FoundationStoneTest16AF.hrun,hfirst] using hrunEq

/-! ## Six B13 exteriors and same-site B14 routing -/

structure Receipt where
  source : Nat
  site : Nat
  turn : Nat
  origin : Axis
  face : Face
  phase : WindowPhase
  pc : Nat
  body : BodyState
deriving DecidableEq, Repr

abbrev Memory := Axis → Face → List Receipt

def emptyMemory : Memory := fun _ _ => []

def write (m : Memory) (a : Axis) (b : Face) (r : Receipt) : Memory :=
  fun a' b' => if a' = a ∧ b' = b then r :: m a' b' else m a' b'

def writePair (m : Memory) (a : Axis) (rA rX : Receipt) : Memory :=
  write (write m a .A rA) a .X rX

theorem write_self (m : Memory) (a : Axis) (b : Face) (r : Receipt) :
    write m a b r a b = r :: m a b := by simp [write]

theorem write_other_axis (m : Memory) (a a' : Axis) (b b' : Face)
    (r : Receipt) (h : a' ≠ a) :
    write m a b r a' b' = m a' b' := by simp [write,h]

theorem write_A_preserves_X (m : Memory) (a : Axis) (r : Receipt) :
    write m a .A r a .X = m a .X := by simp [write]

structure UnitState (p : Program) where
  site : Nat
  source : Nat
  turn : Nat
  mainAxis : Axis
  core : HState
  memory : Memory

def receipt (u : UnitState p) (w : WindowOutcome) (b : Face) : Receipt :=
  { source := u.source
    site := u.site
    turn := u.turn
    origin := u.mainAxis
    face := b
    phase := windowPhase w
    pc := (windowCore w).pc
    body := if b = .A then (windowCore w).bodyA else (windowCore w).bodyB }

def publishAtB13 (u : UnitState p) (w : WindowOutcome) : Memory :=
  writePair u.memory u.mainAxis (receipt u w .A) (receipt u w .X)

def readPair (m : Memory) (a : Axis) : Option (Receipt × Receipt) := do
  let ra ← (m a .A).head?
  let rx ← (m a .X).head?
  if ra.face = .A ∧ rx.face = .X ∧
      ra.source = rx.source ∧ ra.site = rx.site ∧
      ra.turn = rx.turn ∧ ra.origin = rx.origin ∧
      ra.phase = rx.phase ∧ ra.pc = rx.pc then
    some (ra,rx)
  else none

theorem source_reads_both (u : UnitState p) (w : WindowOutcome) :
    readPair (publishAtB13 u w) u.mainAxis =
      some (receipt u w .A, receipt u w .X) := by
  rcases u with ⟨site,source,turn,main,core,memory⟩
  cases main <;> cases w <;>
    simp [readPair,publishAtB13,writePair,write,receipt,windowCore,windowPhase]

/-- A partial B14 operation. It must read the actual two B13 source records
before it can write them to the next axis at the same site. -/
def routeFromB13 (m : Memory) (sourceAxis : Axis) : Option Memory :=
  (readPair m sourceAxis).map fun (ra,rx) =>
    writePair m (crossAxis sourceAxis) ra rx

/-- This particular source was just written, so its read succeeds. The
result remains an executable memory value with no invented fallback packet. -/
def routeAtB14 (u : UnitState p) (w : WindowOutcome) : Memory :=
  let published := publishAtB13 u w
  have hread : readPair published u.mainAxis =
      some (receipt u w .A,receipt u w .X) := source_reads_both u w
  (routeFromB13 published u.mainAxis).get (by
    simp [routeFromB13,hread])

theorem routeAtB14_reads_source (u : UnitState p) (w : WindowOutcome) :
    routeAtB14 u w =
      writePair (publishAtB13 u w) (crossAxis u.mainAxis)
        (receipt u w .A) (receipt u w .X) := by
  simp [routeAtB14,routeFromB13,source_reads_both]

def cutPair (m : Memory) (a : Axis) : Memory :=
  fun a' b => if a' = a then [] else m a' b

/-- Removing the source B13 pair after publication prevents the B14 route.
The direct destination write would have failed this control. -/
theorem cut_B13_blocks_B14 (u : UnitState p) (w : WindowOutcome) :
    routeFromB13 (cutPair (publishAtB13 u w) u.mainAxis)
      u.mainAxis = none := by
  simp [routeFromB13,readPair,cutPair]

/-- A finished pair starts the same program again at pc=0 with its actual
A/X heights. A paused pair reconstructs the exact native core and resumes. -/
def readCore (p : Program) (m : Memory) (a : Axis) : Option HState := do
  let (ra,rx) ← readPair m a
  match ra.phase with
  | .paused => some ⟨ra.pc, ra.body, rx.body⟩
  | .finished => some (seedStart p ⟨ra.source,ra.body.height,rx.body.height⟩)

def nextUnit (fuel : Nat) (u : UnitState p) : Option (UnitState p) :=
  let w := runWindow p fuel u.core
  let routed := routeAtB14 u w
  let dest := crossAxis u.mainAxis
  (readCore p routed dest).map fun core =>
    { u with turn := u.turn + 1, mainAxis := dest, core := core, memory := routed }

def expectedCore (u : UnitState p) : WindowOutcome → HState
  | .paused h => h
  | .finished h => seedStart p ⟨u.source,h.bodyA.height,h.bodyB.height⟩

/-! ## Route laws and next-unit read -/

theorem destination_reads_both (u : UnitState p) (w : WindowOutcome) :
    readPair (routeAtB14 u w) (crossAxis u.mainAxis) =
      some (receipt u w .A, receipt u w .X) := by
  rw [routeAtB14_reads_source]
  rcases u with ⟨site,source,turn,main,core,memory⟩
  cases main <;> cases w <;>
    simp [readPair,publishAtB13,writePair,write,receipt,
      windowCore,windowPhase,crossAxis]

theorem routed_core_is_read (u : UnitState p) (w : WindowOutcome) :
    readCore p (routeAtB14 u w) (crossAxis u.mainAxis) =
      some (expectedCore u w) := by
  rw [readCore, destination_reads_both]
  cases w <;> simp [expectedCore,receipt,windowCore,windowPhase,seedStart]

/-- Source and destination are two of the three axes. The third axis retains
both its separate histories on this turn. -/
theorem untouched_axis (u : UnitState p) (w : WindowOutcome) (a : Axis)
    (hsource : a ≠ u.mainAxis) (hdest : a ≠ crossAxis u.mainAxis)
    (b : Face) :
    routeAtB14 u w a b = u.memory a b := by
  rw [routeAtB14_reads_source]
  simp [publishAtB13,writePair,write,hsource,hdest]

theorem next_unit_reads_route (fuel : Nat) (u : UnitState p) :
    ∃ next,
      nextUnit fuel u = some next ∧
      next.core = expectedCore u (runWindow p fuel u.core) ∧
      next.mainAxis = crossAxis u.mainAxis ∧
      next.site = u.site ∧ next.source = u.source ∧ next.turn = u.turn + 1 ∧
      readPair next.memory next.mainAxis =
        some (receipt u (runWindow p fuel u.core) .A,
          receipt u (runWindow p fuel u.core) .X) := by
  let w := runWindow p fuel u.core
  let v : UnitState p :=
    { u with turn := u.turn + 1
             mainAxis := crossAxis u.mainAxis
             core := expectedCore u w
             memory := routeAtB14 u w }
  refine ⟨v, ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · simp [nextUnit,routed_core_is_read,v,w]
  · exact destination_reads_both u w

/-- The validated write and B14 read always construct a subsequent unit.
`Option.get` is executable here because the proof rules out `none`. -/
def nextUnitTotal (fuel : Nat) (u : UnitState p) : UnitState p :=
  (nextUnit fuel u).get (by
    obtain ⟨next,hnext,_⟩ := next_unit_reads_route fuel u
    simp [hnext])

theorem nextUnitTotal_spec (fuel : Nat) (u : UnitState p) :
    nextUnit fuel u = some (nextUnitTotal fuel u) := by
  unfold nextUnitTotal
  obtain ⟨next,hnext,_⟩ := next_unit_reads_route fuel u
  simp [hnext]

theorem nextUnitTotal_rotates (fuel : Nat) (u : UnitState p) :
    (nextUnitTotal fuel u).mainAxis = crossAxis u.mainAxis := by
  obtain ⟨next,hnext,_,haxis,_⟩ := next_unit_reads_route fuel u
  rw [nextUnitTotal_spec] at hnext
  exact (Option.some.inj hnext).symm ▸ haxis

theorem three_total_units_return_axis (f1 f2 f3 : Nat) (u : UnitState p) :
    (nextUnitTotal f3 (nextUnitTotal f2 (nextUnitTotal f1 u))).mainAxis =
      u.mainAxis := by
  rw [nextUnitTotal_rotates,nextUnitTotal_rotates,nextUnitTotal_rotates,
    crossAxis_three_turns]

theorem empty_memory_has_no_intake (p : Program) (a : Axis) :
    readCore p emptyMemory a = none := by
  cases a <;> rfl

def honestTestReceipt : Receipt :=
  { source := 7, site := 12, turn := 0, origin := .X,
    face := .A, phase := .finished, pc := 1, body := ⟨0,0⟩ }

/-- B14 cannot pair exteriors claiming different provenance sources. -/
theorem unrelated_body_receipt_rejected :
    readPair (writePair emptyMemory .Y honestTestReceipt
      {honestTestReceipt with face := .X, source := 8}) .Y = none := by decide

/-- Duplicating an A packet into the X exterior cannot impersonate X. -/
theorem duplicated_A_face_rejected :
    readPair (writePair emptyMemory .Y honestTestReceipt
      honestTestReceipt) .Y = none := by decide

/-! ## A witnessed halt and an unfinished checkpoint -/

theorem window_finishes_after_witness {p : Program} (n : Nat)
    (start terminal : HState)
    (hprefix : hrun p n start = some terminal)
    (hhalt : hstep p terminal = none) :
    runWindow p (n + 1) start = .finished terminal := by
  induction n generalizing start with
  | zero =>
      have hs : start = terminal := by simpa [hrun] using hprefix
      subst terminal
      simp [runWindow,hhalt]
  | succ n ih =>
      cases hfirst : hstep p start with
      | none => simp [hrun,hfirst] at hprefix
      | some core =>
          have hp : hrun p n core = some terminal := by
            simpa [hrun,hfirst] using hprefix
          simpa [runWindow,hfirst] using ih core hp

/-- A witnessed finite native halt is written to both source exteriors,
routed to the same two poles on the next axis, and read as the next start. -/
theorem witnessed_halt_to_next_axis {p : Program} (u : UnitState p)
    (n : Nat) (terminal : HState)
    (hprefix : hrun p n u.core = some terminal)
    (hhalt : hstep p terminal = none) :
    ∃ next,
      nextUnit (n + 1) u = some next ∧
      next.core = seedStart p ⟨u.source,terminal.bodyA.height,terminal.bodyB.height⟩ ∧
      next.mainAxis = crossAxis u.mainAxis ∧
      (readPair next.memory next.mainAxis).map
        (fun pair => (pair.1.phase,pair.1.body.height,pair.2.body.height)) =
          some (.finished,terminal.bodyA.height,terminal.bodyB.height) := by
  obtain ⟨next, hnext, hcore, haxis, _, _, _, hread⟩ :=
    next_unit_reads_route (n + 1) u
  rw [window_finishes_after_witness n u.core terminal hprefix hhalt] at hcore hread
  refine ⟨next,hnext,hcore,haxis,?_⟩
  rw [hread]
  rfl

/-- Fuel exhaustion is a pause with exact pc, seats and heights. A next unit
continues from this core; it is not given a nonhalting verdict. -/
theorem paused_core_resumes {p : Program} (u : UnitState p)
    (fuel : Nat) (checkpoint : HState)
    (hpause : runWindow p fuel u.core = .paused checkpoint) :
    ∃ next, nextUnit fuel u = some next ∧
      next.core = checkpoint ∧
      hstep p next.core = hstep p checkpoint ∧
      next.mainAxis = crossAxis u.mainAxis ∧
      (readPair next.memory next.mainAxis).map (fun pair => pair.1.phase) =
        some .paused := by
  obtain ⟨next,hnext,hcore,haxis,_,_,_,hread⟩ := next_unit_reads_route fuel u
  rw [hpause] at hcore hread
  have hcore' : next.core = checkpoint := by simpa [expectedCore] using hcore
  refine ⟨next,hnext,hcore',by rw [hcore'],haxis,?_⟩
  rw [hread]
  rfl

/-! ## Controls and finite sphere turns -/

def sampleUnit : UnitState branchProgram :=
  { site := 12, source := 7, turn := 0, mainAxis := .X,
    core := startCore 0 0, memory := emptyMemory }

def sampleAfterOne : Option (UnitState branchProgram) := nextUnit 3 sampleUnit
def sampleAfterTwo : Option (UnitState branchProgram) :=
  sampleAfterOne.bind (nextUnit 3)
def sampleAfterThree : Option (UnitState branchProgram) :=
  sampleAfterTwo.bind (nextUnit 3)

/-- The first source writes its B13 pair, but without the B14 copy the next
axis has no new intake from initially empty memory. -/
theorem missing_b14_blocks_read :
    readCore branchProgram
      (publishAtB13 sampleUnit (runWindow branchProgram 3 sampleUnit.core))
      (crossAxis sampleUnit.mainAxis) = none := by decide

theorem first_halt_routes_into_y :
    sampleAfterOne.map (fun u =>
      (u.mainAxis,u.core.bodyA.height,u.core.bodyB.height,
        (readPair u.memory .Y).map fun pair => pair.1.phase)) =
      some (.Y,0,1,some .finished) := by decide

theorem two_halts_change_next_output :
    sampleAfterTwo.map (fun u =>
      (u.mainAxis,u.core.bodyB.height,u.site,u.turn)) =
      some (.Z,2,12,2) := by decide

/-- Keep the same Y-axis unit and its histories but deliberately remove the
received B=1 from its live core. The next output is B=1, instead of B=2. -/
def receiptDisabledUnit : UnitState branchProgram :=
  { nextUnitTotal 3 sampleUnit with core := startCore 0 0 }

theorem sphere_receipt_changes_next_output :
    (nextUnit 3 (nextUnitTotal 3 sampleUnit)).map
      (fun u => u.core.bodyB.height) = some 2 ∧
    (nextUnit 3 receiptDisabledUnit).map
      (fun u => u.core.bodyB.height) = some 1 := by decide

/-- X, Y and Z have each been main axis once, and each of their A/X
exteriors has a separate, nonempty history. The main axis returns to X. -/
theorem three_turns_cover_six_exteriors :
    sampleAfterThree.map (fun u =>
      (u.mainAxis,u.core.bodyB.height,u.turn,
        allExteriors.all fun (a,b) => !(u.memory a b).isEmpty)) =
      some (.X,3,3,true) := by decide

def pauseProgram : Program := [inc false 1, halt]
def pauseUnit : UnitState pauseProgram :=
  { site := 12, source := 7, turn := 0, mainAxis := .X,
    core := seedStart pauseProgram ⟨7,0,0⟩, memory := emptyMemory }

theorem pause_carries_pc_and_clock_seat :
    (nextUnit 1 pauseUnit).map (fun u =>
      (u.mainAxis,u.core.pc,u.core.bodyA.height,u.core.bodyA.seat.val,
        (readPair u.memory .Y).map fun pair => pair.1.phase)) =
      some (.Y,1,1,1,some .paused) := by decide

theorem resumed_halt_restarts_new_episode :
    ((nextUnit 1 pauseUnit).bind (nextUnit 1)).map (fun u =>
      (u.mainAxis,u.core.pc,u.core.bodyA.height,
        (readPair u.memory .Z).map fun pair => pair.1.phase)) =
      some (.Z,0,1,some .finished) := by decide

def loopUnit : UnitState loopProgram :=
  { site := 12, source := 7, turn := 0, mainAxis := .X,
    core := seedStart loopProgram ⟨7,0,0⟩, memory := emptyMemory }

theorem loop_window_remains_paused (fuel : Nat) (h : HState)
    (hpc : h.pc = 0) :
    ∃ checkpoint, runWindow loopProgram fuel h = .paused checkpoint ∧
      checkpoint.pc = 0 := by
  induction fuel generalizing h with
  | zero => exact ⟨h,rfl,hpc⟩
  | succ n ih =>
      obtain ⟨core,hstepEq,hcore⟩ := loop_step h hpc
      obtain ⟨checkpoint,hw,hpc'⟩ := ih core hcore
      exact ⟨checkpoint,by simp [runWindow,hstepEq,hw],hpc'⟩

/-- Any finite window of this known looping program carries a real checkpoint
to the next axis, with no fabricated finished receipt. -/
theorem loop_carries_checkpoint_without_halt (fuel : Nat) :
    ∃ next, nextUnit fuel loopUnit = some next ∧
      (readPair next.memory next.mainAxis).map
        (fun pair => pair.1.phase) = some .paused ∧
      hstep loopProgram next.core ≠ none := by
  obtain ⟨checkpoint,hw,hpc⟩ :=
    loop_window_remains_paused fuel loopUnit.core rfl
  obtain ⟨next,hnext,hcore,_,_,hphase⟩ :=
    paused_core_resumes loopUnit fuel checkpoint hw
  obtain ⟨core,hstepEq,_⟩ := loop_step checkpoint hpc
  refine ⟨next,hnext,hphase,?_⟩
  rw [hcore,hstepEq]
  simp

/-! ## A precise obstruction to reusing canonical B10 -/

def collisionProgram : Program := [dec false 1 1]

def collisionUnitZero : UnitState collisionProgram :=
  { site := 12, source := 7, turn := 0, mainAxis := .X,
    core := seedStart collisionProgram ⟨7,0,0⟩, memory := emptyMemory }

def collisionUnitOne : UnitState collisionProgram :=
  { site := 12, source := 7, turn := 0, mainAxis := .X,
    core := seedStart collisionProgram ⟨7,1,0⟩, memory := emptyMemory }

/-- The native zero branch and positive decrement merge after one probe;
even the two routed memory pairs agree, so this active total step is not
injective. The previous all-twelve B10 proof cannot simply be transferred. -/
theorem active_B10_collision :
    collisionUnitZero ≠ collisionUnitOne ∧
      nextUnitTotal 1 collisionUnitZero = nextUnitTotal 1 collisionUnitOne := by
  constructor
  · intro h
    have hc := congrArg (fun u : UnitState collisionProgram => u.core) h
    exact (by decide : collisionUnitZero.core ≠ collisionUnitOne.core) hc
  · have hcollision : nextUnit 1 collisionUnitZero =
        nextUnit 1 collisionUnitOne := by rfl
    rw [nextUnitTotal_spec,nextUnitTotal_spec] at hcollision
    exact Option.some.inj hcollision

#print axioms witnessed_halt_to_next_axis
#print axioms source_reads_both
#print axioms cut_B13_blocks_B14
#print axioms paused_core_resumes
#print axioms paused_sound
#print axioms finished_sound
#print axioms six_distinct_exteriors
#print axioms six_distinct_poles
#print axioms pole_on_unit_sphere
#print axioms axes_perpendicular
#print axioms three_total_units_return_axis
#print axioms three_turns_cover_six_exteriors
#print axioms missing_b14_blocks_read
#print axioms sphere_receipt_changes_next_output
#print axioms unrelated_body_receipt_rejected
#print axioms duplicated_A_face_rejected
#print axioms loop_carries_checkpoint_without_halt
#print axioms active_B10_collision

end WoodenIdolTuringThreeAxisUnit
