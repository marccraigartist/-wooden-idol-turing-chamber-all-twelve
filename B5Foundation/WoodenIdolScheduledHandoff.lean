import WoodenIdolNativeB5FullBridge
import WoodenIdolTuringBridgeB12

/-!
# A scheduled Gödel search and two independently completing native workers

One global macro tick advances the native proof search by one instruction and
gives one of A/X a complete native carrier breath. A and X alternate. A worker
starts the next breath from the actual B12 state received on its previous
breath; it keeps its source and linked payload. The carrier is the concrete
one-instruction `halt` program. The search is a different, compiled program.

This is a bounded-step operational scheduler, not a universal halting test.
It establishes honest B6/B9/B12 handoffs for these workers, not an arbitrary
SFVFS B-constraint theorem or a proof-code cursor in native search traces.
-/

namespace WoodenIdolScheduledHandoff

open FoundationStoneTest16AF
open WoodenIdolTuringBridgePhase2
open WoodenIdolTuringBridgePhase2B
open WoodenIdolTuringBridgePhase2C
open WoodenIdolTuringBridgeB12
open WoodenIdolCrossProgramHandoff
open WoodenIdolNativeB5FullBridge

set_option autoImplicit false

structure Worker where
  source : Nat
  payload : Nat
  received : BreathState carrier
  ready : B12Ready received
  linked_exact : received.linked = some (encodedSeed source payload)
  completed : Nat

def initialWorker (source payload : Nat) : Worker where
  source := source
  payload := payload
  received := carrierB12Start source payload
  ready := by exact ⟨rfl, rfl, encodedSeed source payload, rfl, rfl⟩
  linked_exact := rfl
  completed := 0

def atB3 (w : Worker) : BreathState carrier :=
  intakeState w.received (encodedSeed w.source w.payload)

def atB6 (w : Worker) : BreathState carrier :=
  completeState (atB3 w) (atB3 w).chamber.core

def atB9 (w : Worker) : BreathState carrier :=
  releaseBreathState (atB6 w)

def atB12 (w : Worker) : BreathState carrier :=
  receiveState (atB9 w)

theorem worker_intake (w : Worker) :
    DirectedIntake w.received (atB3 w) := by
  rcases w.ready with ⟨station, direction, _, _, _⟩
  exact ⟨direction, station, encodedSeed w.source w.payload,
    w.linked_exact, rfl⟩

theorem worker_halts_at_B6 (w : Worker) :
    hstep carrier (atB6 w).chamber.core = none := by
  rfl

theorem worker_breath (w : Worker) :
    DirectedBreath w.received (atB12 w) := by
  refine ⟨atB3 w, atB6 w, atB9 w, worker_intake w, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, 0, (atB3 w).chamber.core,
      rfl, ?_, rfl⟩
    exact worker_halts_at_B6 w
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem worker_output_exact (w : Worker) :
    outputSeed (atB9 w).chamber = encodedSeed w.source w.payload := by
  have honest := w.received.linked_honest
  rw [w.linked_exact] at honest
  have source : w.received.chamber.frame.source = w.source := by
    exact honest.symm
  simp [atB9, atB6, atB3, releaseBreathState, release, releaseFrame,
    completeState, intakeState, advanceState, advanceFrame,
    outputSeed, seedStart, encodedSeed, source,
    helixStart, liftState, counterStart]

def advanceWorker (w : Worker) : Worker where
  source := w.source
  payload := w.payload
  received := atB12 w
  ready := directed_breath_ends_B12Ready (worker_breath w)
  linked_exact := by
    simp only [atB12, receiveState, worker_output_exact]
  completed := w.completed + 1

theorem worker_advance_handoff (w : Worker) :
    DirectedBreath w.received (advanceWorker w).received ∧
      hstep carrier (atB6 w).chamber.core = none ∧
      outputSeed (atB9 w).chamber = encodedSeed w.source w.payload ∧
      (advanceWorker w).received.linked =
        some (encodedSeed w.source w.payload) ∧
      B12Ready (advanceWorker w).received := by
  exact ⟨worker_breath w, worker_halts_at_B6 w,
    worker_output_exact w, (advanceWorker w).linked_exact,
    (advanceWorker w).ready⟩

/-- The released payload is actually installed at the next episode's B3,
not merely left as an unused value at B12. The inherited encounter route
remains honest by the `BreathState` construction. -/
theorem worker_result_enters_next_B3 (w : Worker) :
    DirectedIntake (advanceWorker w).received (atB3 (advanceWorker w)) ∧
      (atB3 (advanceWorker w)).chamber.core =
        seedStart carrier (outputSeed (atB9 w).chamber) ∧
      (advanceWorker w).received.chamber.frame.source = w.source := by
  have honest := (advanceWorker w).received.linked_honest
  rw [(advanceWorker w).linked_exact] at honest
  refine ⟨worker_intake (advanceWorker w), ?_, honest.symm⟩
  rw [worker_output_exact]
  rfl

/-- One global tick schedules exactly one worker and one native search step.
The finite search state is the bounded run at `searchFuel`; the proof below
ensures that no tick ever encounters `none`. -/
structure System where
  searchFuel : Nat
  a : Worker
  x : Worker
  nextA : Bool

def initial : System := ⟨0, initialWorker 7 1, initialWorker 8 2, true⟩

def tick (s : System) : System :=
  if s.nextA then
    ⟨s.searchFuel + 1, advanceWorker s.a, s.x, false⟩
  else
    ⟨s.searchFuel + 1, s.a, advanceWorker s.x, true⟩

noncomputable def searchCheckpoint (s : System) : Option HState :=
  hrun nativeSearchProblem.1 s.searchFuel (helixStart nativeSearchProblem)

theorem search_always_has_checkpoint (s : System) :
    ∃ checkpoint, searchCheckpoint s = some checkpoint :=
  native_every_finite_window_has_checkpoint s.searchFuel

theorem tick_search_progress (s : System) :
    (tick s).searchFuel = s.searchFuel + 1 := by
  cases h : s.nextA <;> simp [tick, h]

private theorem hrun_succ_from_checkpoint (p : Program)
    (n : Nat) (start : HState) :
    hrun p (n + 1) start = (hrun p n start).bind (hstep p) := by
  induction n generalizing start with
  | zero =>
      cases h : hstep p start <;> simp [hrun, h]
  | succ n ih =>
      cases h : hstep p start with
      | none => simp [hrun, h]
      | some next => simpa [hrun, h] using ih next

/-- An attempted B6 completion of the *search itself* would supply a finite
halting witness and contradict its Gödel-derived nonhalting theorem. -/
theorem search_cannot_make_B6 {start finish : BreathState nativeSearchProblem.1}
    (hstart : start.chamber.core = helixStart nativeSearchProblem)
    (making : Making start finish) : False := by
  rcases making with ⟨_, n, core, hn, hhalt, _⟩
  apply native_search_never_halts
  refine ⟨n + 1, ?_⟩
  rw [hrun_succ_from_checkpoint, ← hstart, hn]
  simpa using hhalt

/-- The search counter is not a decorative clock: its successor checkpoint
is the result of one real native instruction from its previous checkpoint. -/
theorem search_tick_is_native_step (s : System) :
    searchCheckpoint (tick s) =
      (searchCheckpoint s).bind (hstep nativeSearchProblem.1) := by
  change hrun nativeSearchProblem.1 (tick s).searchFuel
      (helixStart nativeSearchProblem) =
    (hrun nativeSearchProblem.1 s.searchFuel
      (helixStart nativeSearchProblem)).bind (hstep nativeSearchProblem.1)
  rw [tick_search_progress]
  exact hrun_succ_from_checkpoint _ _ _

theorem search_performs_a_step_each_tick (s : System) :
    ∃ before after,
      searchCheckpoint s = some before ∧
      hstep nativeSearchProblem.1 before = some after ∧
      searchCheckpoint (tick s) = some after := by
  obtain ⟨before, hb⟩ := search_always_has_checkpoint s
  obtain ⟨after, ha⟩ := search_always_has_checkpoint (tick s)
  have step := search_tick_is_native_step s
  rw [hb, ha] at step
  exact ⟨before, after, hb, by simpa using step.symm, ha⟩

theorem both_workers_advance_in_two_ticks (s : System) :
    (tick (tick s)).a.completed = s.a.completed + 1 ∧
    (tick (tick s)).x.completed = s.x.completed + 1 ∧
    (tick (tick s)).searchFuel = s.searchFuel + 2 := by
  cases h : s.nextA <;> simp [tick, h, advanceWorker, Nat.add_assoc]

theorem scheduled_completion_and_open_search (s : System) :
    ¬ HelixHalts nativeSearchProblem ∧
    (∃ checkpoint, searchCheckpoint (tick (tick s)) = some checkpoint) ∧
    DirectedBreath s.a.received (tick (tick s)).a.received ∧
    DirectedBreath s.x.received (tick (tick s)).x.received ∧
    (tick (tick s)).a.received.linked =
      some (encodedSeed s.a.source s.a.payload) ∧
    (tick (tick s)).x.received.linked =
      some (encodedSeed s.x.source s.x.payload) := by
  have ha := worker_advance_handoff s.a
  have hx := worker_advance_handoff s.x
  cases h : s.nextA
  · simpa [tick, h] using
      (show ¬ HelixHalts nativeSearchProblem ∧
        (∃ checkpoint, searchCheckpoint (tick (tick s)) = some checkpoint) ∧
        DirectedBreath s.a.received (advanceWorker s.a).received ∧
        DirectedBreath s.x.received (advanceWorker s.x).received ∧
        (advanceWorker s.a).received.linked =
          some (encodedSeed s.a.source s.a.payload) ∧
        (advanceWorker s.x).received.linked =
          some (encodedSeed s.x.source s.x.payload) from
        ⟨native_search_never_halts,
          search_always_has_checkpoint (tick (tick s)),
          ha.1, hx.1, ha.2.2.2.1, hx.2.2.2.1⟩)
  · simpa [tick, h] using
      (show ¬ HelixHalts nativeSearchProblem ∧
        (∃ checkpoint, searchCheckpoint (tick (tick s)) = some checkpoint) ∧
        DirectedBreath s.a.received (advanceWorker s.a).received ∧
        DirectedBreath s.x.received (advanceWorker s.x).received ∧
        (advanceWorker s.a).received.linked =
          some (encodedSeed s.a.source s.a.payload) ∧
        (advanceWorker s.x).received.linked =
          some (encodedSeed s.x.source s.x.payload) from
        ⟨native_search_never_halts,
          search_always_has_checkpoint (tick (tick s)),
          ha.1, hx.1, ha.2.2.2.1, hx.2.2.2.1⟩)

#print axioms scheduled_completion_and_open_search
#print axioms search_performs_a_step_each_tick
#print axioms worker_result_enters_next_B3
#print axioms search_cannot_make_B6

end WoodenIdolScheduledHandoff
