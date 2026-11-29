import WoodenIdolTuringBridgeB12

/-!
# A live B3 tick for the Wooden Idol × Turing Chamber bridge

This module extends the operational breath bridge. It executes one native
instruction at a time, retaining the core when the instruction is `halt`.
It does not decide whether an arbitrary running program will ever halt, and
does not claim the canonical all-twelve predicates.
-/

namespace WoodenIdolTuringLiveTick

open FoundationStoneTest16AF
open WoodenIdolTuringBridgePhase2
open WoodenIdolTuringBridgePhase2B
open WoodenIdolTuringBridgePhase2C

/-- A live making state must be at B3 and facing inward. -/
def AtB3 {p : Program} (s : BreathState p) : Prop :=
  s.chamber.frame.station = B3 ∧ s.chamber.frame.direction = .inward

/-- A running machine remains at B3 with its new native core and an honest
route mark. Its received seed has been consumed by intake. -/
def runningState {p : Program} (s : BreathState p) (core : HState) :
    BreathState p where
  chamber := advanceState s.chamber core B3 .inward
  linked := none
  linked_honest := trivial

/-- `inl` means another running B3 checkpoint; `inr` means B6 completion.
The B6 branch retains the *pre-halt* core, which `hrun = none` would erase. -/
def makeTick {p : Program} (s : BreathState p) (_atB3 : AtB3 s) :
    Sum (BreathState p) (BreathState p) :=
  match hstep p s.chamber.core with
  | some core => .inl (runningState s core)
  | none => .inr (completeState s s.chamber.core)

theorem makeTick_running {p : Program} (s : BreathState p) (core : HState)
    (hs : AtB3 s) (h : hstep p s.chamber.core = some core) :
    makeTick s hs = .inl (runningState s core) := by
  simp [makeTick, h]

theorem makeTick_halted {p : Program} (s : BreathState p)
    (hs : AtB3 s) (h : hstep p s.chamber.core = none) :
    makeTick s hs = .inr (completeState s s.chamber.core) := by
  simp [makeTick, h]

/-- One running tick is exactly one native helix instruction. -/
theorem running_tick_projects {p : Program} (s : BreathState p) (core : HState)
    (_hs : AtB3 s) (h : hstep p s.chamber.core = some core) :
    hrun p 1 s.chamber.core = some (runningState s core).chamber.core ∧
      (runningState s core).chamber.frame.station = B3 ∧
      (runningState s core).chamber.frame.source = s.chamber.frame.source := by
  refine ⟨?_, rfl, rfl⟩
  simp [hrun, runningState, advanceState, h]

/-- This is a witnessed output packet, not a conjecture that the input halts. -/
structure HaltResidue (p : Program) where
  source : Nat
  terminal : HState
  stopped : hstep p terminal = none
  seed : LinkedSeed
  seed_source : seed.source = source
  seed_A : seed.bodyA = terminal.bodyA.height
  seed_B : seed.bodyB = terminal.bodyB.height

def residueOf {p : Program} (s : BreathState p)
    (_hs : AtB3 s) (h : hstep p s.chamber.core = none) : HaltResidue p where
  source := s.chamber.frame.source
  terminal := s.chamber.core
  stopped := h
  seed := outputSeed s.chamber
  seed_source := rfl
  seed_A := rfl
  seed_B := rfl

/-- A valid halt goes through B6, B9 and B12, then installs its actual output
heights as the next B3 starting core. The program remains the same `p`. -/
def haltReception {p : Program} (s : BreathState p)
    (_hs : AtB3 s) (_h : hstep p s.chamber.core = none) : BreathState p :=
  receiveState (releaseBreathState (completeState s s.chamber.core))

def nextIntake {p : Program} (s : BreathState p)
    (hs : AtB3 s) (h : hstep p s.chamber.core = none) : BreathState p :=
  intakeState (haltReception s hs h) (residueOf s hs h).seed

theorem halted_core_preserved {p : Program} (s : BreathState p)
    (hs : AtB3 s) (h : hstep p s.chamber.core = none) :
    (completeState s s.chamber.core).chamber.core = s.chamber.core ∧
      (haltReception s hs h).chamber.core = s.chamber.core := by
  exact ⟨rfl, rfl⟩

theorem halt_reception_and_next_intake {p : Program} (s : BreathState p)
    (hs : AtB3 s) (h : hstep p s.chamber.core = none) :
    (haltReception s hs h).linked = some (residueOf s hs h).seed ∧
      DirectedIntake (haltReception s hs h) (nextIntake s hs h) ∧
      (nextIntake s hs h).chamber.core = seedStart p (residueOf s hs h).seed := by
  exact ⟨rfl, ⟨rfl, rfl, outputSeed s.chamber, rfl, rfl⟩, rfl⟩

/-- A callable combined turn: `inl` is a live B3 checkpoint; `inr` exposes
the B12 receipt and the next B3 intake after a witnessed native halt. -/
def cycleTick {p : Program} (s : BreathState p) (hs : AtB3 s) :
    Sum (BreathState p) (BreathState p × BreathState p) :=
  match h : hstep p s.chamber.core with
  | some core => .inl (runningState s core)
  | none => .inr (haltReception s hs h, nextIntake s hs h)

/-- Run a fixed number of native `hstep` probes, including the probe that
detects a halt. A halt makes a new received-seed turn; no finite fuel count
is interpreted as nonhalting. -/
def cycleRun {p : Program} :
    (fuel : Nat) → (s : BreathState p) → AtB3 s → BreathState p
  | 0, s, _ => s
  | fuel + 1, s, hs =>
      match h : hstep p s.chamber.core with
      | some core =>
          cycleRun fuel (runningState s core) (by exact ⟨rfl, rfl⟩)
      | none =>
          cycleRun fuel (nextIntake s hs h) (by exact ⟨rfl, rfl⟩)

/-! ## A small B13-like memory stem: write, read, then intake -/

/-- Historical halted output packets from this same program. This operational
record is not a proof of the separate SFVFS B13 predicate. -/
structure Stem (p : Program) where
  history : List (HaltResidue p)

def emptyStem (p : Program) : Stem p := ⟨[]⟩

def store (stem : Stem p) (packet : HaltResidue p) : Stem p :=
  ⟨packet :: stem.history⟩

def readNewest (stem : Stem p) : Option LinkedSeed :=
  stem.history.head?.map (fun packet => packet.seed)

theorem read_after_store (stem : Stem p) (packet : HaltResidue p) :
    readNewest (store stem packet) = some packet.seed := rfl

theorem empty_stem_has_no_seed (p : Program) :
    readNewest (emptyStem p) = none := rfl

/-- An absent memory read produces no intake. -/
def readIntake {p : Program} (received : BreathState p) (stem : Stem p) :
    Option (BreathState p) :=
  (readNewest stem).map (intakeState received)

theorem empty_stem_cannot_intake (received : BreathState p) :
    readIntake received (emptyStem p) = none := rfl

theorem stored_stem_can_intake (received : BreathState p)
    (stem : Stem p) (packet : HaltResidue p) :
    readIntake received (store stem packet) =
      some (intakeState received packet.seed) := rfl

/-- The read after a write is total by proof, so there is no fallback seed. -/
def readStored (stem : Stem p) (packet : HaltResidue p) : LinkedSeed :=
  match h : readNewest (store stem packet) with
  | some seed => seed
  | none => False.elim (by
      have hw := read_after_store stem packet
      rw [h] at hw
      cases hw)

theorem readStored_eq_packet (stem : Stem p) (packet : HaltResidue p) :
    readStored stem packet = packet.seed := rfl

/-- The next B3 core is initialized from a read of the *stored* halt packet.
The just-written packet is necessarily the head of the stem history. -/
def memoryIntake {p : Program} (s : BreathState p) (hs : AtB3 s)
    (h : hstep p s.chamber.core = none) (stem : Stem p) : BreathState p :=
  let packet := residueOf s hs h
  intakeState (haltReception s hs h) (readStored stem packet)

theorem stored_packet_initializes_next_core {p : Program}
    (s : BreathState p) (hs : AtB3 s)
    (h : hstep p s.chamber.core = none) (stem : Stem p) :
    readNewest (store stem (residueOf s hs h)) = some (residueOf s hs h).seed ∧
      DirectedIntake (haltReception s hs h) (memoryIntake s hs h stem) ∧
      (memoryIntake s hs h stem).chamber.core =
        seedStart p (residueOf s hs h).seed := by
  exact ⟨rfl, ⟨rfl, rfl, outputSeed s.chamber, rfl, rfl⟩, rfl⟩

/-- Fuel counts native probes. A halted probe stores a packet before reading
it to initialize the next turn. Running probes leave memory unchanged. -/
def cycleRunStem {p : Program} :
    (fuel : Nat) → (s : BreathState p) → AtB3 s → Stem p → BreathState p × Stem p
  | 0, s, _, stem => (s, stem)
  | fuel + 1, s, hs, stem =>
      match h : hstep p s.chamber.core with
      | some core =>
          cycleRunStem fuel (runningState s core) (by exact ⟨rfl, rfl⟩) stem
      | none =>
          cycleRunStem fuel (memoryIntake s hs h stem) (by exact ⟨rfl, rfl⟩)
            (store stem (residueOf s hs h))

theorem cycleRunStem_running {p : Program} (n : Nat)
    (s : BreathState p) (hs : AtB3 s) (stem : Stem p) (core : HState)
    (h : hstep p s.chamber.core = some core) :
    cycleRunStem (n + 1) s hs stem =
      cycleRunStem n (runningState s core) (by exact ⟨rfl, rfl⟩) stem := by
  simp only [cycleRunStem]
  split <;> simp_all

theorem cycleRunStem_halted {p : Program} (n : Nat)
    (s : BreathState p) (hs : AtB3 s) (stem : Stem p)
    (h : hstep p s.chamber.core = none) :
    cycleRunStem (n + 1) s hs stem =
      cycleRunStem n (memoryIntake s hs h stem) (by exact ⟨rfl, rfl⟩)
        (store stem (residueOf s hs h)) := by
  simp only [cycleRunStem]
  split <;> simp_all

/-- Any witnessed finite native run ending at `terminal` produces exactly one
new halt packet, and the immediately following B3 core reads its two heights.
This says nothing about an input for which no halted run is witnessed. -/
theorem witnessed_run_halts_and_passes_forward {p : Program} (n : Nat)
    (s : BreathState p) (hs : AtB3 s) (stem : Stem p) (terminal : HState)
    (hprefix : hrun p n s.chamber.core = some terminal)
    (hhalt : hstep p terminal = none) :
    ∃ packet : HaltResidue p,
      (cycleRunStem (n + 1) s hs stem).2.history = packet :: stem.history ∧
      packet.terminal = terminal ∧
      packet.seed.bodyA = terminal.bodyA.height ∧
      packet.seed.bodyB = terminal.bodyB.height ∧
      (cycleRunStem (n + 1) s hs stem).1.chamber.core = seedStart p packet.seed ∧
      AtB3 (cycleRunStem (n + 1) s hs stem).1 := by
  induction n generalizing s stem with
  | zero =>
      have ht : s.chamber.core = terminal := by simpa [hrun] using hprefix
      subst terminal
      rw [cycleRunStem_halted 0 s hs stem hhalt]
      refine ⟨residueOf s hs hhalt, ?_, rfl, rfl, rfl, rfl, ?_⟩
      · rfl
      · exact ⟨rfl, rfl⟩
  | succ n ih =>
      cases hstep_eq : hstep p s.chamber.core with
      | none => simp [hrun, hstep_eq] at hprefix
      | some core =>
          have hp : hrun p n core = some terminal := by
            simpa [hrun, hstep_eq] using hprefix
          have hnext := ih (runningState s core) (by exact ⟨rfl, rfl⟩)
            stem hp
          rw [cycleRunStem_running (n + 1) s hs stem core hstep_eq]
          exact hnext

/-! ## Finite, checkable seed-dependent example -/

/-- If A is positive, decrement A and halt. If A is zero, increment B and
halt. Both runs finish, but they leave different seeds for the next turn. -/
def branchProgram : Program :=
  [dec false 1 2, halt, inc true 3, halt]

def sourceSeed (a b : Nat) : LinkedSeed := ⟨7, a, b⟩

def startCore (a b : Nat) : HState :=
  seedStart branchProgram (sourceSeed a b)

def zeroTerminal : HState :=
  (hrun branchProgram 2 (startCore 0 0)).getD (startCore 0 0)

def positiveTerminal : HState :=
  (hrun branchProgram 1 (startCore 1 0)).getD (startCore 1 0)

theorem zero_branch_halts :
    hrun branchProgram 2 (startCore 0 0) = some zeroTerminal ∧
      hstep branchProgram zeroTerminal = none ∧
      (zeroTerminal.bodyA.height, zeroTerminal.bodyB.height) = (0, 1) := by
  decide

theorem positive_branch_halts :
    hrun branchProgram 1 (startCore 1 0) = some positiveTerminal ∧
      hstep branchProgram positiveTerminal = none ∧
      (positiveTerminal.bodyA.height, positiveTerminal.bodyB.height) = (0, 0) := by
  decide

def zeroAtB3 : BreathState branchProgram :=
  intakeState
    (breathAt branchProgram (startCore 0 0) B12 .outward (sourceSeed 0 0))
    (sourceSeed 0 0)

def zeroStep1Core : HState :=
  (hstep branchProgram zeroAtB3.chamber.core).getD zeroAtB3.chamber.core

def zeroAtStep1 : BreathState branchProgram :=
  runningState zeroAtB3 zeroStep1Core

def zeroStep2Core : HState :=
  (hstep branchProgram zeroAtStep1.chamber.core).getD zeroAtStep1.chamber.core

def zeroAtHalt : BreathState branchProgram :=
  runningState zeroAtStep1 zeroStep2Core

/-- Both B3 steps are produced by `makeTick`; the third tick observes the
native halt and enters B6 with the very same terminal core. -/
theorem zero_live_path :
    makeTick zeroAtB3 (by exact ⟨rfl, rfl⟩) = .inl zeroAtStep1 ∧
      makeTick zeroAtStep1 (by exact ⟨rfl, rfl⟩) = .inl zeroAtHalt ∧
      makeTick zeroAtHalt (by exact ⟨rfl, rfl⟩) =
        .inr (completeState zeroAtHalt zeroAtHalt.chamber.core) ∧
      hrun branchProgram 2 zeroAtB3.chamber.core = some zeroAtHalt.chamber.core := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact makeTick_running zeroAtB3 zeroStep1Core (by exact ⟨rfl, rfl⟩) (by decide)
  · exact makeTick_running zeroAtStep1 zeroStep2Core (by exact ⟨rfl, rfl⟩) (by decide)
  · exact makeTick_halted zeroAtHalt (by exact ⟨rfl, rfl⟩) (by decide)
  · decide

/-- The first halted output has B=1; its next intake begins with B=1, and
the *next run* changes it to B=2. The first output is genuinely read. -/
theorem seed_changes_next_turn :
    (residueOf zeroAtHalt (by exact ⟨rfl, rfl⟩) (by decide)).seed.bodyB = 1 ∧
      ((nextIntake zeroAtHalt (by exact ⟨rfl, rfl⟩) (by decide)).chamber.core.bodyB.height) = 1 ∧
      (hrun branchProgram 2 (nextIntake zeroAtHalt (by exact ⟨rfl, rfl⟩) (by decide)).chamber.core).map
        (fun core => core.bodyB.height) = some 2 := by
  decide

/-- Disable the carried B=1 seed and restart from B=0. The next native run
then yields B=1 instead of B=2, isolating the causal effect of reception. -/
theorem receipt_changes_next_output :
    (hrun branchProgram 2
      (nextIntake zeroAtHalt (by exact ⟨rfl, rfl⟩) (by decide)).chamber.core).map
        (fun core => core.bodyB.height) = some 2 ∧
      (hrun branchProgram 2 (startCore 0 0)).map
        (fun core => core.bodyB.height) = some 1 := by
  decide

/-- Three ticks complete the first turn; three more complete the next turn.
The received B=1 seed makes the final B3 starting height equal to B=2. -/
theorem six_ticks_two_halted_turns :
    (cycleRun 6 zeroAtB3 (by exact ⟨rfl, rfl⟩)).chamber.core.bodyB.height = 2 := by
  decide

/-- Two halted turns produce two stored packets. The newest packet contains
B=2, and the next native core read that same height from the stem. -/
theorem six_probes_two_stored_outputs :
    let result := cycleRunStem 6 zeroAtB3 (by exact ⟨rfl, rfl⟩)
      (emptyStem branchProgram)
    result.2.history.length = 2 ∧
      (readNewest result.2).map (fun seed => seed.bodyB) = some 2 ∧
      result.1.chamber.core.bodyB.height = 2 := by
  decide

/-! ## A known running control, without a general nonhalting classifier -/

def loopProgram : Program := [inc false 0]

theorem loop_step (h : HState) (hpc : h.pc = 0) :
    ∃ core, hstep loopProgram h = some core ∧ core.pc = 0 := by
  refine ⟨bset h 0 false (climb (bget h false)), ?_, ?_⟩
  · simp [hstep, fetch, loopProgram, hpc, inc]
  · simp [bset]

/-- This particular program keeps an honest running core at every finite
number of steps. It makes no claim about arbitrary programs. -/
theorem loop_run_continues (h : HState) (hpc : h.pc = 0) (n : Nat) :
    ∃ core, hrun loopProgram n h = some core ∧ core.pc = 0 := by
  induction n generalizing h with
  | zero => exact ⟨h, rfl, hpc⟩
  | succ n ih =>
      obtain ⟨core, hstep, hpc'⟩ := loop_step h hpc
      obtain ⟨final, hrun', hpc''⟩ := ih core hpc'
      exact ⟨final, by simp [hrun, hstep, hrun'], hpc''⟩

/-- Every finite probe of this known loop stays at B3 and leaves the stem
unchanged: the combined driver does not manufacture a halt receipt. -/
theorem loop_cycle_no_receipt (fuel : Nat)
    (s : BreathState loopProgram) (hs : AtB3 s)
    (hpc : s.chamber.core.pc = 0) (stem : Stem loopProgram) :
    (cycleRunStem fuel s hs stem).2.history = stem.history ∧
      AtB3 (cycleRunStem fuel s hs stem).1 ∧
      (cycleRunStem fuel s hs stem).1.chamber.core.pc = 0 := by
  induction fuel generalizing s stem with
  | zero => exact ⟨rfl, hs, hpc⟩
  | succ n ih =>
      obtain ⟨core, hstep_eq, hcore⟩ := loop_step s.chamber.core hpc
      have hnext := ih (runningState s core) (by exact ⟨rfl, rfl⟩)
        hcore stem
      have hdriver : cycleRunStem (n + 1) s hs stem =
          cycleRunStem n (runningState s core) (by exact ⟨rfl, rfl⟩) stem := by
        simp only [cycleRunStem]
        split <;> simp_all
      rw [hdriver]
      exact hnext

def loopSeed : LinkedSeed := ⟨7, 0, 0⟩

def loopAtB3 : BreathState loopProgram :=
  intakeState
    (breathAt loopProgram (seedStart loopProgram loopSeed) B12 .outward loopSeed)
    loopSeed

theorem loop_stem_is_empty_for_every_fuel (fuel : Nat) :
    let result := cycleRunStem fuel loopAtB3 (by exact ⟨rfl, rfl⟩)
      (emptyStem loopProgram)
    result.2.history = [] ∧ AtB3 result.1 := by
  have h := loop_cycle_no_receipt fuel loopAtB3 (by exact ⟨rfl, rfl⟩)
    (by rfl) (emptyStem loopProgram)
  exact ⟨h.1, h.2.1⟩

theorem twelve_running_ticks :
    (cycleRun 12 loopAtB3 (by exact ⟨rfl, rfl⟩)).chamber.frame.station = B3 ∧
      (cycleRun 12 loopAtB3 (by exact ⟨rfl, rfl⟩)).chamber.core.bodyA.height = 12 := by
  decide

#print axioms makeTick_running
#print axioms zero_live_path
#print axioms halt_reception_and_next_intake
#print axioms stored_packet_initializes_next_core
#print axioms empty_stem_cannot_intake
#print axioms readStored_eq_packet
#print axioms receipt_changes_next_output
#print axioms six_probes_two_stored_outputs
#print axioms witnessed_run_halts_and_passes_forward
#print axioms loop_run_continues
#print axioms loop_stem_is_empty_for_every_fuel
#print axioms twelve_running_ticks

end WoodenIdolTuringLiveTick
