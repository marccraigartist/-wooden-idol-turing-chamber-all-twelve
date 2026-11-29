import FoundationStoneTest16AF

/-!
# Two red controls for an active Turing / Wooden Idol unit

These are constraints on a proposed new active all-twelve `System`, not a
disproof of the existing certificate. The native two-counter instruction can
merge distinct states, and a universally increasing natural rank cannot have
an inhabited backward-stable source.
-/

namespace WoodenIdolTuringActiveRedControls

open FoundationStoneTest16AF

/-- A zero test from A=0 and a decrement from A=1 reach the same native core.
Thus the raw native step cannot by itself satisfy canonical B10 injectivity. -/
def collisionProgram : Program := [dec false 1 1]

def zeroCore : HState := helixStart (collisionProgram, (0, 0))
def oneCore : HState := helixStart (collisionProgram, (1, 0))

theorem zero_test_collision :
    zeroCore ≠ oneCore ∧
      hstep collisionProgram zeroCore = hstep collisionProgram oneCore := by
  decide

theorem raw_native_step_not_injective :
    ¬ (∀ x y : HState,
      hstep collisionProgram x = hstep collisionProgram y → x = y) := by
  intro hinj
  exact zero_test_collision.1 (hinj zeroCore oneCore zero_test_collision.2)

/-! ## A halted episode can seed a nonhalting next episode -/

/-- A=0 follows the zero branch, increments A once and halts. A=1 enters
the pc=1 increment loop after the initial decrement. -/
def flipProgram : Program :=
  [dec false 1 2, inc false 1, inc false 3, halt]

def firstStart : HState := helixStart (flipProgram, (0, 0))
def firstTerminal : HState := (hrun flipProgram 2 firstStart).getD firstStart
def nextProblem : Problem :=
  (flipProgram, (firstTerminal.bodyA.height, firstTerminal.bodyB.height))
def positiveStart : HState := helixStart (flipProgram, (1, 0))
def positiveStep : HState := (hstep flipProgram positiveStart).getD positiveStart

theorem first_episode_halts_and_releases_one :
    hrun flipProgram 2 firstStart = some firstTerminal ∧
      hstep flipProgram firstTerminal = none ∧
      (firstTerminal.bodyA.height, firstTerminal.bodyB.height) = (1, 0) ∧
      nextProblem = (flipProgram, (1, 0)) := by
  decide

theorem positive_entry_reaches_loop :
    hstep flipProgram positiveStart = some positiveStep ∧
      positiveStep.pc = 1 := by
  decide

theorem pc_one_step (h : HState) (hpc : h.pc = 1) :
    ∃ core, hstep flipProgram h = some core ∧ core.pc = 1 := by
  refine ⟨bset h 1 false (climb (bget h false)), ?_, ?_⟩
  · simp [hstep, fetch, flipProgram, hpc, inc]
  · simp [bset]

theorem pc_one_runs (h : HState) (hpc : h.pc = 1) (n : Nat) :
    ∃ core, hrun flipProgram n h = some core ∧ core.pc = 1 := by
  induction n generalizing h with
  | zero => exact ⟨h, rfl, hpc⟩
  | succ n ih =>
      obtain ⟨core, hstep_eq, hpc'⟩ := pc_one_step h hpc
      obtain ⟨last, hrun_eq, hpc''⟩ := ih core hpc'
      exact ⟨last, by simp [hrun, hstep_eq, hrun_eq], hpc''⟩

theorem positive_episode_keeps_running (n : Nat) :
    ∃ core, hrun flipProgram n positiveStart = some core := by
  cases n with
  | zero => exact ⟨positiveStart, rfl⟩
  | succ n =>
      obtain ⟨core, hrun_eq, _⟩ :=
        pc_one_runs positiveStep positive_entry_reaches_loop.2 n
      exact ⟨core, by simp [hrun, positive_entry_reaches_loop.1, hrun_eq]⟩

theorem positive_episode_does_not_halt :
    ¬ HelixHalts (flipProgram, (1, 0)) := by
  rintro ⟨n, hn⟩
  obtain ⟨core, hc⟩ := positive_episode_keeps_running n
  change hrun flipProgram n positiveStart = none at hn
  rw [hc] at hn
  cases hn

/-- The truth of `HelixHalts` for the *current episode* is not invariant when
the halted output is fed into the next episode. -/
theorem current_episode_halting_flips_at_handoff :
    HelixHalts (flipProgram, (0, 0)) ∧ ¬ HelixHalts nextProblem := by
  constructor
  · exact ⟨3, by decide⟩
  · rw [first_episode_halts_and_releases_one.2.2.2]
    exact positive_episode_does_not_halt

/-- A strict natural rank makes any inhabited, backward-stable subset
impossible: an inhabitant of least rank would require a smaller predecessor.
In particular, appending a finite log on *every* step cannot by itself supply
the B3 source of a new all-twelve system. -/
theorem strict_rank_rules_out_inhabited_backward_source
    {X : Type} (step : X → X) (rank : X → Nat)
    (strict : ∀ x, rank x < rank (step x)) :
    ¬ ∃ I : X → Prop,
      (∃ x, I x) ∧
        (∀ x, I x → ∃ y, I y ∧ step y = x) := by
  rintro ⟨I, ⟨x, hx⟩, back⟩
  have none_at_rank : ∀ n : Nat, ∀ z : X, rank z = n → ¬ I z := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro z hz hIz
        obtain ⟨y, hIy, hy⟩ := back z hIz
        have hlt : rank y < n := by
          calc
            rank y < rank (step y) := strict y
            _ = rank z := congrArg rank hy
            _ = n := hz
        exact (ih (rank y) hlt y rfl) hIy
  exact (none_at_rank (rank x) x rfl) hx

#print axioms zero_test_collision
#print axioms raw_native_step_not_injective
#print axioms current_episode_halting_flips_at_handoff
#print axioms strict_rank_rules_out_inhabited_backward_source

end WoodenIdolTuringActiveRedControls
