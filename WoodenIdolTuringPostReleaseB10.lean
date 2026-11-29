import WoodenIdolTuringThreeAxisUnit

/-!
# A phase-indexed B9 result and B10 reopening

The native machine runs before this boundary. A B9 result is emitted only
from an observed `finished` window. B10 here is a *separate* operation on
released results: it preserves the finite A/X receipt and exposes further
candidate seeds. B12 selection and intake remain separate operations.

This local B10-shaped theorem is not `canonicalB10` for the earlier common
`System.step`; that predicate also constrains the native active transition.
-/

namespace WoodenIdolTuringPostReleaseB10

open FoundationStoneTest16AF
open WoodenIdolTuringBridgePhase2B
open WoodenIdolTuringThreeAxisUnit

/-- A finite result with the two actual B13 receipts, provenance and a
counter for the external possibility-generating operation. -/
structure Released where
  site : Nat
  source : Nat
  turn : Nat
  origin : Axis
  pair : Receipt × Receipt
  openness : Nat
deriving DecidableEq, Repr

/-- A paused window does not produce a result. -/
def releaseAtB9 {p : Program} (u : UnitState p) (w : WindowOutcome) :
    Option Released :=
  match w with
  | .paused _ => none
  | .finished terminal =>
      (readPair (publishAtB13 u (.finished terminal)) u.mainAxis).map fun pair =>
      { site := u.site, source := u.source, turn := u.turn,
             origin := u.mainAxis,
             pair := pair,
             openness := 0 }

theorem pause_does_not_release {p : Program} (u : UnitState p) (h : HState) :
    releaseAtB9 u (.paused h) = none := rfl

/-- When there is an actual finite halt witness, the B9 output contains
exactly the two A/X receipts that B14 subsequently routes. -/
theorem witnessed_B9_result {p : Program} (u : UnitState p) (n : Nat)
    (terminal : HState) (hrun : hrun p n u.core = some terminal)
    (hhalt : hstep p terminal = none) :
    releaseAtB9 u (runWindow p (n + 1) u.core) =
      some { site := u.site, source := u.source, turn := u.turn,
             origin := u.mainAxis,
             pair := (receipt u (.finished terminal) .A,
                      receipt u (.finished terminal) .X),
             openness := 0 } ∧
    readPair (routeAtB14 u (.finished terminal)) (crossAxis u.mainAxis) =
      some (receipt u (.finished terminal) .A,
            receipt u (.finished terminal) .X) := by
  constructor
  · rw [window_finishes_after_witness n u.core terminal hrun hhalt]
    simp [releaseAtB9,source_reads_both]
  · exact destination_reads_both u (.finished terminal)

/-- A packet produced from a window implies a finite halt witness. In
particular no fuel exhaustion can produce one. Its A/X fields are the
receipts read from the B13 memory and subsequently from B14's destination. -/
theorem released_implies_witness {p : Program} (u : UnitState p)
    (fuel : Nat) (r : Released)
    (hrelease : releaseAtB9 u (runWindow p fuel u.core) = some r) :
    ∃ n terminal, n < fuel ∧
      runWindow p fuel u.core = .finished terminal ∧
      hrun p n u.core = some terminal ∧
      hstep p terminal = none ∧
      r.site = u.site ∧
      r.turn = u.turn ∧
      r.origin = u.mainAxis ∧
      r.source = u.source ∧
      r.pair = (receipt u (.finished terminal) .A,
                receipt u (.finished terminal) .X) ∧
      readPair (routeAtB14 u (.finished terminal)) (crossAxis u.mainAxis) =
        some r.pair := by
  cases hw : runWindow p fuel u.core with
  | paused core =>
      simp [releaseAtB9, hw] at hrelease
  | finished terminal =>
      obtain ⟨n,hn,hsteps,hhalt⟩ := finished_sound p fuel u.core terminal hw
      have hrpair : r.pair = (receipt u (.finished terminal) .A,
                            receipt u (.finished terminal) .X) := by
        simp [releaseAtB9,hw,source_reads_both] at hrelease
        cases hrelease
        rfl
      have hrsource : r.source = u.source := by
        simp [releaseAtB9,hw,source_reads_both] at hrelease
        cases hrelease
        rfl
      have hrsite : r.site = u.site := by
        simp [releaseAtB9,hw,source_reads_both] at hrelease
        cases hrelease
        rfl
      have hrturn : r.turn = u.turn := by
        simp [releaseAtB9,hw,source_reads_both] at hrelease
        cases hrelease
        rfl
      have hrorigin : r.origin = u.mainAxis := by
        simp [releaseAtB9,hw,source_reads_both] at hrelease
        cases hrelease
        rfl
      refine ⟨n,terminal,hn,rfl,hsteps,hhalt,
              hrsite,hrturn,hrorigin,hrsource,hrpair,?_⟩
      rw [hrpair]
      exact destination_reads_both u (.finished terminal)

/-- This is a step *on already released results*. It does not call the
native machine and does not turn a paused window into a halted one. -/
def openAtB10 (r : Released) : Released :=
  { r with openness := r.openness + 1 }

theorem B10_preserves_result (r : Released) :
    (openAtB10 r).pair = r.pair ∧
    (openAtB10 r).source = r.source ∧
    (openAtB10 r).site = r.site ∧
    (openAtB10 r).origin = r.origin := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem B10_injective : Function.Injective openAtB10 := by
  intro r s h
  cases r with
  | mk site source turn origin pair openness =>
    cases s with
    | mk site' source' turn' origin' pair' openness' =>
      simp only [openAtB10, Released.mk.injEq] at h ⊢
      rcases h with ⟨hsite, hsource, hturn, horigin, hpair, hopen⟩
      exact ⟨hsite,hsource,hturn,horigin,hpair,by omega⟩

/-- Every natural choice is a candidate; zero carries the exact released
A/X heights. The other choices are distinct possible B heights. No choice
is installed as a next B3 core by this B10 operation. -/
def candidateSeed (r : Released) (choice : Nat) : LinkedSeed :=
  ⟨r.source, r.pair.1.body.height, r.pair.2.body.height + choice⟩

theorem zero_choice_carries_result (r : Released) :
    candidateSeed r 0 =
      ⟨r.source, r.pair.1.body.height, r.pair.2.body.height⟩ := by
  simp [candidateSeed]

theorem candidate_seeds_distinct (r : Released) :
    Function.Injective (candidateSeed r) := by
  intro i j h
  have hb := congrArg LinkedSeed.bodyB h
  simp only [candidateSeed] at hb
  omega

/-- At each finite B10 stage only the choices up to `openness` have been
exposed. B9's exact carried result is choice zero. -/
def available (r : Released) (choice : Nat) : Prop := choice ≤ r.openness

theorem B9_has_zero_choice (r : Released) : available r 0 := by
  simp [available]

theorem B10_retains_choices (r : Released) (choice : Nat)
    (h : available r choice) : available (openAtB10 r) choice := by
  simp only [available,openAtB10] at *
  omega

theorem B10_opens_new_choice (r : Released) :
    ¬ available r (r.openness + 1) ∧
      available (openAtB10 r) (r.openness + 1) := by
  simp [available,openAtB10]

theorem B10_openness_after_turns (r : Released) (n : Nat) :
    ((openAtB10^[n]) r).openness = r.openness + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply']
      simp [openAtB10, ih]
      omega

/-- For each finite bound, sufficiently many B10 turns open a distinct
candidate beyond it; no single finite turn is declared infinite. -/
theorem unbounded_possible_seeds (r : Released) (bound : Nat) :
    ∃ n choice, bound < choice ∧
      available ((openAtB10^[n]) r) choice ∧
      candidateSeed ((openAtB10^[n]) r) choice ≠
        candidateSeed ((openAtB10^[n]) r) 0 := by
  refine ⟨bound + 1, bound + 1, by omega, ?_, ?_⟩
  · simp only [available]
    have h := B10_openness_after_turns r (bound + 1)
    omega
  · intro heq
    have hc := candidate_seeds_distinct ((openAtB10^[bound + 1]) r) heq
    omega

theorem B10_preserves_every_candidate (r : Released) (choice : Nat) :
    candidateSeed (openAtB10 r) choice = candidateSeed r choice := rfl

/-- B12 is a *choice*: it takes a candidate and installs a concrete core.
The opening operation alone cannot select or run it. -/
def selectAtB12 (p : Program) (r : Released) (choice : Nat) : Option HState :=
  if choice ≤ r.openness then some (seedStart p (candidateSeed r choice))
  else none

theorem B12_zero_reception (p : Program) (r : Released) :
    selectAtB12 p r 0 =
      some (seedStart p ⟨r.source, r.pair.1.body.height,
                          r.pair.2.body.height⟩) := by
  simp [selectAtB12, zero_choice_carries_result]

/-- B11 accepts an observed fact about the *current* native run and its
two validated A/X receipts. It does not assert that a new run will halt. -/
def B11AcceptsCurrent {p : Program} (u : UnitState p) (fuel : Nat)
    (r : Released) : Prop :=
  ∃ n terminal, n < fuel ∧
    runWindow p fuel u.core = .finished terminal ∧
    hrun p n u.core = some terminal ∧
    hstep p terminal = none ∧
    r.site = u.site ∧
    r.turn = u.turn ∧
    r.origin = u.mainAxis ∧
    r.source = u.source ∧
    r.pair = (receipt u (.finished terminal) .A,
              receipt u (.finished terminal) .X) ∧
    readPair (routeAtB14 u (.finished terminal)) (crossAxis u.mainAxis) =
      some r.pair

theorem B11_accepts_witness_after_B10 {p : Program} (u : UnitState p)
    (fuel : Nat) (r : Released)
    (hrelease : releaseAtB9 u (runWindow p fuel u.core) = some r) :
    B11AcceptsCurrent u fuel (openAtB10 r) := by
  simpa [B11AcceptsCurrent, openAtB10] using
    released_implies_witness u fuel r hrelease

/-- Choosing the exact carry at B12 installs precisely the fresh native
core which the proved three-axis `nextUnit` reads from the B14 destination. -/
theorem B12_zero_matches_next_unit {p : Program} (u : UnitState p)
    (fuel : Nat) (r : Released)
    (hrelease : releaseAtB9 u (runWindow p fuel u.core) = some r) :
    selectAtB12 p (openAtB10 r) 0 =
      (nextUnit fuel u).map (fun v => v.core) := by
  obtain ⟨n,terminal,hn,hw,hsteps,hhalt,_hsite,_hturn,_horigin,
          hsource,hpair,hread⟩ :=
    released_implies_witness u fuel r hrelease
  obtain ⟨next,hnext,hcore,_⟩ := next_unit_reads_route fuel u
  rw [hw] at hcore
  rw [B12_zero_reception, hnext]
  simp [openAtB10, hsource, hpair, hcore, expectedCore, receipt,
    windowCore, windowPhase]

/-! ## A typed route through the four external stages -/

/-- A B9 packet can be constructed only with evidence that the finite
window produced this very released result. -/
structure B9Packet (p : Program) (u : UnitState p) (fuel : Nat) where
  result : Released
  produced : releaseAtB9 u (runWindow p fuel u.core) = some result

/-- B10 receives the B9 packet and applies the injective external opening. -/
structure B10Packet (p : Program) (u : UnitState p) (fuel : Nat) where
  prior : B9Packet p u fuel
  result : Released
  opened : result = openAtB10 prior.result

def openPacket {p : Program} {u : UnitState p} {fuel : Nat}
    (packet : B9Packet p u fuel) : B10Packet p u fuel :=
  ⟨packet, openAtB10 packet.result, rfl⟩

/-- B11 records acceptance of the original finite halt witness. -/
structure B11Packet (p : Program) (u : UnitState p) (fuel : Nat) where
  prior : B10Packet p u fuel
  accepts : B11AcceptsCurrent u fuel prior.result

def acceptPacket {p : Program} {u : UnitState p} {fuel : Nat}
    (packet : B10Packet p u fuel) : B11Packet p u fuel := by
  refine ⟨packet, ?_⟩
  rw [packet.opened]
  exact B11_accepts_witness_after_B10 u fuel packet.prior.result
    packet.prior.produced

/-- B12 is the first stage that actually chooses and installs a seed.
An unavailable choice returns no core. -/
def receivePacket {p : Program} {u : UnitState p} {fuel : Nat}
    (packet : B11Packet p u fuel) (choice : Nat) : Option HState :=
  selectAtB12 p packet.prior.result choice

theorem typed_zero_reception_matches_next_unit {p : Program}
    {u : UnitState p} {fuel : Nat} (packet : B9Packet p u fuel) :
    receivePacket (acceptPacket (openPacket packet)) 0 =
      (nextUnit fuel u).map (fun next => next.core) := by
  exact B12_zero_matches_next_unit u fuel packet.result packet.produced

#print axioms witnessed_B9_result
#print axioms released_implies_witness
#print axioms B10_injective
#print axioms candidate_seeds_distinct
#print axioms B10_opens_new_choice
#print axioms unbounded_possible_seeds
#print axioms B11_accepts_witness_after_B10
#print axioms B12_zero_reception
#print axioms B12_zero_matches_next_unit
#print axioms typed_zero_reception_matches_next_unit

end WoodenIdolTuringPostReleaseB10
