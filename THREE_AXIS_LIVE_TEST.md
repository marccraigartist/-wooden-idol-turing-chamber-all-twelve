# Live three-axis Turing handoff — proof record

This test runs **one active two-body program per temporal unit** at a fixed
site. A unit has X, Y and Z axes, with separate A and X exterior memory
histories on each axis: six addressable histories in total. The current main
axis publishes its A/X pair; B14 routes that pair to the next axis at the
same site (X→Y→Z→X). The next unit reads that routed pair. The other axis's
histories remain separate. The local poles are the six unit vectors ±X, ±Y,
±Z; the seat adapter reproduces the marked B12/B6 and B3/B9 anchor positions.

## What Lean checks

| Situation | Result |
| --- | --- |
| A finite window reaches a native halt | `finished_sound` supplies a finite `hrun` witness and a terminal `hstep = none`. `witnessed_halt_to_next_axis` writes the A/X output and starts a **new run of the same program** from its heights. |
| Fuel expires first | `paused_sound` identifies the exact `hrun` checkpoint. `paused_core_resumes` carries the complete `HState`: pc, both heights and both seats. It makes no claim that the program never halts. |
| Three successive units | The main axis returns to X. A concrete run yields B=0→1→2→3 through X→Y→Z→X; all six exterior histories are nonempty. |
| B13 source pair removed before routing | `cut_B13_blocks_B14` proves the B14 operation cannot proceed without reading the stored A/X pair. With no B14 copy, the initially empty destination cannot be read (`missing_b14_blocks_read`). A received value changes the following output compared with a receipt-disabled control. |
| Incorrect or duplicated A/X receipt | The reader rejects a pairwise source mismatch and a duplicated A-face record in the X slot. The fresh route supplies the current unit's records. |
| Known looping program | Each finite window is paused with a real checkpoint; it does not generate a false finished receipt. |

The definitions and theorems are in `WoodenIdolTuringThreeAxisUnit.lean`.
`WoodenIdolTuringThreeAxisAnchors.lean` checks local unit-sphere and seat
geometry. Both are Lean 4 files, checked without `sorryAx`.

## Canonical B-constraint boundary

The original all-twelve certificate concerns `finalSystem` and its different
step. The earlier `WoodenIdolTuringLiveTick.lean` separately proves a live
B3→B6→B9→B12→B3 operational slice. This sphere test builds a new state and
step with six B13-like histories and a typed, same-site B14 handoff. It does **not**
prove the original canonical B1–B12 predicates on the active sphere. Its
local geometry follows the MAX3 axis/anchor pattern but does not import the
full MAX3 physical site and contact graph. No physical K-energy quantity is
defined.

There is a proved obstruction for this **whole-unit** step at fixed fuel 1:
`active_B10_collision` gives two different sphere states with the same
`nextUnitTotal 1` successor, whereas the existing canonical B10 requires
injectivity of its single global `System.step`. Thus that total step **cannot**
receive the existing all-twelve certificate. The collision happens during an
active native transition; it does **not** decide whether a separate B10
operation on an already released B9 result is injective.
The separate `WoodenIdolTuringActiveRedControls.lean` proves that a strictly growing
finite log prevents an inhabited backward-stable B3 source, and that a
halted episode can seed a nonhalting one. These are controls for a future
redesign, not objections to the finished/paused handoff result.

`WoodenIdolTuringReversibleTapeProbe.lean` explores one possible repair:
a reversible, integer-indexed tape with an inverse step, a backward-stable
immutable anchor, and the first two cells linked to native counter steps.
It is a probe, not a B1–B12 certificate or the completed sphere machine.

## B9 result to B10 possibility

`WoodenIdolTuringPostReleaseB10.lean` models the OUTSIDE/OUTSIDE interval as
separate stages. Only a `finished` native window emits a B9 result; Lean
recovers a finite halt witness for every result emitted by that window.
The B10 operation acts on that **released result**, preserving its two-body
receipts and provenance. It is injective on the result carrier, preserves
already available choices, and makes a new choice available each turn.
At any finite turn there are finitely many exposed choices; across arbitrarily
many turns their number is unbounded. Choice zero carries the exact A/X
output into the existing B14 read and B12 next-unit intake. The typed
`B9Packet → B10Packet → B11Packet` path requires evidence that the finite
window produced its B9 packet; `typed_zero_reception_matches_next_unit`
checks its B12 choice-zero reception against the active next unit. B11 accepts
the witnessed halt of the **current** run; it does not predict the next run's halt.

The optional nonzero candidate rule (`B.height + choice`) is an explicit
design choice for a possible new input, not a consequence of the native
machine or a physical K-energy law. These are local phase-indexed theorems,
not the old `canonicalB10` predicate for a single global step, nor an
all-twelve certificate for the live sphere. The OUTSIDE/OUTSIDE label is the
intended SFVFS interpretation of these stages; the quadrant geometry itself
is not proved by this module.

## Recheck

With the repository's pinned Lean dependencies installed, build the existing
certificate and the new proof modules:

```bash
cd B5Foundation
lake update
lake exe cache get
lake build TuringChamber_Coupled_AllTwelve
lake build WoodenIdolTuringThreeAxisAnchors \
  WoodenIdolTuringActiveRedControls WoodenIdolTuringReversibleTapeProbe \
  WoodenIdolTuringPostReleaseB10
```
