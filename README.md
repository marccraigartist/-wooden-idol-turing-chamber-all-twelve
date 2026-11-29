# The Wooden Idol — Turing Chamber × All Twelve

A Lean 4 construction of the Wooden Idol Turing Chamber with all twelve B-constraints certified together on one final system.

## The machine

The repository contains the complete formal machine:

- the 107-module Foundation Stone Turing Chamber;
- the Chamber interface;
- the B1–B12 coupling layer;
- the B5 proof layer;
- a genuine arithmetic B5 instance using IΣ₁ derivability and Foundation's formal Gödel-II theorem;
- one top-level all-twelve certificate.

## Final certificate

```lean
WoodenIdolTuringChamberFinal.wooden_idol_turing_chamber_all_twelve
```

This theorem certifies B1 through B12 simultaneously on the final coupled system, together with the productive proof-system condition.

## Pinned environment

- Lean: `leanprover/lean4:v4.35.0-rc2`
- Mathlib: `065356127b1dc0016f66b7283ce0ce2c4055aa55`
- Foundation: `e72cfe981aa65166f37fa4e2584f4806bc48d72f`

## Build

```bash
cd B5Foundation
lake update
lake exe cache get
lake build TuringChamber_Coupled_AllTwelve
```

The GitHub Actions certification rejects Lean errors, `sorryAx`, and declarations using `sorry`.

## Live halt and handoff experiment

`WoodenIdolTuringLiveTick.lean` is a separate operational extension of the
two-body bridge. At B3 it executes the native program one instruction per tick.
A running instruction leaves a resumable checkpoint. A halt keeps the final
core, moves through B6 completion, B9 release and B12 reception, and starts a
new run of the **same program** from the released A/B counter heights.

`cycleRunStem` records each witnessed halted output in a small history and
reads the newest record for the next intake. Its concrete six-tick example
completes two turns: B begins at 0, the first halt releases B=1, and the next
halt releases B=2. A no-receipt control yields B=1 instead of B=2. A separate
loop example stays at B3 at every finite step; finite fuel never counts as a
proof that an arbitrary program will not halt.

To check the extension locally after installing the pinned dependencies:

```bash
cd B5Foundation
lake build WoodenIdolTuringBridgeB12
lake env lean ../WoodenIdolTuringLiveTick.lean
```

This establishes a live B3→B6→B9→B12→B3 operational slice. The existing
all-twelve theorem applies to its original coupled `finalSystem`, whose step
does not execute the stored program. The extension has no new all-twelve
certificate. Its local history is a B13-like experiment; it has not been
identified with MAX1 B13 or proved to implement MAX3 B14 or a K transfer.

## Three-axis continuation test

The [live three-axis proof record](THREE_AXIS_LIVE_TEST.md) extends the
operational test to one unit with X/Y/Z axes and six separate A/X exterior
histories. A finite window either witnesses a halt and starts a new run from
its recorded output, or passes the exact paused core to the next axis. The
same-site B14 route is read by the next unit; a concrete three-turn trace
returns to X with all six histories populated. This is a local geometric
and operational model, not the full MAX3 physical site construction.

The fixed-fuel-one total unit step has a Lean-proved collision, so the
existing canonical B1–B12 theorem cannot be attached to that whole-unit
step. The collision does not address B10 **after** a genuine B9 release.
The [post-release result proof](WoodenIdolTuringPostReleaseB10.lean) separates
those stages: a witnessed result reaches B9; B10 preserves it while opening
one new candidate input per turn; B11 accepts the witnessed current halt;
and B12 choice zero installs the exact carried output in the next unit.
There is no bound on the number of candidates exposed over successive B10
turns, though each finite stage exposes finitely many. This phase-indexed
result is not the existing global canonical B10 or an all-twelve certificate
for the live sphere. The proof record also contains red controls and a
reversible tape probe for a possible active-step redesign.

## Formal scope

B5 is supplied by an explicitly attached arithmetic proof sector. The construction does not claim that the Chamber dynamics themselves derive Gödel II. The certificate makes no claim about the Riemann Hypothesis, P versus NP, consciousness, or physical law.
