# Validation status and proof architecture

## Exact checked baseline

The core at [edd22cf](https://github.com/janhubicka/lean-axiomatized-milliken/commit/edd22cfba6fc0e6735e5847007c638ba7c5bdeab)
passed [CI 46187629570](https://github.com/janhubicka/lean-axiomatized-milliken/actions/runs/46187629570)
on 28 November 2026: 43/43 obligations, complete build, transitive axiom
audit and fresh kernel replay. [Archived evidence](https://github.com/janhubicka/lean-axiomatized-milliken/actions/runs/46187629570/artifacts/15280164282).
The checked core has 73 Lean modules including the umbrella. All theorem
endpoints use only propext, Classical.choice and Quot.sound.
The cleanup and its first application endpoints were subsequently fully checked at [b10c9b7](https://github.com/janhubicka/lean-axiomatized-milliken/commit/b10c9b72fa4e07767abdd14fff76c87eab5b75bf), in [run 46193902529](https://github.com/janhubicka/lean-axiomatized-milliken/actions/runs/46193902529). All 43 obligations, 75 reachable modules, the full transitive-axiom audit and fresh kernel replay passed. [Archived evidence](https://github.com/janhubicka/lean-axiomatized-milliken/actions/runs/46193902529/artifacts/15283239014). That revision was subsequently superseded on main by [496dbabd](https://github.com/janhubicka/lean-axiomatized-milliken/commit/496dbabd920238fc9d8f42b00971f51a59e081bd). The [full Section 5 verification](https://github.com/janhubicka/lean-axiomatized-milliken/actions/runs/46202022158) passed all 43 core and 12 application milestones, full transitive-axiom audit and fresh kernel replay. See [appendix validation](AGED-VALIDATION.md) for the independently tracked aged extension.

Historical incremental work notes are preserved in Git at edd22cf
and the earlier commits. The present file documents the live architecture,
not the obsolete sequence of conditional work plans.

## Exact statements and dependencies

| Track | Count | Principal checked outputs |
|---|---:|---|
| A | 4 | Hereditary endpoint rules; ignore zeros and independent rows |
| B | 7 | Rank and ancestor geometry; complete safe lifts |
| C | 7 | Full-level compression, downward density, ordinary heterogeneous HL |
| D | 6 | Intrinsic safe reflection/composition, cone grafts, protected fusion and preliminary stabilization |
| E | 7 | Neutral spectator, response-map trees, full evaluation safety, finite synchronization, unconditional denseMatrix |
| F | 6 | Finite completion, one-step pigeonhole, direct height fusion and absolute/relative Milliken; shape corollary |
| G | 6 | Restricted A.1/A.2, closedness, A.3, A.4, abstract Ellentuck |

The core proof uses induction on the number of profiled coordinates, not
on total dimension. The arbitrary finite branching and all tagged
frontiers remain present. The zero-coordinate case retains the level in
the colour domain. `StabilizationAssembly` and `InductionAssembly` are
actual dependencies of the unconditional theorem, not unfinished
assumptions. The latter applies the verified one-step construction to
full-level compressions. The main proof is independent of abstract
Ellentuck.

The direct finite-height proof `SingleTree.fixedStemMilliken` is primary
and retained for completeness. The independent
`Ellentuck.fixedStemMilliken_of_ellentuck` uses the pinned
`RamseySpace.finiteApproximationColouring` and the actual contained-stem
realization theorem. A.4 uses only relative one-step pigeonhole, not
the direct height induction. The final `Ellentuck.boringEllentuck`
constructs the actual `boringRamseySpace` instance and applies the
abstract theorem with the book finite order and proved closedness.

The shape statement concerns uniform child labellings (in particular
word trees). The two-sided retained-edge condition implies one-sided
preservation, which implies closure under composition. All finite-map
colouring statements use one proof under composition closure; relative
closedness is independent of that assumption. Closedness is relative
to the space of canonical strong maps into the discrete ambient tree.

## Verification boundary

The stable ledger [validation-tracks.json](validation-tracks.json)
has 37 main and 6 Ellentuck items of equal weight. Applications,
profile representations and concrete example certificates are tracked
separately in [APPLICATION-VALIDATION.md](APPLICATION-VALIDATION.md).
An item is implemented only with proof source, and validated only with
exact-head module and axiom evidence. No percentage measures estimated
effort. A green full release requires the source/pin check, complete
build, full axiom audit, and fresh kernel replay. See the archived
exact-revision evidence rather than transferring green status to a
new source revision.

## Adversarial cleanup batch

The application branch consolidates the composition-only shape proof
and its stronger-hypothesis specializations in ShapeMonoid; removes
the superseded conditional Ellentuck wrappers; replaces the all-file
umbrella with the actual public endpoint imports; and rejects any
project module unreachable from that umbrella. No core mathematical
theorem statement or dependency pin is changed. The 43-item denominator
is unchanged; F06 now also audits the composition-only and two-sided
endpoints. All revisions after edd22cf require their own exact-head
checks. The application branch's initial CI (46191128142) had a
green 43/43 core partial audit but failed in the new application files.
The corrected cleanup revision b10c9b7 passed all checks; the later complete application revision 496dbabd also passed all checks.

Build using the pinned toolchain and workspace:
`lake exe cache get`, then `bash scripts/verify_release_candidate.sh`.
Only the dependencies are cached by CI, not project .olean files.
Batch related changes and preserve the exact verified baseline.
