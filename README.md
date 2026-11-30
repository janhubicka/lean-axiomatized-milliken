# Axiomatized Milliken — Lean formalization

Formalization of [A Milliken theorem for trees with boring extensions](https://github.com/janhubicka/axiomatized-milliken).

The core covers the dense-matrix theorem, absolute and relative Milliken, shape monoids, and abstract Ellentuck with arbitrary locally finite branching. Application validation is separate.

- `Boring.lean`: hereditary rules, zero completion, restriction and finite section-rule closure.
- `Tree.lean`: rank-indexed nodes and ancestors, using mathlib's RootedTree through lean-milliken's thin AmbientTree wrapper.
- `Interval.lean`: boring blocks, full-frontier lifts and admissibility reflection.
- `Statements.lean`: the exact dense-matrix and intrinsic finite Milliken properties; `StabilizationFusion.lean` and `MillikenMain.lean` prove them.
- `Ellentuck/Restriction.lean` and `Ellentuck/Space.lean`: restriction, finitization and closedness of the boring space.

See [validation plan](docs/VALIDATION.md) for remaining proof obligations and dependency choices.

Build: `lake exe cache get`, then `bash scripts/verify_release_candidate.sh`. The exact-head CI is adapted from lean-BANANA. Build/axiom evidence must be checked before promoting any milestone to validated.

The project-owned formalization and scripts are under Apache-2.0. Initial formalization produced with ChatGPT; see the proof boundary in the validation plan.

## Track dashboard

The verified core and Section 5 baseline is [496dbabd](https://github.com/janhubicka/lean-axiomatized-milliken/commit/496dbabd920238fc9d8f42b00971f51a59e081bd).
[Exact-head CI 46202022158](https://github.com/janhubicka/lean-axiomatized-milliken/actions/runs/46202022158)
passed the full build, all 55 milestones, the complete transitive-axiom audit and fresh kernel replay.

The aged appendix is tracked independently in [PR #3](https://github.com/janhubicka/lean-axiomatized-milliken/pull/3).
The most recent completed partial audit recorded here is [run 46305174068](https://github.com/janhubicka/lean-axiomatized-milliken/actions/runs/46305174068)
at 4ed27b6b7b52ea1fe35014a5ef5e28e47b659b04:

| Scope | Implemented | Validated |
|---|---:|---:|
| [Main theorem and Ellentuck](docs/validation-tracks.json) | 43/43 | 43/43 |
| [Section 5 applications](docs/application-tracks.json) | 12/12 | 12/12 |
| [Aged appendix](docs/aged-tracks.json) | 13/13 | 13/13 |
| Total | 68/68 | 68/68 |

These are equal-weight checklist counts, not effort estimates. Partial
compilation and axiom evidence is not a full release replay. See
[core architecture](docs/VALIDATION.md), [applications](docs/APPLICATION-VALIDATION.md)
and [appendix validation](docs/AGED-VALIDATION.md) for exact revisions and the
remaining scope. All 68 tracked milestones pass the partial axiom reports. The supplementary countable-source scope proof still has a row projection elaboration error; full appendix replay is pending.

The AxiomatizedMilliken/Aged/ directory implements the normalized binary
structure model, labelled-age certificates, coding synchronization,
protected aged fusion and the actual relative/finite-height Ramsey
endpoints. The intrinsic finite-source model does not assume an
infinite continuation; the completion theorem proves one.

The finite-height theorem has a direct height-fusion proof and an independently compiled route through the imported abstract Ellentuck/finite-approximation-colouring theorem. Both use the shared relative one-step interfaces; the topological proof does not depend on the direct height induction.
