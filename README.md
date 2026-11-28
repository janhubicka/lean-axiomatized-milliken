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

See [the stable checklist](docs/validation-tracks.json) and the
[work plan](docs/VALIDATION.md). Exact-head CI publishes track-status.json
with separate implementation and validation counts. The exact checked cleanup revision [`b10c9b7`](https://github.com/janhubicka/lean-axiomatized-milliken/commit/b10c9b72fa4e07767abdd14fff76c87eab5b75bf) passed all 43 core obligations and full release verification in [run 46193902529](https://github.com/janhubicka/lean-axiomatized-milliken/actions/runs/46193902529), including the first 14 application endpoints. Fresh kernel replay and the full transitive-axiom audit passed. The direct combinatorial proof is retained as primary. The complete profile and passing-pattern application proofs on the feature branch are proposed source pending CI. Applications are outside the 43-item denominator. See [application validation](docs/APPLICATION-VALIDATION.md).

The finite-height theorem has a direct height-fusion proof and an independently compiled route through the imported abstract Ellentuck/finite-approximation-colouring theorem. Both use the shared relative one-step interfaces; the topological proof does not depend on the direct height induction.
