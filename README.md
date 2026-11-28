# Axiomatized Milliken — Lean formalization

Formalization of [A Milliken theorem for trees with boring extensions](https://github.com/janhubicka/axiomatized-milliken).

The first target is the main finite-colouring theorem, including unbounded finite branching. Applications to replay and ages are deferred.

- `Boring.lean`: hereditary rules, zero completion, restriction and finite section-rule closure.
- `Tree.lean`: rank-indexed nodes and ancestors, using mathlib's RootedTree through lean-milliken's thin AmbientTree wrapper.
- `Interval.lean`: boring blocks, full-frontier lifts and admissibility reflection.
- `Statements.lean`: dense-matrix and intrinsic finite Milliken target properties. These are **definitions, not proved theorems**.
- `Ellentuck/Restriction.lean`: general A.1 restriction construction for the eventual topological theorem.

See [validation plan](docs/VALIDATION.md) for remaining proof obligations and dependency choices.

Build: `lake exe cache get`, then `bash scripts/verify_release_candidate.sh`. The exact-head CI is adapted from lean-BANANA. Build/axiom evidence must be checked before promoting any milestone to validated.

The project-owned formalization and scripts are under Apache-2.0. Initial formalization produced with ChatGPT; see the proof boundary in the validation plan.

## Track dashboard

See [the stable checklist](docs/validation-tracks.json) and the
[work plan](docs/VALIDATION.md). Exact-head CI publishes track-status.json
with separate implementation and validation counts. The ordinary HL
bridge, stabilization, response-map induction and unconditional dense
matrix theorem passed the partial exact-head audit at `651925df`.
The final finite Milliken endpoints have proposed proof source but are
not yet validated; the shape monoid and Ellentuck remain incomplete.

The finite-height theorem has a direct height-fusion proof and a proposed independent route through the imported abstract Ellentuck/finite-approximation-colouring theorem. Both use the shared relative one-step interfaces; the topological proof does not depend on the direct height induction.
