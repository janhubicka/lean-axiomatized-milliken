# Next validation scope: profile certificates and applications

This branch is deliberately separate from the 43-item core release. It is based
on edd22cfba6fc0e6735e5847007c638ba7c5bdeab, whose exact-head core CI was still
running when the application work began. No change to the core umbrella,
ledger, dependencies, or existing theorem proofs is included.

## Proposed proof source

`AxiomatizedMilliken/Applications/ProfileCount.lean` formalizes the count-vector
direction of Lemma boring-representation in Section 5 of the manuscript:
tagged labelled families, profile pullback, reverse-order monotonicity,
the empty coordinate, equality iff joint boring interval, and zero completion.
The finite label case is a specialization of the general type-indexed family.
The proof relies on the established hereditary interval calculus, not a Ramsey
theorem. The module has not yet been compiled. After the core release is
settled, check it with `lake env lean AxiomatizedMilliken/Applications/ProfileCount.lean`
in the pinned dependency workspace and add a separate application audit.
Do not fold it into F06 or change the denominator.

## Remaining application obligations (not yet scored)

- Profile-to-rule direction: use (P1) to descend along repetitions, (P3) for
  emptiness, (P4) to ignore zero endpoints, and (P2) to identify interval
  equality. Package pullbacks and the reverse coordinatewise order for the
  count representation.
- Full-level source-profile preservation implies retained-step preservation
  and reflection; check the passing-pattern example including repeated labels,
  empty patterns and zero masking.
- The joint versus transversal example and parity obstruction; verify the
  parity obstruction is a claim about a different monoid, not a counterexample
  to the hereditary rule theorem.
- Aged appendix: finite binary free-amalgamation/forbidden-irreducible
  characterization, left-dense coding trees, age maps/embeddings and closure,
  labelled age profile axioms, coding synchronization, relative aged
  pigeonhole and aged Milliken. Reuse Mathlib ModelTheory where the exact
  finite binary encoding permits it. The coding synchronization is a separate
  structural lemma and must not be inferred from the dense-matrix endpoint.

No percentages are assigned to these additional obligations until the
application checklist is defined and approved.
