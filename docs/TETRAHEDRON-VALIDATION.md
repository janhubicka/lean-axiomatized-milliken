# Tetrahedron-free valuation application

Independent follow-up to the original 68-item Milliken validation ledger.
The English proof is tetrahedron-free.tex in janhubicka/axiomatized-milliken.
Its final proof uses bounded envelopes directly inside the homogeneous
strong pair, so no closure of fixed-source matrix maps is required.

| Track | Obligation | Status |
| --- | --- | --- |
| T1 | Finite triangular matrices; guarded K4-free and mono K4-e-free interpretation; padded induced embedding on increasing triples | Proposed source |
| T2 | Transfer of positive common-1 tests to the existing word-tree profile; actual synchronized word/matrix strong maps | Profile bridge proposed; tree geometry outstanding |
| T3 | Uniformly bounded envelopes and completion inside a homogeneous pair | Outstanding |
| T4 | Finite-vector colour transfer to an arbitrary countable universal tetrahedron-free hypergraph | Outstanding |

For T2 we may reuse the checked full positive passing-pattern certificate
on binary words instead of introducing a new triple-only certificate.
In T3 this retains first common-1 positions for all nonempty subsets
of the finite row family, rather than only triples, with a larger but
still finite envelope bound. The manuscript's smaller bound remains
valid for its weaker rule.

The stronger monomorphic almost-tetrahedron interpretation in T1 is a
separate elementary result, not a BRD upper bound. See marked-addresses.tex
in the manuscript repository for the bounded marked-envelope theorem
and the counterexample to naive full homogeneity. No stronger Ramsey
theorem is assumed or proposed as an axiom.

All thirteen new declarations in Valuation.lean are listed in the full
axiom audit. Source staged on tetrahedron-valuation; no CI duplication
while the original release candidate is running. Nothing in this
branch is yet counted as validated. The previous core/application/aged
denominators are unchanged.
