# Aged embeddings: separate appendix validation

The stable core (43 obligations) and Section 5 (12 additional obligations)
remain separate. The appendix checklist has 13 equally weighted milestones; two have proposed Lean source and none have
yet been checked. This is not an effort estimate or a claim about the whole
paper. The appendix final theorem must use the actual age-respecting
finite-map domain, not an ordinary strong-tree colouring.

The synchronization track is deliberately independent of the structure
encoding. The generic theorem uses unbounded subsets of natural numbers,
finite pigeonhole, nested reservoirs, and countable test indices; it gives
simultaneous agreement on arbitrary finite families sharing a key. A
dependent partial colouring is totalized off its valid domain. The
ZeroRays module identifies admissible finite tuples by their infinite
zero extensions, proves the index set countable and makes invariance
under a common zero extension literal equality. The remaining bridge
must prove that actual age-admissible prefixes give eventual validity,
and that the coding times of the distinguished ray with its prescribed
unary colour are unbounded (left-density plus singleton age preservation).
No such bridge is asserted by these modules.

Use normalized finite palettes and explicit unary/binary colours as in
the appendix; investigate Mathlib model theory where its encoding is
compatible, but do not duplicate an entire general Fraïssé development.
The finite irreducible witness argument is local. Keep the full
left-dense existence lemma, immediate-successor gluing identity, cone
certificate, and relative aged pigeonhole in the ledger, rather than
hide any of them in an assumption.

This source batch is staged off the running Section 5 PR. Do not cancel
its build or count an uncompiled source file as checked.

## Finite binary structure and forbidden-irreducible batch

BinaryStructure.lean uses normalized palettes and total pair colours (zero diagonal), the same model interface on arbitrary vertex types, restriction, embeddings and inverses, disjoint labelled gluing and its induced embeddings. Overlap-independent FreeCover expresses an actual free amalgam of its two induced sides; any embedded irreducible lies in one side. FreeAmalgamation.lean proves the exact hereditary/free-amalgamation iff forbidden-irreducibles characterization: select a least-cardinality excluded finite model embedding into the given excluded model, show every proper restriction is good, then use the two deletion sets to force irreducibility. The class is quantified over all finite vertex types; the hereditary-under-embeddings interface incorporates isomorphism invariance. No finite bound on the family of obstructions is imposed. A101 and A102 now have proposed source (four of thirteen appendix milestones implemented). No claim of left-dense existence or age-profile validation yet. Mathlib provides finite cardinalities, embeddings and the natural-number least-witness calculus; its general Fraïssé API does not supply the required enumeration with zero padding. The appendix batch is staged, pending compilation and axiom checks.
