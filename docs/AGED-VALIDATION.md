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

## Labelled ages and immediate successors

LabelledAge.lean uses canonical tests on Fin k to keep the profile value type in the universe of Certificate. It proves equivalence with tests over arbitrary finite domains by reindexing, so restricted subfamilies and one-point augmentations can use their literal vertex types. Naturality, coherent pullbacks, monotonicity under base enlargement, and the empty-label case are explicit. The important simplification is age_zero_completion: the old full glued model and new active glued model embed into the new full model; their exclusive parts are precisely inactive future vertices and the final base vertex, with zero cross colours. Free amalgamation therefore proves P4 directly, without choosing a forbidden irreducible witness. This is compatible with the manuscript's equivalent free-closed assumption. ImmediateSuccessor.lean implements the explicit vertex permutation between augmented test / old base and ordinary test / new base, then proves successor_age for actual finite base levels and coding-word/unary-colour preservation. A203 is implemented as the local lemma on finite base models; integration into the full aged embedding interface remains A202. A301 remains open until the actual sorted Certificate is constructed on the word tree. Thirteen new endpoints are included in the full audit; five of thirteen appendix milestones have source. No new core assumptions or dependency pins. Staged while the prior Section 5 verification remains active.

## Literal labelled-age certificate and cone interface

AgeCertificate.lean packages the actual labelled test profile on the word tree over the enumerated model, assuming its finite prefixes belong to the hereditary free-amalgamation class. All four axioms follow from the previous finite gluing calculus and the checked word-tree truncation/zero-child facts. The type of values is the ordinary inclusion-ordered set of canonical finite tests. The interval equality, zero extension and cone admissibility results use the established certificate and ConeSystem interfaces; no additional partition principle is postulated. A301 now has proposed source; A302 is still open until the full dense-matrix conclusion is transported into an age map on the union of demands with all eligible cells monochromatic. Left-density is intentionally absent from this module, not assumed as a replacement for A201. Six of thirteen appendix milestones implemented; none yet checked. Ten new audit endpoints. The staged appendix branch does not cancel the ongoing Section 5 CI.

## Aged dense-matrix transfer

AgedDenseMatrix.lean uses the unconditional denseMatrix theorem on Cone.system of the actual age certificate. Its ambient colouring is pulled back to the localized cells. The entire joint demand lift preserves the labelled age, then distinct cone roots give an injective old-endpoint decoder, allowing the lift to descend to a single ExtensionAgeMap on the literal union of demands. The map has the actual ancestor equation (and therefore is injective), preserves the joint age, and colours every eligible old cell monochromatically. Arbitrary subsets of demands are handled by restricting the original lift. Heights are relative to the common initial cone level, and finite label types are enumerated by Fin e as in the core; no coding-node assumption or additional partition theorem is used. A302 now has proposed proof source; seven of thirteen appendix milestones implemented. Eight new endpoints. The remaining appendix tracks require actual coding presentations, synchronization and the level recursion/fusion. All new appendix source is still staged and uncompiled. No core dependency pins or mathematical assumptions were changed.

## Actual aged rows and finite extensions

AgedRows.lean records an aged map as a dependent family of full-level word maps with target height, injection, labelled age equality, actual coding word and unary-colour equality. Adjacent rows obey the first mandatory successor edge. A finite prefix has precisely the existing rows (no infinite continuation hidden in its type), with a literal extension_iff and restriction/last-row equalities for snoc. On infinite maps, strict synchronization, prefix preservation and first-edge preservation across arbitrary gaps follow by induction. Composition uses the latter and the actual age pullback; the identity and literal sigma-word map are explicit. The immediate-successor age lemma is now stated for an actual AgedRow. A202 has proposed source (eight of thirteen appendix milestones); A204 remains open until the protected pointwise fusion/tail-factorization statement is implemented. The next build must elaborate these modules and audit the new endpoints; none of the newly staged appendix source is claimed checked.

## Protected fusion on actual aged rows

ProtectedFusion.lean gives the row-level monoid identities, literal fixed-through predicates, finite right products, product splitting and stability of rows. The limit uses row n of the first n+1 factors; two adjacent limit rows agree with those of the same finite aged product, so the limit preserves all age and coding constraints. Repeating at a starting index N gives a tail fixing every row through N and the exact factorization of the full limit through the first N factors. The pointwise eventual-equality statement is also given on actual sigma words. This implements A204, not a fusion of ordinary strong maps in which coding preservation would need another argument. Nine of thirteen appendix milestones now have proposed source. Twelve new audit endpoints; none yet checked. Keep the appendix batch separate from the active Section 5 run until its exact diagnostics arrive.

## First appendix compilation batch

The entire Section 5 baseline is now green and merged at 496dbabd (run 46202022158). The accumulated nine implemented appendix milestones are ready for their first compilation. Open a dedicated draft PR from the staging branch, with its independent thirteen-item ledger. The four open obligations are left-dense existence, actual coding synchronization, relative aged pigeonhole and finite-height aged Milliken. Do not report any new appendix declarations as checked until their exact-head build and transitive-axiom report succeed. The full replay gate stays unchanged.

## Left-dense construction: finite-stage layer

LeftDenseConstruction.lean introduces the actual one-point request on a finite base, proves its zero-padded extension by the free-cover criterion, reindexes the added vertex as the final Fin vertex, and proves coherence of a sequence of good finite stages. Instead of the priority queue, Nat.pair / Nat.unpair revisits every request cofinally, including requests that become eligible only after the finite base is built. A fixed allowed singleton supplies the default extension; it is obtained from a nonempty good model. The infinite coherent limit, left-density proof and ordinary Fraïssé age/extension property still need implementation. A201 stays open. New source is staged on a separate branch from the active appendix PR to avoid cancellation. No validation promotion; nine of thirteen appendix milestones remain implemented.

## First appendix CI and left-dense limit construction

Exact-head run 46207308635 at 92e8ef3353ac2a318d871d773c6e4c104e74f846 passed the partial axiom audit for all 43 core items, all 12 application items, and A401–A402 (2/13 appendix milestones, 15.4%). BinaryStructure.lean alone failed: two Sum.noConfusion calls could not infer the universe/type from unapplied Sum.map expressions. Expose the constructor equality explicitly before eliminating it. The verified main checkpoint 496dbabd also passed its post-merge CI 46207234884. The staged cofinal-request construction is extended in LeftDenseLimit.lean: the coherent finite bases determine a model on ℕ, exact finite-prefix equations identify it with the finite stages, each allowed request recurs arbitrarily late, free amalgamation extends requests from finite embedded submodels to a finite prefix, and induction on finite size gives age equality. The final theorem states left-density, age equality and the ordinary one-point-extension property, the manuscript's equivalent Fraïssé-limit characterization. A201 now has proposed source, not checked evidence. Ten of thirteen appendix milestones implemented. The entire batch is submitted to the existing draft PR #3 only after the first build has finished. No new dependencies or axioms.

## Actual coding synchronization bridge

The independently checked keyed_agreement and zero-ray modules are now instantiated on actual eligible tuples. Generalized the single-request padding lemma to age_pad: the new glued model is the free amalgam of the old glued test and enlarged base, so zero padding preserves the whole labelled age. The former allowed_pad is its singleton instance. The test type consists of zero-ray tuples of eligible word families; the key type contains only their realized distinguished rays. Unary admissibility transfers by a singleton age test. Left-density supplies unbounded coding times for each realized key, and age_pad makes all sufficiently long prefixes eligible. The resulting synchronize theorem assigns a zero-extension-invariant colour to each eligible tuple and realizes every finite nonempty same-key family at one late coding time (even with different assigned colours). This is the manuscript's coding synchronization lemma in the finite-word model, using a totalized colouring. A403 now has proposed source; eleven of thirteen appendix milestones implemented. The first appendix partial audit remains two of thirteen validated. New source is staged off the active d33ed4f build.

## Second appendix diagnostics and next build

Run 46210201232 at d33ed4f2fed2d6c6f94116dc7e137c4c19f25c51 passed 43/43 core, 12/12 application and 4/13 appendix milestones (A101–A102 and A401–A402). BinaryStructure and FreeAmalgamation now compile with clean transitive axioms. LabelledAge had just two errors: Fin.castSucc_injective takes an explicit size, and prefix is a reserved Lean token. Supply the size and rename the model restriction to initialModel throughout the aged modules. This batch also includes the actual coding synchronization bridge and generalized age padding. Eleven of thirteen appendix milestones are implemented, four validated. The verified main remains unchanged. Submit this consolidated repair before further unchecked downstream additions.

## Independent finite-height induction assembly

While the cdea797 appendix build runs, isolate the final finite-height induction. Refactor infinite composition's adjacent-row calculation into post_compatible, reused verbatim by intrinsic finite prefixes. FiniteActions.lean gives postcomposition, restriction and fixation, and proves bounded prefixes form a finite set by coding their rows into finite height/function sigma types. MillikenAssembly.lean states the exact relative property on finite aged prefixes, with fixation through the maximum image height for nonempty prefixes, and proves its finite-height consequence: simultaneous decisions for a finite set at each height; a sequence of protected right products; survival via the checked-shape protected tail factorization; induction on source height. This is a conditional assembly lemma, not a proof of relative pigeonhole. Leave both A501 and A502 open until that hypothesis is discharged by the actual dense-matrix/coding argument and the final unconditional endpoint is connected. No changes to previously checked core/application results. New source is staged, uncompiled, on aged-next-batch. The last verified appendix count is still four of thirteen, eleven of thirteen with complete milestone source.

## Relative pigeonhole: full word-map completion and coding realization

WordAgeMaps.lean gives the arbitrary-gap zero-completion argument directly in the finite normalized binary model, with the two glues forming a free cover. In particular, completion of a partial age map on a subset of a whole word level extends unused nodes by zeros, preserving the joint age and the ancestor equation. This is exactly Remark rem:prop29-thm210, not merely padding all labels together. The singleton test gives admissibility of an actual coding word and transfers it across a full age map. Left-density then produces an actual aged row by common zero extension, with arbitrarily large target height. This implements the common operations needed by the initial stage and both cases of the relative pigeonhole recursion. The remaining A501 work is the literal word-cone transfer, synchronization of the finite nonempty fibers at one stage and assembly of the stages; A502 already has its conditional induction. No milestone is promoted prematurely. Nine new audit endpoints, staged separately from the active cdea797 run. All new proof source remains unchecked.

## Third appendix diagnostics and consolidated build

Run 46210876605 at cdea79787b0ec9bcadcdc3a4c5276d2a45396c23 built LabelledAge (including age_zero_completion) and retained 43/43 core, 12/12 application and 4/13 appendix milestones in its clean partial audit. ImmediateSuccessor had one remaining goal after rewriting unary and cross colours: the literal definition of augment on the right. Close it by rfl. Include the staged finite action / conditional finite-height assembly and full word age-map calculus in the next build; do not promote A501 or A502 yet. The successful earlier LabelledAge module build is useful evidence but is not a separately counted audited milestone, since A202–A203 include later endpoints. Main remains at the fully verified 496dbabd. No additional CI run is triggered for intermediate staged work.

## Literal word-coordinate dense matrices

WordDenseMatrix.lean transports the tagged cone statement into the exact coordinates of the relative proof: canonical word/tag inverse maps, ancestor preservation, cone encoding/decoding, and wordDenseMatrix returning one full-level extension map with the joint age equality and all eligible cells monochromatic. Complete the partial map outside the union of demands by zeros using completeWords_age. Fin e is retained as the finite index type; the relative proof will enumerate its finite source word level. This is proposed proof source, not validated evidence. The actual relative stage recursion remains to be implemented. Nine new audit endpoints staged off the active 54ecb031 build.

## Relative pigeonhole local stage

RelativeStage.lean exposes the literal dense-matrix theorem at absolute heights and packages preliminary whole-level age maps. The decide_row theorem combines the matrix with actual coding synchronization on the finite subtype of all coded tuples at the source level. Its distinguished images coincide because all original tuples use the same actual coding word. For an empty fibre it invokes ordinary coding realization. In both cases the resulting actual aged row extends the whole preliminary map, retains the refined-cone invariant and decides all original coded tuples. The remaining work is initial-row construction by zero completion, successive rows from immediate successors, and transfer between the original finite aged-prefix fibre and the coded tuple fibre. A501/A502 remain open; no promotion from uncompiled source. Six new audit endpoints, staged separately from run 46248271249.

## Fourth appendix build and local relative stage batch

Run 46248271249 at 54ecb0317122db3a2565b4c5bf5b5041b93bb148 passed the entire main/application ledger and A101–A102, A203, A401–A402 (5/13 appendix milestones, 38.5%). LabelledAge and ImmediateSuccessor compile. AgeCertificate has one reported error: Lean infers the wrong Fin domain in congrArg Fin.val of a castLE equality. Annotate its target domain, and do likewise for the analogous finite-prefix embedding and bounded embedding in the later left-density modules. The next consolidated build includes the staged WordDenseMatrix and RelativeStage modules. Both A501 and A502 remain open until the full relative construction is assembled. No new axioms or dependencies, no promotion of uncompiled declarations. Main stays at 496dbabd.

## Fifth appendix build: age certificate and dense matrices checked

Run 46248908243 at 681221e888e37e462ee5a06c030ab005166ba154 compiled and audited A301 and A302, including the actual labelled-age certificate, whole-interval equivalence, and the aged dense matrix on the union of tagged demands. The core/application ledger remains 55/55, and the appendix is now 7/13 validated (53.8%). AgedRows has three reported errors: redundant rfl after rewriting the last appended row; an underconstrained calc step in prefix_eq; and a dependent rewrite at insufficient transparency in post_compatible. Remove the redundant tactic, make the truncation bounds and induction equality explicit and compose equalities instead of rewriting through the dependent target; use a reducible height projection. The rest of the new source remains unchecked. Keep the baseline 496dbabd untouched.

## Recursive coded pigeonhole construction

RelativeConstruction.lean completes the refined root tuple by zeros to a whole-level map, then realizes its row by decide_row. Subsequent preliminary maps are the actual immediate-successor maps. A dependent sequence of rows retains the refined-cone invariant and the decision at every level; adjoining identity rows before the stem gives the coded_pigeonhole theorem on actual coded word tuples, with fixation below ell. The final transport to finite aged-prefix fibres (including the exact root word at ell=0 and arbitrary finite source size) is separate. A501/A502 are not promoted until the actual RelativeProperty and FiniteHeightProperty endpoints are connected. All newly added proofs are uncompiled.

## Sixth appendix run and finite-prefix Ramsey endpoints

Exact-head run 46259623926 at f6117f95ed54db34c74b9166b1c9443ac94ff503 passed all 55 earlier obligations and 8/13 appendix obligations: AgedRows (A202) is now audited along with the existing immediate successor, age certificates, matrices, finite structures and abstract synchronization. The only failing dependency modules were LeftDenseConstruction (Fin.isLt, not property) and ProtectedFusion (the proof-only section variable hp must be included). Fix the Fin projections also in later LeftDenseLimit and FiniteActions and include hp in the fusion theorem context. RelativeTheorem.lean supplies the actual one-level stem, injective last-row code on a fixed finite prefix fibre, a totalized fibre colouring, and proof that all extensions give coded tuples; the coded pigeonhole conclusion transfers directly because the self-map fixes the stem. The relativeAged theorem discharges the RelativeProperty hypothesis, and agedMilliken is its finite-height consequence. These endpoints quantify over all intrinsic finite prefixes of a good source presentation. A501 is implemented; A502 remains open pending the explicit arbitrary finite source completion/transport, so the full finite-source manuscript scope is not silently narrowed. Twelve of thirteen milestones implemented, eight previously audited. Nine additional axiom audit commands. All new proof source is uncompiled. Main remains unchanged.

## Seventh appendix run and arbitrary finite-source transport

Run 46261600914 at efb51edeece5217f5c2e5a860ad501048e8c11dc retained 55/55 core and applications and 8/13 appendix milestones. The two remaining dependency errors in that run were the dependent rewrite of a castLE index in padded_old and the nondefinitional zero_add in fusion_factor. Normalize both explicitly. FiniteSource.lean extends an arbitrary good enumerated finite model by isolated vertices of an allowed unary colour, using the previously proved forbidden-irreducible equivalence for the neutral tail and free amalgamation for each prefix. Its intrinsic finite-source embedding space is defined from the actual finite model, with an explicit equivalence to AgedPrefix of a completion that respects postcomposition. The unconditional agedMilliken_finite_source endpoint then has the full finite-source scope of the manuscript. A502 is marked implemented (13/13 appendix proof-source milestones), not checked. The source transport and both final Ramsey endpoints still require compilation and axiom audit. No new axioms or dependency pins, and no changes to the verified main checkpoint.

## Explicit scope and nonvacuity checks

ScopeAudit.lean supplies the ordinary/cofinal left-density equivalence via padded_comp and allowed_pad; an actual arbitrarily late extension of every finite aged stem via extensionStem, realize_fullMap and snoc; nonemptiness for all intrinsic prefix spaces; and restriction of an intrinsic finite-source embedding to its old source model. The latter commutes with the prefix equivalence, giving relativeAged_finite_source directly for a finite source of size k+1, with fixation through each stem image height. Nonempty_finiteSourceEmb also exposes the nonvacuity of finite-source Milliken. These supplemental endpoints belong to the full axiom audit without changing the thirteen milestone denominator; the existing independently checked module milestones retain their own partial audit gate. No additional assumptions or dependencies. This source is staged separately from active run 46263107691 and remains uncompiled. The manuscript's left-density scheduling and scope audit were updated at e3ab521734a9a8e85c825ea557df817b8cbd6df7. The last confirmed status remains 13/13 implemented and 8/13 validated.

## Eighth appendix diagnostics and scope-audit integration

Exact-head run [46263107691](https://github.com/janhubicka/lean-axiomatized-milliken/actions/runs/46263107691) at 22e35f93ada81bb23e521a2fb0ace154d445de90 validated 43/43 core, 12/12 application and 9/13 appendix obligations (64/68 overall, 94.1%). A204 (protected fusion) is now independently compiled and axiom-audited. Remaining milestone checks: A201, A403, A501 and A502. The build failed in only LeftDenseLimit and FiniteActions: documentation comments preceding include commands, an underconstrained glue embedding, an indented case expression, inference of the reducible OnePointProperty, omitted bound arguments and inference of a finite set subtype. The consolidated repair makes these arguments explicit. Include the previously staged ScopeAudit module in the same CI batch, simplifying its nested-padding proof by cases. No new mathematics, axioms, dependency pins, or changes to the verified main baseline. All new source remains provisional until exact-head compilation, partial axiom audit and full kernel replay.

## Ninth appendix diagnostics: both preparatory chains now checked

Run [46271830946](https://github.com/janhubicka/lean-axiomatized-milliken/actions/runs/46271830946) at 765f2778daf64f2ea5bbc2eb850765ed7f8176bc validated all 55 core/application and 11/13 appendix milestones (66/68 overall, 97.1%). The left-dense construction and actual coding synchronization now pass the exact-head partial axiom audit. FiniteActions and WordAgeMaps also compile. The two remaining failing modules are MillikenAssembly (explicit set membership equivalence and the nondefinitional 0+N in finite products) and WordDenseMatrix (explicit decode/ancestor transport and reserved identifier partial). Repair these in one batch, using the checked age_family_pullback lemma for the joint union transport rather than nested rewrites, and avoid shadowing FreeClosed by a cone-prefix hypothesis. A501 and A502 remain unvalidated; the downstream recursion, finite-source scope endpoints and full release replay still require checking. No new assumptions, dependency pins or changes to the verified main baseline.

## Countable-source nonvacuity and extension scope

The manuscript's remark after the immediate-successor lemma also asserts existence of aged embeddings for countably infinite enumerated sources. Add extend_agedPrefix: every finite aged stem into a left-dense target extends to an infinite aged embedding of its given good source. Choose coherent next prefixes using exists_aged_extension, read row n from a sufficiently long prefix, and use the next-prefix restriction equality to check adjacent rows. The empty stem gives nonempty_agedEmbedding. These are supplemental scope checks, not additional denominator items or assumptions. Stage them off the active PR run 46272786505, so no cancellation or redundant CI occurs. Both new endpoints are proposed source and enter the full axiom audit when the batch is integrated.

## Tenth appendix diagnostics: local relative stage and finite-height assembly compile

Run [46272786505](https://github.com/janhubicka/lean-axiomatized-milliken/actions/runs/46272786505) at 8f188665cc97e7d3b3c0fd7e2913ea046638cbb9 built MillikenAssembly, WordDenseMatrix and RelativeStage, with the earlier 66/68 milestones unchanged (55/55 core/application, 11/13 appendix). Only RelativeConstruction failed. Replace the fragile simplification of the transported tail row by an explicit dependent transport lemma for the sequence, and expose the height bound ell ≤ n rather than leaving a sigma projection opaque to omega. Integrate the separately staged infinite-source nonvacuity and stem extension endpoints in the same new PR build. No new assumptions or changes to theorem statements. A501, A502 and all supplemental scope checks still require exact-head compilation and full audit/replay. Keep the verified main revision unchanged.

## Final manuscript correspondence and release boundary

The following is the endpoint map for the release review. It is not a claim that the current PR has passed. Names are relative to AxiomatizedMilliken.Aged unless otherwise qualified.

| Manuscript label or scope | Lean endpoint(s) |
|---|---|
| lem:free-irred | freeClosed_iff_forb |
| lem:left-dense-exists | exists_leftDense (age equality and one-point extension characterization), leftDense_iff_ordinary |
| def:aemb, one-level criterion | AgedRow, AgedPrefix, AgedEmbedding, AgedPrefix.extension_iff, extensionStem |
| lem:prop28 | successor_age, AgedRow.successor_age_eq |
| lem:aemb-closure | AgedEmbedding.comp, AgedEmbedding.fusion_wordMap_eventually, AgedEmbedding.fusion_tail |
| lem:age | GoodPresentation.certificate, GoodPresentation.profile_zero_complete, age_eq_iff |
| rem:prop29-thm210 | completeWords_age, realize_fullMap, exists_aged_extension, extend_agedPrefix, nonempty_finiteSourceEmb |
| cor:age | GoodPresentation.agedDenseMatrix, wordDenseMatrix |
| lem:coding | CodingSynchronization.synchronize |
| thm:aged | relativeAged, relativeAged_finite_source |
| cor:aged-milliken | agedMilliken_finite_source |

The final finite-source endpoint uses the intrinsic FiniteSourceEmb domain. Its equivalence with the finite-prefix domain commutes with postcomposition. Canonical labelled tests have domain Fin k, and age_eq_iff recovers arbitrary finite test domains. The diagonal is fixed to zero, corresponding to the manuscript's distinct-pair convention. The one-point property is the standard equivalent characterization of the countable Fraïssé limit, not a separate Lean proof of the back-and-forth automorphism construction. Zucker's envelope argument, cited after the final corollary, is not part of this formalization. No aged Ellentuck theorem is claimed here.

The manuscript's whole-level matrix and fibre-persistence simplifications at bece4ad4d96a6eb04133ce3157ecf607268bb332 match the compiled WordDenseMatrix and MillikenAssembly architecture. All thirteen ledger items were checked against scripts/CheckAxioms.lean; their listed endpoints are present. Supplemental scope endpoints are also included in that script. A green release still requires the exact-head full build, complete axiom report and fresh kernel replay. The current run 46290912149 is in progress; do not promote it or update the manuscript verification claim until it finishes.
