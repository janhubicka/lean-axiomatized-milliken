# Main-theorem-first validation plan

## Current boundary

Lean and Lake are absent in the authoring container and network access to install them is unavailable. CI is the verification route. The initial exact-head run (5497aa78, Actions run 46166026984) restored the pinned Mathlib cache, passed the source/pin checks, and compiled Boring.lean and Ellentuck/Restriction.lean. It failed in Tree.lean on the reversed cases of le_total_of_directed; the cases were corrected on density-foundations. No full green release-grade audit is claimed until the follow-up run completes. The theorem statements are named proposition definitions; no result is assumed via an extra axiom, admitted proof or empty theorem wrapper. Do not count these definitions as proved theorems.

## Reuse decisions

* Mathlib (5bd58ac291422a21f412ae354c91e7d172255a2c): Order/SuccPred/Tree supplies RootedTree, predecessor order and root; standard Set, Finset, Finite, Set.Finite, dependent products and sigma types supply the finite families. Descriptive.tree is a useful list-prefix representation for future word-tree examples, but is not an appropriate sole interface for arbitrary irregular strong subtrees. Mathlib ModelTheory.Basic, Substructures, Fraisse and LanguageMap will be used in the later age application; they are not needed for the main theorem.
* lean-milliken: import its thin mathlib-based AmbientTree wrapper and proved ancestor geometry, rather than fork a tree datatype. Reuse the proved universal heterogeneous HDHL theorem and the common-root WedgeNode/componentStrong construction for the ordinary HL base. Need a precise adapter for the level-indexed colour (including the zero-coordinate case). Reuse strong-subtree geometry, cone grafting, finite witnesses and protected fusion where applicable. No invocation of its unrestricted Milliken theorem can discharge the constrained theorem by itself.
* lean-successors: available transitively at the pin used by lean-milliken. Its shape-preserving monoid, approximation and fusion interfaces are useful for the eventual monoid transfer. Do not import its successor-operation Ramsey theorem or Hales–Jewett into the core proof.
* lean-ramsey-space-todorcevic: direct compatible pin for the eventual Ellentuck theorem. Reuse ApproximationSystem, Finitization, AbstractRamseySpace.ofPublishedAxioms, and abstractEllentuck_textbook. No new duplicate abstract Ramsey theory.

## Main proof tracks

| Track | Scope | Status |
|---|---|---|
| A | Hereditary boring rule, zero completion, finite section guard | Initial module compiled; full axiom audit pending |
| B | Mathlib-rooted tree adapter, boring intervals, full-frontier lift | Initial proof source |
| C | Level restriction / strong refinements, composition, localization, density reduction; exact ordinary HL bridge | Open |
| D | Preliminary section stabilization with protected fusion | Open |
| E | Response-map trees, dimension elimination, full-family evaluation and common-height synchronization | Finite guard lemma drafted; tree construction open |
| F | Relative one-step pigeonhole and height induction for all intrinsic finite subtrees, including the relative version | Statement drafted; proof open |
| G | Fixed-source shape-preserving monoids | Deferred until F |

The induction must quantify universally over tree vectors, arbitrary finite branching, all hereditary rules, and the number of independent coordinates. The inductive measure is the number of profiled coordinates, not the total dimension. A table may have arbitrarily many responses. All alternatives, even those that occur in no admissible cell, must be included in a safe lift.

## Ellentuck track (after main theorem)

Define infinite points as safe strong subtrees. Use realized finite approximations in ApproximationSystem, prove equivalence with the manuscript's intrinsic finite subtrees. Restriction.lean supplies the generic A.1 restriction. Use the existing bookLeFin order (carrier inclusion and maximal frontier inclusion) on permitted approximations. A.2 lower finiteness and order recovery should restrict; check prefix clause. Closedness should follow from finite-gap tests. A.3(1) should use protected prefix extension; A.3(2) requires a **jointly safe** graft of the relevant cones inside a protected ambient prefix, with zero completion outside them. Verify this rather than assume it follows from closedness or A.4. The relative pigeonhole theorem should supply A.4. Once all four axioms and Tychonoff closedness are established, apply RamseySpace.abstractEllentuck_textbook. Until then no Ellentuck theorem is claimed.

## CI

Adapted exact-head dependency cache, source integrity and axiom-report checks from lean-BANANA. The initial audit checks explicit theorem endpoints and replays the project umbrella with leanchecker. Expand the declaration inventory as tracks are completed. Source claims are provisional until successful exact-head build and audit.

## Staged density foundations

The density-foundations branch adds zero paths, safe zero lifts, safe lift restriction and composition, the identity safe strong family, downward closure of monochromatic density and persistence of failure. It isolates the arbitrarily-high-target strengthening. These are proof sources awaiting exact-head checking. Complete-level cut selection and transport through compressed systems remain open. The initial work was staged on a separate branch so the first main build could finish without cancellation; after its diagnostic, the corrected branch is ready for the follow-up main CI.

## Joint work and independent tracks (28 November 2026)

The authoritative obligation list is [validation-tracks.json](validation-tracks.json).
Tracks A–F constitute the main-theorem denominator; G is the future Ellentuck
extension. Aged/replay applications are deliberately outside both denominators.
Each item has one unit of weight; percentages measure obligations, not
estimated effort or source lines. An implemented item has proof source and
named endpoints; a statement definition alone is open. A validated item
requires an exact-head successful module build and a complete clean
transitive-axiom report for its endpoints. Full release-grade replay is an
additional gate. The CI artifact track-status.json gives the current counts
even when a later module fails. Never promote a stale head's status to a
new head without checking the evidence.

Work jointly on main first, in coherent multi-file batches. When splitting
work, use the module ownership boundaries in the ledger: A and B supply the
stable primitives, C owns density/compression and the ordinary HL adapter,
D owns strong-refinement/fusion and stabilization, E owns response maps and
dimension elimination, F owns the finite theorem and monoid transfer,
G owns the generic Ramsey-space interface and later amalgamation.
Dependencies: A/B → C; A/B/C (interfaces) → D; A/B/D → E; D/E → F; F → G
(except generic restriction/finitization, which can be developed earlier).
Use isolated feature branches for independent work. Do not run CI on every
minor edit: group related proof changes, use one exact-head main or PR build,
and do not cancel an active useful run simply to update documentation.

The second initial CI run (46166429791 at d4efda18) again compiled
Boring and Ellentuck.Restriction; it failed at Tree.ancestor_comp because
the right side retained the tagged ancestor definition. The next batch
makes both tagged sides explicit. It also implements finite obstruction
selection, full compressed geometry, preservation/reflection of boring
intervals and the reduction from dense matrices to one-step density on
full compressions. These new proofs await the next exact-head audit.
No main dense-matrix or Milliken theorem is claimed yet.

## Ordinary HL and induction assembly (staged batch)

OrdinaryHL.lean encodes positive-dimensional level tuples into the common-root wedge, proves that the encoding retains both rank and coordinate labels, and uses the pinned universal heterogeneous HL result to cover every immediate successor at one common target. The empty dimension retains its explicit level index and is handled directly. Compression turns the one-step base case into high density. InductionAssembly.lean gives the conditional final induction assembly with an explicit DimensionStep hypothesis; this is a proof interface only, not validation of the remaining coupled-dimension step. Both modules await CI. C07 is implemented in this batch; E07 is still open.

## Exact-head result and next joint batch

Run [46166982564](https://github.com/janhubicka/lean-axiomatized-milliken/actions/runs/46166982564) at bccbf61 passed source/pin checks and validated A01–A04, B01–B03, B06, G01 (8/37 main, 9/43 overall). ZeroPath.iterZero_level failed on associativity of addition in the successor case. Fixed with omega. All other errors downstream were blocked by this module. Both exact pinned caches were saved on main. The subsequent batch implements C07 (ordinary HL), adds the explicit conditional induction assembly, and develops finite coherent response tables, their truncations, zero children and the one-path extension construction in ResponseTable.lean. E02 and E05 are not yet scored as complete: the genuine rooted-tree packaging and full off-path legality transport for the reduced system remain to be proved. No new CI is started on the staging branch; fast-forward main once the previous run and its cache saves have completed.

## Finite-level towers and spectator/response geometry

Exact-head run 46167503026 at 6c8feb09 validated A01–A04, B01–B07, C01/C03/C04 and G01: 14/37 main obligations and 15/43 overall. Both dependency caches restored. The remaining reported project errors were a structure literal in CutSelection and redundant generalizing arguments in ResponseTable. This batch fixes both and introduces LevelTower.lean (coherent finite levels, rooted order, meets, parent, covers, height), ResponseTower.lean (exact response levels, truncation and zero-child evaluation), and Spectator.lean (the singleton-admissible controller with inherited truncation and prunedness). E01/E02 now have complete proof source; the reduced system joining the spectator to the response trees and the full off-path legality/safe-lift proofs are still open. The tower constructor is designed for reuse in intrinsic strong refinements in track D. All new proof source awaits CI.

## Intrinsic refinements and protected safe fusion

IntrinsicGeometry.lean reuses LevelTower for genuine strong-subtree selected levels; the new zero child is the unique next selected node above the ambient zero child. Refinement.lean pulls the hereditary rule back by the mandatory first edge and proves the full boring-interval and admissibility equivalence (the rest of each outer gap is safe by assumption). SafeFusion.lean uses lean-milliken's ordinary protected limit and checks safety on the whole synchronized frontier, retains protected approximations and preserves decisions hereditary under refinement. D01/D05 are implemented; D02 composition/reflection for strong refinements, D03 localization, D04 density-to-strong construction and D06 section stabilization remain open. New proof sources await CI; no extra theorem hypotheses are counted as completed results.

## Scheduled dense lifts and manuscript alignment

StrongFromDensity.lean packages the manuscript's dense-to-strong proposition using lean-milliken's checked LevelChoice constructor. A schedule chooses a safe lift at every full demand level; iterating its target-height function gives the common selected levels in advance. Each mandatory child is sent to its chosen descendant; the complete next frontier lies in the image of the safe dense lift. This proves joint safety independently of monochromaticity. D04 has complete proof source, awaiting CI. The manuscript was reorganized at 346781e1 in axiomatized-milliken to prove its main theorem directly using boring intervals, matching these Lean definitions; profiles are now application certificates. No application validation is included in the ledger.

## Exact-head audit 46168683288 and corrective batch

Run 46168683288 at 9e0d784f validated A01–A04, B01–B07, C01–C04, D05 and G01 (16/37 main, 17/43 overall). ResponseTable also compiled; its rooted packaging was blocked by LevelTower. CutSelection compiled after the previous correction. The project build failed in LevelTower (implicit binders in PredOrder/IsPredArchimedean, conjunction in cover proof, and an extra decode/encode simplification) and Compression (dependent substitution and insufficiently unfolded system projections). The corrective batch addresses each reported error. SafeStrong.Refines now explicitly includes level-set containment, as required for dimension zero; the protected limit proof checks it. This is a semantic strengthening of the already compiled fusion geometry, and must be rechecked on the new head. D04 is implemented in StrongFromDensity.lean but has not yet been kernel-checked. The exact-head dashboard counts remain tied to their respective revisions. No release-grade all-green build is claimed.

## Reduced section system

SectionGeometry and SectionSystem keep the original finite coordinate index set and erase the spectator from the constrained subset. The row interface separates dependent tree types from evaluation: the spectator evaluates to the controller, independent rows remain unchanged, and constrained rows evaluate their response tables over the pruned neutral controller. The reduced boring step is exactly evaluation of the complete frontier at every controller node, including the spectator singleton. An ignored reduced node evaluates either to an ignored old endpoint or to that already included singleton. The finite interval equivalence uses pruning of the controller, and the protected evaluation colour appends one zero step. E03/E04 now have proof source; E05–E07 still require prescribed-path legality, full-family lifting and finite synchronization. These new endpoints await CI.

## Audit 46169259776 and section-system batch

Run 46169259776 at b7eb20b compiled LevelTower, ResponseTable, SafeFusion, CutSelection and CompressionGeometry, with strict per-track validation unchanged at 16/37 main and 17/43 overall. The dependent modules still failed: IntrinsicGeometry (unimported common-descendant lemma, omitted proof parameter, dependent singleton rewrite); ResponseTower and Spectator (projection rewrite); Compression (two remaining projection rewrites); StrongFromDensity (dependent conditional and tagged image). The current corrective batch uses explicit equalities or congruence rather than rewriting open metavariables, and makes the required proof parameter explicit. The section-system modules are new complete proof sources for E03/E04, not yet checked. No completed main partition theorem or application is claimed.

The strengthened response-table construction `exists_prescribed_path` adds the zero response at every new off-path node to the earlier endpoint extension lemma. The proof is by induction over the requested height and uses coherent truncation to preserve earlier off-path decisions. `prescribed_prefix` transports the prescribed endpoint to its entire path. These are the geometric witness for E05; E05 remains open until the induced tuple legality is checked in the actual reduced system. No change to the scored denominators.

## Manuscript alignment and Ellentuck proof (English)

The manuscript revision [de6da945](https://github.com/janhubicka/axiomatized-milliken/commit/de6da9456e2ca0aec02642ab409b1a766069ecd7) now uses the explicit lift schedule in the dense-to-strong proposition and specifies the off-path zero property of the response maps step by step. It also gives an English proof of A.1–A.4 and closedness for the space of boring strong subtrees. In A.3(2), take a witness X in the nonempty desired neighbourhood, restrict its tail to the mandatory child cones above the stem, and insert these jointly boring cones into the protected ambient prefix by localization; zero-pad unused cones. This is a direct plan for G05, not a Lean theorem. The order of Lean work remains the main dense-matrix and Milliken theorem first. No extra G items are scored as implemented or validated solely on the strength of the manuscript.

## Exact-head audit 46170073388

Run 46170073388 at ffe016d4 validated 19/37 main and 20/43 overall: A and B complete, C01–C06, D04/D05, and G01. In particular Compression and StrongFromDensity compiled and passed their endpoint axiom reports, as did IntrinsicGeometry. ResponseTable's new prescribed-path witness failed on the reserved Lean token `prefix`, blocking the section-tree modules. OrdinaryHL failed on an unexpressed level comparison in the wedge child proof. Refinement failed on dependent substitutions and the distinction between the image of a composition and iterated images. This batch renames the reserved binder and repairs these diagnosed proof steps. No new validation claim is made before CI.

## Localization foundations and lift completion

LiftCompletion.lean defines actual whole-frontier zero completion, reversible image reindexing, and composition of successive image lifts. ConeGeometry.lean packages every tagged cone into the checked finite-level tower with exact level shift, zero child, order and ancestry. Distinct tagged roots give disjoint cones and injective decoding. ConeSystem.lean defines the cone boringness rule by forgetting the cone tags (not old row tags); it proves exact interval transport and characterizes cone admissibility as boringness after the cone base, without any hypothesis on the history before the base. These are the local ingredients for D03 and E06/E07. D03 remains open until the synchronized full strong-tree graft and protected-prefix theorem is proved; no new checklist item is scored on the basis of these ingredients alone.

SectionLift.lean separates the off-path legality criterion from transport of a full-family reduced lift. The former requires admissibility of the localized table roots and the chosen original cell, plus ignored responses off the selected controller path; the latter constructs an actual old-system Lift for all represented demands and completes it by literal zero paths. This is conditional on the explicit representation maps and path witnesses. E05/E06 are not scored until their construction and monochromatic section proof are connected to these lemmas. The new modules are unchecked source awaiting the consolidated CI.

Manuscript revision [0ca7c656](https://github.com/janhubicka/axiomatized-milliken/commit/0ca7c656f9f49dbe18261fce204ae48dd8bd261e) gives the exact completion formula for arbitrary demand sets, clarifies the common-height cone localization construction, and isolates the evaluation-of-a-boring-lift lemma from the prescribed-path legality proof. It retains the original index set in the reduced system, consistent with SectionGeometry. The introduction now explicitly points to the topological Ramsey-space consequence. The TeX structure and internal references were checked but no TeX build is claimed.

## Exact-head audit 46171039999

Run 46171039999 at 1da5b75 validated 22/37 main and 23/43 overall: A, B, C complete, D04/D05, E01/E02, G01. OrdinaryHL and InductionAssembly compiled, as did LiftCompletion, ConeGeometry, and the prescribed-path ResponseTable theorem. The remaining errors were one image-composition rewrite in Refinement, an implicit starting level in ConeSystem, and dependent coordinate elimination/zero-evaluation in SectionGeometry. The corrective batch uses an explicit image-composition equality, fixes the starting level, and constructs the two-row forest using Fin.cases. The newly added sources await CI.

## Endpoint formulation of the localization lift

EndpointLift.lean proves that any boring endpoint frontier determines an actual lift on its projected demand set, and if the projection is injective the lift includes every prescribed endpoint exactly. Its completion on unused demands follows literal zero paths. The ancestor projection at the mandatory first child level is injective on a strong subtree's next frontier, by actual child-cone uniqueness. ConeFrontier.lean transports this statement through the disjoint tagged cone decoding and constructs the completed first and subsequent lifts for the ambient graft. The remaining D03 step is to assemble these lifts at the prescribed levels and prove exact agreement with the active cones. No D03 score yet. These are complete source proofs of the stated endpoints, awaiting CI.

FullSchedule.lean constructs safe strong trees from a prescribed strictly increasing level sequence, a legal root, and full safe lifts after each mandatory child level. Unlike the earlier density schedule it permits empty gaps. It verifies the full ambient prefix when the selected heights are consecutive from zero. ConeGraft.lean instantiates the schedule with the decoded cone root and gap lifts, yielding an actual safe strong family with the requested common heights and protected prefix. D03 is still open: the exact equality of the used cone sectors with the prescribed subtree and literal-zero condition on unused sectors must be connected to this constructor. The source is staged for the next joint CI.

SectionPath.lean implements the actual row-wise prescribed-path representation over the neutral controller. The Row.HasPaths interface avoids dependent type rewriting when assembling constrained and independent factors; the spectator identification is packaged as a levelwise equivalence preserving ancestors. For every demand outside the spectator, representRow_spec records the localized root, endpoint evaluation, and all off-path ignored endpoints. The legal-cell construction assembles these same row-wise representatives and applies prescribed_admissible. E05 has complete proof source and is marked implemented, not validated. The actual monochromatic section lift (E06) and synchronization/induction (E07) remain open.

The manuscript revision [5ab15398](https://github.com/janhubicka/axiomatized-milliken/commit/5ab153980b792064ca022784f6f97d64acf93c66) recasts cone localization via inverse ancestor projections on endpoint frontiers and schedules the completed lifts at prescribed heights. This matches EndpointLift, ConeFrontier and FullSchedule. The remaining Lean cone agreement argument is explicit in the English proof. The paper's internal references and environment nesting were checked; full TeX compilation is not claimed. All changes are grouped into the next main CI run.

## Protected section synchronization

Synchronization.lean gives a precise ProtectedColour predicate and the Stabilized condition for preliminary section stabilization. The extra zero step makes a chosen section protected; protected colour survives arbitrary later front extensions with literal zero padding on the spectator. protect_finset processes original spectator demand indices, transporting them through injective lifts, skipping nonneutral images (which occur in no admissible cell), and preserving the previous decisions. It starts with an all-zero lift to the next level, avoiding a separate nonempty-neutral-list argument. denseSome_of_protectedSections derives high density above the localized roots from the explicit one-section property. This is conditional on that property; E07 is not scored until the one-section and stabilization proofs have been connected and the universal induction is assembled. New source awaits CI.

## Full-family monochromatic section lift

SectionRepresentations.lean constructs actual simultaneous demand representatives, with the selected spectator represented by the neutral controller and all non-spectator off-path steps ignored. The representation is chosen before considering cells. SectionMatrix.lean uses a dense reduced lift, evaluates at the image of the selected controller, zero-completes the inactive spectators, appends a zero step and invokes the protected-colour lemma. Together with finite synchronization this proves dense_of_stabilized, i.e. full density for a stabilized colouring from the lower-dimensional dense theorem. E06 is now implemented in source, not validated. E07 still needs transport of one-step density out of the stabilized refinement and the unconditional induction step; D06 remains open. These are complete proof-source attempts pending exact-head CI, not asserted kernel theorems.

## One-step density transport from a safe refinement

RefinementDensity.lean implements the refinement half of the density reduction. Each actual ambient mandatory child has a representative in the corresponding intrinsic child cone. The mandatory lift is boring on the entire family by outer gap safety. Compose it with the decoded intrinsic lift, splitting at the next intrinsic level, to obtain a monochromatic ambient lift. Only one-step density is asserted to transport; arbitrary later complete ambient demand levels need not be represented in a strong subtree. E07 now has finite synchronization and this transport source, but still needs the actual stabilization theorem and unconditional DimensionStep. D02 remains open for full refinement composition/reflection (including finite subtrees).

## Exact-head audit 46172109771

The run at c6e845f again passed 22/37 main and 23/43 overall obligations. All A/B/C, D04/D05, E01/E02 and G01 remain checked at that head; ConeSystem also compiled. EndpointLift failed on an implicit level in the type of fullEndpointLift and reversed cases of the directed comparison. Refinement failed on the image-composition elaboration. SectionGeometry failed in the dependent Fin.cases zero construction. This batch repairs the first two directly and replaces the last by a bundled PointedTree selected with an ordinary nondependent Fin.cases; its projections give the tree and zero direction together. The later section/synchronization modules are awaiting their first checks. No new validation percentage is claimed from the source changes.

## Exact local graft agreement ingredients

FullSchedule now states the exact recurrence of selected membership in terms of the previous selected ancestor and the scheduled image of the mandatory child. ConeChildCoverage proves that every actual old child of a prescribed cone parent has a representative in the decoded next frontier, and that the completed gap lift maps it to this representative. It also proves that a demand outside all chosen sectors cannot belong to the projected active frontier. These are the local agreement and zero-padding ingredients for the global induction on graft levels. D03 remains open until the boundary/level casts and this induction are connected. All new source is unvalidated.

## Conditional assembly of the remaining dense-matrix proof

StabilizationAssembly.lean expresses the exact remaining stabilization obligation, passing the lower-dimensional induction hypothesis into its construction. From that obligation, the staged section theorem, finite synchronization, one-step transport and previously validated InductionAssembly yield the main dense-matrix theorem. This is a conditional proof endpoint only; D06 and E07 stay open in the ledger. The manuscript revision [b12844c](https://github.com/janhubicka/axiomatized-milliken/commit/b12844c00484c68aecaabe50158e9dc5474c8a8d) explicitly formulates protected colour and processes original spectator indices after an initial all-zero lift, matching Synchronization. Structural references/environments were checked; full TeX compilation remains outstanding. All new proof sources and diagnostic fixes are consolidated into one main CI run, following completion of run 46172109771.

## Exact-head audit 46172823277

The run at 44ec0d3 validated 25/37 main and 26/43 overall obligations: A/B/C complete, D01/D04/D05, E01–E04, G01. EndpointLift, SectionGeometry, SectionSystem, Refinement and Synchronization compiled. The only failed project modules were FullSchedule (orientation of equal-level comparison), ConeFrontier (explicit gap inequalities and root demand height), and SectionLift (explicit forest argument for ancestor-tupleSet). Corrected these in this batch, also stating the same gap inequality explicitly in ConeChildCoverage. Downstream modules still require their first checks. No poset/generalized completion or reverse-mathematical development is included.

## Composition of safe strong refinements

RefinementComposition.lean builds the composition as the image of the inner strong subtree under the intrinsic-node value map. It proves order reflection, exact correspondence of actual ambient child directions, and the full-frontier identity. The root and padding are boring by splitting intervals at the first selected intrinsic levels, using outer safety and the validated refinement interval theorem. This gives composition and containment with the same synchronized level sequence. D02 remains open pending the converse and finite approximation transport. RefinementDensity no longer imports SectionMatrix, because the one-step transport uses only the refinement and density modules. This removes an unnecessary dependency and allows the next CI to check it even if section proofs fail.

GraftAgreement.lean transports the scheduled lift through height equalities at the base and at later cone heights. Its exact selected-membership recurrences yield an induction proving that each prescribed cone node occurs in the graft exactly when it occurs in the chosen cone subtree. Root and gap lifts on unused sectors are literal zero extensions. D03 now has complete proposed source; its endpoints are in the ledger and require CI. The proof depends on the actual FullSchedule and ConeChildCoverage constructors, not an abstract graft hypothesis.

## Fixed-index stabilization simplification

EraseConstraint.lean introduces a temporary system with the same forest and original hereditary rule but the spectator removed from the constrained subset. Its boringness tests exactly the other rows. A lower-dimensional homogeneous strong family can then be restored to an actual safe family with the same levels by replacing its spectator component with a literal-zero schedule, keeping every other component. ZeroPadded records actual zero paths in the root and internal skipped gaps; restore_padded/restore_other are the intended endpoints. This avoids dropping the coordinate and reindexing finite products. D06 is still open: local cone section homogenization, preservation of decisions under composition, finite stage iteration, and fusion must connect these operations. All newly added sources await CI.

LocalSection.lean implements the local lower-dimensional Ramsey step in cones over an admissible base tuple. It keeps the same index set, checks the exact correspondence between erased-cone admissibility and original admissibility with a zero spectator path, and restores the erased strong family with zero padding in the spectator. The homogeneous local family has the original cone constraints; its section colour is independent of the restored spectator component. The legal-base condition is explicitly used at the history split. Global stabilization remains unimplemented: protected finite-stage iteration, literal-zero compatibility of compositions, and fusion. No score is assigned to D06 yet. The new sources will require their first exact-head CI run.

Manuscript [ddd4c970](https://github.com/janhubicka/axiomatized-milliken/commit/ddd4c9703d65818ebb7372c5ba3d495d315bfcb2) uses the same fixed-coordinate stabilization argument: erase the spectator constraint temporarily, evaluate the section against its zero ray, and restore a zero-padded component at the chosen levels. This is an equivalent simplification, not a weakening of the theorem's axioms. It explains retention of homogeneity under restoration and literal zero padding under composition/fusion. LaTeX environment nesting and internal references checked; no full TeX compilation claimed. The global stabilization proof and height induction remain the next implementation targets. No adaptive completion or reverse mathematics extension is pursued in this batch. All staged changes are fast-forwarded to main together after the previous CI run finished.

## Exact-head audit 46174948626

Run 46174948626 at 8b1bf5e compiled FullSchedule, ConeFrontier, ConeGraft, EndpointLift, and all previous section-system and synchronization modules. The strict ledger remains 25/37 main and 26/43 overall. The newly reported failures were explicit image equalities in RefinementComposition/SectionLift, projection inference in RefinementDensity, erasure projection and reflexive goals in EraseConstraint, and rank rewrites in ConeChildCoverage. This batch replaces fragile projection rewrites by typed congruences, and uses explicit rank equalities. None of the new downstream endpoints is counted as validated before CI.

## Padding through composition and fusion

PaddingTransport.lean proves the geometric transport of literal zero paths through cone decoding and through zero-padded intrinsic refinements. It gives composition of padded safe families and preservation of padding by the protected fusion limit, using the actual selected frontier at a finite stage for each gap. This is distinct from mere boringness: the spectator must follow the specified literal zero path, not just an allowed skipped interval. The new endpoints await CI; D02 and D06 are still open as complete obligations.

GraftPadding.lean establishes literal spectator padding of the full graft. If all selected endpoints in a row are zero extensions of their mandatory ancestors, the completed endpoint lift is zero throughout that row, including on unused demands. Cone.decode_zeroTo transfers local padding to the old row. The full-schedule criterion and base/tail map equalities then give LocalSection.graft_padded. This closes the intended padding-preservation interface for the local Ramsey step, with all sources awaiting CI.

StabilizationDecisions.lean defines ambient boundary-tuple decisions, proves that they survive arbitrary containment, and treats illegal boundaries vacuously. Protected prefix comparisons preserve actual selected frontiers. The local_decision endpoint combines the restored homogeneous cone family with exact graft agreement, giving a zero-padded full family fixing the old prefix and deciding a chosen section. The local section decisions still have to be transported through a prior intrinsic refinement; then finite iteration and fusion can be performed in fixed ambient boundary coordinates. New source is not yet kernel-checked.

StabilizationTransport.lean uses the existing mandatoryLift to obtain intrinsic representatives of an actual ambient boundary, including admissibility equivalence. Uniqueness of the mandatory ancestor projection identifies these representatives in every later continuation. Padded zero-path transport and exact carrier images transfer local monochromatic decisions back to the ambient tree. decide_boundary is the proposed one-boundary step with the lower-dimensional theorem as its only Ramsey hypothesis, preserving the selected prefix and literal padding. Global finite iteration/fusion is still required for D06. This source awaits CI; no new validated score is claimed.

## Full proposed source for preliminary stabilization and dense matrices

StabilizationFusion.lean constructs the protected finite stage by induction on original boundary tuples and the global sequence by Nat.rec. At the limit, the boundary of a requested section is the actual old mandatory-child tuple, which was decided at its protected stage. Both the long tuple and its next-level prefix are legal continuations of this boundary along its literal zero ray. The protected decision yields (S). The source now provides stabilizationStep and the unconditional denseMatrix declaration, using denseMatrix_of_stabilization and the earlier dimension induction. D06/E07 are marked implemented as complete proposed proof source, not validated. CI has not checked these new endpoints; any elaboration or mathematical defects exposed by the checks must be repaired before claiming a theorem. D02 full refinement reflection and the finite Milliken height induction F remain open. No assumptions about adaptive completion, posets or reverse mathematics are introduced.

Manuscript [88567414](https://github.com/janhubicka/axiomatized-milliken/commit/88567414be0ec4c81dff8c020ce8ecc0b8389e79) now gives the same ambient-boundary proof of preliminary stabilization. Decisions are indexed by actual mandatory children above a protected frontier, persist under containment, and are evaluated on a literal spectator zero ray. The mathematical content of the previous proof is retained, with the transport of decisions and final fusion made explicit. Environment and cross-reference checks passed; full TeX compilation remains unverified. Consolidated proof-source batch advances main after the previous CI run has finished. The unconditional denseMatrix endpoint is a source-level milestone only until exact-head kernel and axiom audit succeeds.

## Intrinsic finite-tree completion (F01)

FiniteCompletion.lean extends a positive-height intrinsic finite witness by all ambient descendants of its terminal frontier at every subsequent ambient level. The old selected levels and carrier are unchanged; the tail has consecutive levels. The extension is an actual strong subtree, with predecessor and unique-child laws proved separately in the finite part and the tail. Its safety follows from the original finite root/gap conditions, since the new gaps are empty. The zero-height case uses identity. SingleTree.ofSafe and exists_safe_realization identify the intrinsic boring finite approximations with the realized safe approximations at the carrier level. F01 is implemented in proof source, not yet validated. This development is independent of the dense-matrix theorem and can compile even while the stabilization proof is being repaired.

FinitePrefix.lean adds the source-faithful finite safety interface: a realized ordinary finite approximation is boring exactly when its actual root and internal skipped intervals are boring, independently of its infinite continuation. Equality of finite carriers fixes all selected frontiers and heights via lean-milliken's finite-approximation coherence. Extending a nonempty safe stem by one level adds exactly one whole-frontier boringness test. These lemmas are independent of the main dense theorem. They prepare F02 but do not constitute the relative one-step pigeonhole theorem. All proof source awaits CI.

BoundaryColour.lean constructs the actual cone-to-extension colour adapter for a nonempty finite witness. Its ordinary completion has consecutive terminal levels, so the boundary is the first new source frontier. It enumerates this finite boundary, decodes cone tuples, and uses the pinned ordinary boundary-tuple realization theorem. The new frontier safety equivalence states exactly that the cell is admissible iff the finite extension is boring (given safety of the old stem). The complete finite-extension carrier is the old stem plus the endpoint range. This is the forward half of F02; the reverse correspondence for every extension contained in the safe graft and the relative pigeonhole conclusion are still to be connected. No F02 score yet.

## Exact-head audit 46177629056

Run 46177629056 at caaf3a4 passed 25/37 main and 26/43 overall obligations, unchanged in the strict ledger. Newly compiled project modules include RefinementComposition, RefinementDensity, EraseConstraint, ConeChildCoverage and SectionLift. These contain the composition constructor, ambient one-step density transport, spectator constraint restoration, actual mandatory-child coverage, and full evaluated lifts; their downstream checklist obligations are not yet all validated. The only reported failed modules were LocalSection (reflexive simplification goals), GraftAgreement (subtraction-index cast, omitted coordinate argument and explicit ancestor bounds), and SectionPath (Row.Prescribed/HasPaths parameter inference). This batch repairs the reported diagnostics. The unconditional denseMatrix proof remains blocked by downstream modules, not validated. The new finite completion and boundary adapters are separate proof-source milestones awaiting their first CI. F01 is implemented; F02 remains open. No changes to the mathematical axioms.

Manuscript [7f433ffd](https://github.com/janhubicka/axiomatized-milliken/commit/7f433ffde575ced2965b8202fac24de50e1ccafb) adds the explicit finite completion lemma, independent of dense matrices, and clarifies that the boundary-cell colour transfer uses only finite carriers and the complete new frontier. The source environment and cross-reference checks passed. Full TeX compilation is not claimed. The latest CI was allowed to finish before this consolidated batch was advanced to main. Remaining working-proof priorities: kernel validation of the unconditional denseMatrix endpoint, complete finite relative pigeonhole, finite reflection, height induction, then the shape corollary and Ellentuck. Axioms unchanged.

## Exact-head audit 46178295709

Run 46178295709 at 642ac5c validates 26/37 main and 27/43 overall obligations: A/B/C complete, D01/D03/D04/D05, E01–E04, G01. In particular GraftAgreement and LocalSection now compile, and D03 is fully validated. The reported failures are in FiniteCompletion (two arithmetic goals obscured by definitional equalities), SectionPath (typed equality transitivity and dependent true branch), and PaddingTransport (typed transitivity and a dependent rewrite of a selected height). This batch makes the arithmetic relations explicit, uses typed congruences/equality transitivity, and compares raw zero-path values with the equality of padding lengths. The analogous true-branch proof in SectionRepresentations is also corrected before its first build. No new validated endpoint is asserted until CI.

## Relative one-step pigeonhole (F02)

BoundaryInverse.lean proves the inverse of the boundary-cell realization: any strong extension of the stem refines its consecutive terminal-cone completion, hence its terminal frontier is indexed by the ordinary boundary-tuple bijection. If the finite extension is contained in a safe cone graft, the new frontier lies at one of the common cone heights, and exact graft agreement places the reconstructed cell in the selected cone family. Its admissibility is reflected by equality of finite carriers and the forward boundary safety equivalence. Pigeonhole.lean proves the positive-stem relative statement using density and the full protected graft, and handles the empty stem by coloring singleton admissible tuples. It is independent of the implementation of the main dense proof. PigeonholeMain.lean instantiates it with denseMatrix. F02 has complete proposed proof source, not kernel validation. Its quantification via safe realizations is equivalent to quantification over all intrinsic finite boring extensions by F01; protection includes every ambient level up to the terminal level of a nonempty stem. The relative height induction, finite reflection and shape corollary remain open.

Manuscript [799240e0](https://github.com/janhubicka/axiomatized-milliken/commit/799240e09b4f319f5ded1d23b556cf7cd8b1121c) now explicitly identifies the new frontier of a retained one-level extension with a cell at a common selected level of the homogeneous cone family; it uses the exact active-cone agreement of the graft, not merely intrinsic interval transport. The finite completion proof explicitly includes the predecessor condition. Source environment nesting and references passed checks; full TeX compilation has not been checked. The batch is advanced after completion of run 46178295709. F02 remains a proposed source-level proof until CI; D02 finite reflection, F03–F06 and the remaining Ellentuck obligations are open.

## Inverse strong-refinement geometry

ReflectionGeometry.lean uses the existing intrinsic nodeValue order embedding, proves it is onto the selected ambient carrier, and identifies each intrinsic child cone with an actual old child cone on that carrier. pullStrong takes the preimage of an ordinary inner strong carrier with an explicit increasing reindexing. Its finite prefixes are exactly preimages, while mapStrong prefixes are exactly images. Reflection.lean uses the explicit level-range inclusion, including dimension zero, to reindex an arbitrary safe refinement and proves safety by suffix restriction and the previously checked interval equivalence. Composing the pullback recovers the original carrier and selected levels. The finite-witness reflection remains to be connected; D02 is not yet scored. New proofs await CI.

FiniteReflection.lean pulls back positive-height finite witnesses directly, reindexing their finite selected heights and using the same child-cone correspondence as infinite reflection. It proves the complete frontier safety equivalence in the needed direction, gives push/pull on intrinsic finite boring approximations, and identifies them with the finite boring approximations contained in the outer carrier by finiteApproxEquiv. pushApprox_refinement checks containment under composition. This addresses D02 at the proof-source level, with no assumption of infinite realization inside the outer carrier for the inverse direction. Finite completion is used only for the forward map and empty case. The new declarations await CI and are not yet validated.
