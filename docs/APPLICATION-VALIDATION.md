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

## Second source batch and first application CI

Core revision edd22cf is fully verified (43/43, full transitive-axiom audit and fresh kernel replay, run 46187629570). Keep main at that exact head while checking the applications. The new LabelledRules module formalizes both directions of the B1–B3 descent, explicitly preserving repetitions and reconstructing the labelled test after deleting ignored endpoints. ProfileCertificate introduces sorted profile data and derives those three axioms from P1/P3/P4, with the induced hereditary system and exact one-step equivalence. Monotonicity is in the interface, but the general certificate's whole-interval equivalence and the count-profile packaging as a Certificate still require checking/development. The count-vector module has been preflighted for empty images and is imported alongside the new modules. Their audit endpoints are included in the full axiom report on this branch, without changing the stable core denominator. One draft PR will run the existing strict workflow. All application declarations remain unvalidated until CI.

## Adversarial audit / cleanup

Application run 46191128142 at 66d3864 still validated 43/43 core items, but failed in LabelledRules (the set-difference subtype binder was parsed as Type) and ProfileCount (the unfolded image-composition goal needed rfl). Both exact diagnostics are repaired. Certificate has not yet been checked because its imports failed. In the same branch batch, the core architecture is simplified without changing the direct Milliken induction or the mathematical statements; the known green core baseline stays on main. The profile/aged applications remain outside the core denominator. Whole-interval certificate equivalence, count packaging, passing-pattern and aged results still require work.

## Full abstract profile-representation source

ProfileRepresentation.lean supplies the remaining two general bridges. The whole-interval equivalence for arbitrary sorted certificates follows from the monotonicity sandwich and concatenation of adjacent equalities in the fixed profile poset. The count-vector construction is packaged as an actual Certificate with reverse order, coherent subset-image pullbacks and all four profile axioms; its induced system is proved to recover the original boring steps and intervals. Thus neither representation direction is left as an uninstantiated assumption. Four new endpoints are registered in the full audit. These are proposed proofs, not validated until the new module compiles. The 43-item core denominator is unchanged. The batch is staged off the active application PR while CI 46193902529 runs, avoiding a cancellation.

## Full-level source-profile bridge

ShapeProfile.lean proposes the exact general implication of the profile-certificate corollary, not a separate Ramsey argument. For any sorted certificate on a single labelled tree, preservation of the full source-level profile gives preservation for arbitrary labelled subfamilies by naturality. The canonical map commutes with ancestor truncation; equality of whole-interval profiles therefore transfers in both directions. Splitting the outer interval at its first mandatory edge removes the already boring padding and gives the actual ReflectsAndPreserves hypothesis. profileRamsey invokes the existing core shape theorem. Four new audit endpoints are registered. This does not prove any concrete certificate satisfies PreservesFull; passing patterns and the examples still need their own proof. All new declarations remain provisional until CI. The currently running cleanup PR is not advanced/cancelled.

## Passing-pattern column calculus

PassingPatterns.lean implements a concrete representation by sets of nonzero requirements (label,letter), rather than dependent partial functions. A realized requirement set is functional, so this tests exactly the same patterns as the paper. The profile of a column family always includes the empty pattern. A new column preserves the profile iff it is all zero or a zero-masked replay of an old column. The label-map pullback is the image of the requirements; inconsistent images cannot be realized. Coherent monotone pullbacks, the empty-label case and local zero completion are explicit. The mandatory successor step follows from equality of profiles under pullback along the parent map and inserting a common letter column. Nine audit endpoints are registered. The connection of these column sets to actual full word-tree levels and the resulting unconditional passing-pattern monoid theorem remain to be implemented. No new assumptions or dependencies, no new CI run while cleanup CI 46193902529 is active. All application proofs are still provisional pending checks.

## Concrete full word-tree certificate

WordProfiles.lean constructs the literal full word tree as the existing LevelTower with levels Fin n → α, truncation by castLE and zero extension by Fin.snoc. It supplies the alphabet labelling, relates actual ignored nodes to the zero last letter, and installs the passing-pattern column profile as a sorted Certificate. The exact masked-replay test is obtained via Certificate.step_of_family. This connects the concrete profile to the actual boring system rather than assuming a separate abstract tree. The remaining application step is PreservesFull for safe canonical maps, obtained by induction on full source levels using the common appended letter column and boring padding. It is not marked completed yet. Eight additional endpoints are registered. Both new modules are staged and not yet compiled.

## Passing-pattern corollary: complete proposed proof

PassingRamsey.lean proves preservation of the actual certificate for every finite labelled source family by induction on its height. The first-edge lemma uses only the canonical child geometry and the literal word-tree alphabet labelling. Root safety gives the base case; in the successor case the selected image has the same last letter at the first mandatory edge, the remaining padding is boring, and profile_insert transfers equality of the parent profiles. This yields PreservesFull, the precise two-sided shape compatibility, the monoid and passingRamsey for the actual finite map restrictions. Seven additional endpoints enter the full audit. This is complete proposed source for the passing-pattern example, not checked proof until CI. No change to the main mathematical assumptions or the verified core baseline. The further application examples and aged appendix are separate tasks.

## Checked cleanup checkpoint and accumulated application batch

The strict run 46193902529 at b10c9b72fa4e07767abdd14fff76c87eab5b75bf succeeded, including full audit and fresh replay. CountProfile (ProfileCount.lean), LabelledRules and ProfileCertificate passed their 14 application endpoint checks. Main now points to that exact verified revision. GitHub auto-merged/closed PR #1 when main advanced; advancing its old branch to ff6b02f did not trigger another PR run. Open a new draft PR for the accumulated profile and passing-pattern batch instead of advancing main or duplicating the existing main build. No new mathematical proof source is added in this status update. The 43 core obligations remain fully validated at the green baseline. The complete count-certificate packaging and interval bridge, ShapeProfile, PassingPatterns, WordProfiles and PassingRamsey remain unvalidated pending exact-head CI.

## First accumulated-batch diagnostics

CI 46197285265 at 17d44ebf61b5cabbe70b83ab31edd7c652f47bdc failed in ProfileRepresentation.lean only. A–G all passed the partial module/axiom audit (43/43); the validated baseline b10c9b7 is unchanged. The failure at the adjacent-step range rewrite is caused by the semireducible projection of the induced System's forest, despite the two displayed terms looking identical. Use the reducible toSystem abbreviation (same data and mathematical definition), explicit typed congruence for the range and direct equality composition for the profile values. The count certificate's value field needs the implicit height binder; introduce all binders explicitly, which also repairs the dependent naturality error. The recovered-step proof transports range equality by typed congruence instead of dependent rewriting. Apply the same explicit height binder preemptively in WordProfiles. The independent PassingPatterns column calculus no longer imports ShapeProfile, so the next CI can check it even if the representation bridge fails. No new application layers or mathematical assumptions. This is a consolidated repair batch; all affected declarations still require exact-head checking.

## Independent application progress ledger

The new proposed ledger application-tracks.json tracks 12 Section 5 obligations independently of the established 43-item core. P (five general-profile items), W (four word-tree/shape items), and X (three further examples) are equal-weight milestones, not effort estimates. Nine have proposed proof source; P01–P03 have clean exact-head evidence at b10c9b7 (three of twelve on this new application checklist). P04–P05 and W01–W04 are unverified. X01–X03 are open. The aged appendix has its own larger future scope and is excluded from both denominators. CI uses one fresh build and separate core/application partial axiom reports; the application report goes in applications/track-status.json within the same archived evidence. No changes to the existing 43 items or core mathematics. Staged while CI 46197870416 is running; the script changes need their own verification.

## Independent geometry and concrete witness batch

Extracted WordTree.lean from the already proposed WordProfiles and PassingRamsey modules, retaining all declaration names in their original namespace. The finite-word tower, alphabet labelling, append/ancestor facts and zero-letter endpoint fact now compile independently of general profile representation. JointConstraints.lean implements X01 on the actual single ternary word tree: singleton intervals are boring, the two children 01 and 12 have distinct parents 0 and 1, and their joint next-step frontier is not boring. The rule is literally the hereditary prohibition of simultaneous letters 1 and 2; by the count representation it also has a profile certificate. ParityWitness.lean establishes the arithmetic part of X02 on actual finite binary words: inserting opposite letters between the same prefix and suffix changes parity, and therefore no such map homogenizes the root colouring. The closed monoid construction/identification remains open, so X02 is not scored as implemented. X03 is open. The separate application ledger now has ten implemented of twelve. The known verified core and dependencies remain unchanged. All new source is staged pending CI; no speculative validation promotion.

## Larger application batch: representation compiles

Exact-head CI 46197870416 at e3d00b436b9dba7d2c57e789096ce162296ba69a validated all 43 core obligations and built ProfileRepresentation.lean, including the general interval theorem and count-certificate recovery. The new endpoints P04–P05 were not in that run's partial audit ledger; they are compiled but not yet promoted to validated. The only failing modules were PassingPatterns (one explicit argument to Set.image_empty) and ShapeProfile (system inference for imageFamily and dependent tagged image proofs). Corrected the former and explicitly specified the certificate-induced system U S P for the shape operations. Ancestor monotonicity is exposed with change; tagged image equality uses the checked paramNode_zero rather than an untyped rfl. Also preflighted downstream system parameters, the concrete word tower abbreviation, explicit certificate pullback binders and the joint-example singleton and parent proofs. The next single PR build combines these fixes, the independent application ledger, extraction of WordTree, and the joint/parity witnesses. No new core assumptions or pins. Main remains b10c9b7. P01–P03 remain fully verified at that baseline; P04–P05 have exact-head compilation evidence but await axiom checks.

## Actual counterexample to automatic shape compatibility

AlternatingPadding.lean proposes a proof of X03 using the actual binary WordTree, hereditary rule, FullSchedule and safeMaps interfaces. Even positions permit all padding, odd positions only ignored endpoints. The schedules with one-letter roots 0 and 1 and consecutive later levels yield safe canonical maps; the child-direction geometry computes their composite at the empty word as 01. No safe canonical map can have that image of the empty word, by the root boringness interval at the odd position. This directly proves failure of CompositionClosed and hence failure of PreservesBoring for this system. Eight axiom endpoints are included, and X03 now has proposed proof source. The 43 core obligations are unchanged. X02 still lacks the actual closed constant-column monoid construction. The active PR build is left intact; this batch remains on the staging branch pending the next diagnostics.

## Second consolidated application diagnostics and constant-column monoid

Run 46198519239 at aa06e327089a8befaa7ea30c3937d592dcb7529d gave clean partial axiom evidence for all 43 core items, P01–P05 and W01–W02: seven of twelve application milestones. The separate ledger and report scripts worked. Only WordTree.lean failed (five errors, all dependent Fin.snoc elaboration / explicit argument issues); ParityWitness, PassingPatterns, ProfileRepresentation and ShapeProfile built. Fix the three change expressions and the equality in appendNode_injective with explicit constant dependent codomain; supply the argument to Fin.snoc_init_self. ConstantColumns.lean proposes X02 on the literal equivalent list model of the full binary word tree: a common padding block at each height, the canonical injective level-synchronized child-direction data, closure under composition, root-surjectivity and the root-colouring obstruction. Full ambient product closedness follows from a local equation using only the parent/child and a reference parent/child. The proof of canonical strong-map identification is by this local characterization on binary words; no claim of a separate Lean equivalence of the list model with the LevelTower-based model. All twelve Section 5 milestones now have proposed proof source, but only seven have checked axiom evidence. The last staged AlternatingPadding example is included. One consolidated PR run for all changes. The aged appendix remains outside this denominator; main remains b10c9b7.

## Third consolidated application diagnostics

Run 46199372474 at b42cd2646226650dbe5e3e93484133157563fadc built WordTree, JointConstraints, ConstantColumns, ParityWitness, all five general-profile milestones and the profile-to-shape and abstract passing-pattern calculus. Both partial reports passed: 43/43 core, 9/12 application (P 5/5, W 2/4, X 2/3). Only WordProfiles (zero completion's nested restriction/truncation rewrite) and AlternatingPadding (strict schedule arithmetic under an unapplied lambda) failed. The new batch replaces the fragile rewrite by typed column equalities and transitivity, and exposes the schedule inequality before proving it. In the downstream PassingRamsey induction, two dependent rewrites are also replaced with explicit equality transport/composition, without changing any statements. The complete Section 5 proof source remains implemented; W03, W04 and X03 still await validation. Full release replay for the whole application branch remains pending. Main's exact checked core baseline is unchanged.

## Full application verification — release checkpoint

Exact-head run 46202022158 at 496dbabd920238fc9d8f42b00971f51a59e081bd succeeded, including all 43 core obligations, all twelve Section 5 application milestones (P 5/5, W 4/4, X 3/3), the complete transitive-axiom report and fresh kernel replay. Evidence artifact: https://github.com/janhubicka/lean-axiomatized-milliken/actions/runs/46202022158/artifacts/15286394741 . The verified revision was fast-forwarded to main and PR #2 merged. All appendix developments are descendants of that revision, not part of the checked checkpoint.

## Completed Section 5 checkpoint

All twelve application milestones (P 5/5, W 4/4, X 3/3) and all 43 core milestones passed full release verification, including transitive-axiom audit and fresh kernel replay, at [496dbabd](https://github.com/janhubicka/lean-axiomatized-milliken/commit/496dbabd920238fc9d8f42b00971f51a59e081bd) in [run 46202022158](https://github.com/janhubicka/lean-axiomatized-milliken/actions/runs/46202022158). Main was fast-forwarded to that revision. Earlier partial reports above are historical. The aged appendix is a separate 13-item scope; see [AGED-VALIDATION.md](AGED-VALIDATION.md).
