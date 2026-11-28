import AxiomatizedMilliken.OrdinaryHL

/-!
# The exact induction interface

This conditional assembly lemma identifies the remaining combinatorial
obligation: prove one-step density for k+1 profiled coordinates assuming
full dense matrices for every system with k profiled coordinates.
It deliberately quantifies over arbitrary total dimension and arbitrary
tree vectors at every step. No new Ramsey premise is declared as an axiom.
-/

namespace AxiomatizedMilliken

/-- The remaining successor step of the manuscript's induction. -/
def DimensionStep : Prop :=
  ∀ k : ℕ,
    (∀ d : ℕ, ∀ S : System d, S.profiled.card = k → S.DenseMatrixProperty) →
    ∀ d : ℕ, ∀ S : System d, S.profiled.card = k + 1 → S.OneStepProperty

/-- Once preliminary stabilization and the section-lift argument establish
DimensionStep, this lemma assembles the unconditional dense-matrix theorem.
In particular the induction is not on the number of all coordinates. -/
theorem denseMatrix_of_dimensionStep (hstep : DimensionStep) :
    ∀ d : ℕ, ∀ S : System d, S.DenseMatrixProperty := by
  have aux : ∀ k : ℕ, ∀ d : ℕ, ∀ S : System d,
      S.profiled.card = k → S.DenseMatrixProperty := by
    intro k
    induction k with
    | zero =>
        intro d S hk
        exact S.denseMatrix_unprofiled (Finset.card_eq_zero.mp hk)
    | succ k ih =>
        intro d S hk
        apply Compression.denseMatrix_of_oneStep_compressions S
        intro a
        exact hstep k ih d (Compression.system S a) hk
  intro d S
  exact aux S.profiled.card d S rfl

end AxiomatizedMilliken
