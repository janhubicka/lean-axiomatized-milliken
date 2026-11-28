import AxiomatizedMilliken.RelativeRefinement

/-!
# Shared finite-colouring interface

The empty-stem relative one-step result needs only the dense-matrix
theorem, finite reflection and composition. It does not depend on
height fusion. Both the direct finite-height induction and the abstract
Ellentuck route use it. The common statement FixedStemMilliken is kept
here so the two proofs can be compiled independently.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section
namespace SingleTree
variable (S : System 1)

/-- The empty-stem one-level theorem inside an arbitrary safe
containing tree, with no protected levels required. -/
theorem singleton_in_refinement_of_dense
    (hd : ∀ d : ℕ, ∀ U : System d, U.DenseMatrixProperty)
    (A : S.SafeStrong) {q : ℕ}
    (colour : FiniteBoringApprox S 1 → Fin (q+1)) :
    ∃ (R : S.SafeStrong) (c : Fin (q+1)), R.Refines A ∧
      ∀ a : FiniteBoringApprox S 1,
        a.val.carrier ⊆ (R.strong 0).carrier → colour a = c := by
  let L := Refinement.system A
  let col : FiniteBoringApprox L 1 → Fin (q+1) :=
    fun a => colour (pushApprox A a)
  obtain ⟨Q,c,hQ⟩ := empty_pigeonhole L col (hd 1 L)
  let R := Refinement.compose A Q
  have hRA : R.Refines A := Refinement.compose_refines A Q
  refine ⟨R,c,hRA,?_⟩
  intro a ha
  have haA : a.val.carrier ⊆ (A.strong 0).carrier := ha.trans (hRA.2 0)
  let b := pullApprox A a haA
  have hp : pushApprox A b = a := push_pullApprox A a haA
  have hb : b.val.carrier ⊆ (Q.strong 0).carrier := by
    apply (pushApprox_refinement A Q b).mp
    rw [hp]
    exact ha
  let B := realize L b
  have hB : (B.strong 0).initialPart 1 ⊆ (Q.strong 0).carrier :=
    (realize_prefix L b).symm ▸ hb
  have hc := hQ B hB
  change colour (pushApprox A (ofSafe L B 1)) = c at hc
  rw [ofSafe_realize L b,hp] at hc
  exact hc

/-- Relative finite Milliken statement, uniform in the containing
safe tree and fixed initial segment. Quantifies over intrinsic
finite boring approximations, not only realized copies. -/
def FixedStemMilliken : Prop :=
  ∀ m ell q : ℕ, ell ≤ m →
    ∀ A : S.SafeStrong, ∀ colour : FiniteBoringApprox S m → Fin (q+1),
      ∃ R : S.SafeStrong, R.Refines A ∧
        r ell (R.strong 0) = r ell (A.strong 0) ∧
        ∃ c : Fin (q+1), ∀ a : FiniteBoringApprox S m,
          trunc S a ell = ofSafe S A ell →
          a.val.carrier ⊆ (R.strong 0).carrier →
          colour a = c

end SingleTree
end
end AxiomatizedMilliken
