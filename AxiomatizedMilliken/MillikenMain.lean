import AxiomatizedMilliken.HeightInduction
import AxiomatizedMilliken.StabilizationFusion

namespace AxiomatizedMilliken.SingleTree

open Milliken Milliken.GeneralTree

/-- Relative Milliken for every finite height and fixed safe
initial segment of an arbitrary containing safe subtree. -/
theorem fixedStemMilliken (S : System 1) : FixedStemMilliken S :=
  fixedStemMilliken_of_dense S denseMatrix

/-- The manuscript's absolute partition theorem. -/
theorem milliken (S : System 1) : MillikenProperty S :=
  milliken_of_fixedStem S (fixedStemMilliken S)

/-- The manuscript's fixed full ambient initial-segment theorem. -/
theorem relativeMilliken (S : System 1) (ell m q : ℕ) (hm : ell ≤ m)
    (colour : FiniteBoringApprox S m → Fin (q+1)) :
    ∃ (R : S.SafeStrong) (c : Fin (q+1)), FixesBefore S R ell ∧
      ∀ a : FiniteBoringApprox S m,
        trunc S a ell = ofSafe S S.identitySafeStrong ell →
        a.val.carrier ⊆ (R.strong 0).carrier → colour a = c :=
  relativeMilliken_of_fixedStem S (fixedStemMilliken S) ell m q hm colour

end AxiomatizedMilliken.SingleTree
