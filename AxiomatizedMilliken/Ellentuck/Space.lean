import AxiomatizedMilliken.Ellentuck.Restriction
import AxiomatizedMilliken.FinitePrefix
import Milliken.GeneralTree.PrefixFinitization
import Milliken.GeneralTree.GeneralClosed

/-!
# The boring strong-subtree space: A.1, A.2, and closedness

Use the pinned ordinary strong-tree approximation system, its literal
book finitization (carrier and maximal-level inclusion), and its
closedness theorem. The only extra point predicate is safety of every
finite prefix. No new abstract Ramsey-space theory or extra axiom.

A.3 and A.4 remain separate combinatorial obligations.
-/

namespace AxiomatizedMilliken.Ellentuck
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.SingleTree
noncomputable section

variable (S : System 1)

def BoringPoint (R : StrongSubtree (T S)) : Prop :=
  ∀ k : ℕ, SafePrefix S R k

def identityPoint :
    {R : (generalApproximationSystem (T S)).Point // BoringPoint S R} :=
  ⟨S.identitySafeStrong.strong 0, safePrefix_of_safe S S.identitySafeStrong⟩

def boringSystem : RamseySpace.ApproximationSystem :=
  restrict (generalApproximationSystem (T S)) (BoringPoint S) (identityPoint S)

def boringFin : RamseySpace.Finitization (boringSystem S) :=
  restrictFinitization (generalApproximationSystem (T S)) (BoringPoint S)
    (identityPoint S) (generalBookFinitization (T S))

/-- A safe ordinary tree supplies the synchronized single-coordinate
family used by the finite-colouring development. -/
def toSafe (X : (boringSystem S).Point) : S.SafeStrong where
  levels := X.val.levels
  strict := X.val.levels_strictMono
  strong := singleRows S X.val
  synchronized := singleRows_levels S X.val
  root_boring := by
    rw [selected_singleRows S X.val]
    exact (X.property 1).1 (by omega)
  gaps_boring j := by
    rw [selected_singleRows S X.val]
    exact (X.property (j+2)).2 j (by omega)

def ofSafePoint (R : S.SafeStrong) : (boringSystem S).Point :=
  ⟨R.strong 0, safePrefix_of_safe S R⟩

/-- No new limit construction: an ordinary strong-tree limit is safe
because each finite safety test is shared by a safe realizer. -/
theorem boringClosed : (boringSystem S).IsMetricallyClosed := by
  apply restrictClosed (generalApproximationSystem (T S)) (BoringPoint S)
    (identityPoint S) (generalIsMetricallyClosed (T S))
  intro X hX k
  obtain ⟨Y,hY,hYX⟩ := hX k
  have he : Y.initialPart k = X.initialPart k :=
    congrArg FiniteApprox.carrier hYX
  exact (safePrefix_congr S he).mp (hY k)

theorem boringTychonoffClosed : (boringSystem S).IsTychonoffClosed :=
  ((boringSystem S).isTychonoffClosed_iff_isClosedApproximationImage).2
    (boringClosed S)

/-- Identify the actual realized finite approximations in the
topological space with the intrinsic objects already used for Milliken. -/
def toFiniteBoring {k : ℕ} (a : (boringSystem S).Approx k) :
    FiniteBoringApprox S k := by
  refine ⟨a.val.toIntrinsic,?_⟩
  obtain ⟨R,hR,he⟩ := a.property
  change r k R = a.val at he
  rw [← he]
  exact (finiteBoring_iff_prefix S R k).mpr (hR k)

def fromFiniteBoring {k : ℕ} (a : FiniteBoringApprox S k) :
    (boringSystem S).Approx k :=
  (boringSystem S).approx k
    (ofSafePoint S (Classical.choose (exists_safe_realization S a)))

theorem fromFiniteBoring_carrier {k : ℕ} (a : FiniteBoringApprox S k) :
    (fromFiniteBoring S a).val.carrier = a.val.carrier :=
  Classical.choose_spec (exists_safe_realization S a)

def finiteBoringEquiv (k : ℕ) :
    (boringSystem S).Approx k ≃ FiniteBoringApprox S k where
  toFun := toFiniteBoring S
  invFun := fromFiniteBoring S
  left_inv a := by
    apply Subtype.ext
    apply FiniteApprox.ext_carrier
    exact fromFiniteBoring_carrier S (toFiniteBoring S a)
  right_inv a := by
    apply finiteBoringApprox_ext S
    exact fromFiniteBoring_carrier S a

/-- Exact final interface. The remaining A.3 and A.4 proofs must
construct the three fields of this instance for the specified
book finitization. No abstract theorem is reproved. -/
theorem boringEllentuck_of_instance
    (R : RamseySpace.AbstractRamseySpace (boringSystem S)) :
    RamseySpace.IsTopologicalRamseySpaceTextbook (S := boringSystem S) :=
  RamseySpace.abstractEllentuck_textbook R (boringTychonoffClosed S)

end
end AxiomatizedMilliken.Ellentuck
