import AxiomatizedMilliken.Ellentuck.Space
import AxiomatizedMilliken.FiniteTransport
import Milliken.GeneralTree.SpliceAmalgamation

/-!
# Boring finite extension inside any containing safe tree

A.3(1) needs no new graft construction: pull the finite approximation
into the intrinsic system of the containing tree, complete it there,
and compose back. The depth hypothesis serves only to establish
containment. This also identifies the actual depth with the terminal
selected level used by the relative pigeonhole theorem.
-/

namespace AxiomatizedMilliken.Ellentuck
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.SingleTree
noncomputable section

variable (S : System 1)

theorem toFiniteBoring_approx (X : (boringSystem S).Point) (k : ℕ) :
    toFiniteBoring S ((boringSystem S).approx k X) = ofSafe S (toSafe S X) k := by
  apply finiteBoringApprox_ext S
  rfl

theorem fromFiniteBoring_ofSafe (X : (boringSystem S).Point) (k : ℕ) :
    fromFiniteBoring S (ofSafe S (toSafe S X) k) = (boringSystem S).approx k X := by
  rw [← toFiniteBoring_approx S X k]
  exact (finiteBoringEquiv S k).left_inv _

/-- Every finite boring subtree contained in a safe tree is
realized by a safe refinement of that tree. No depth or fixed prefix
is needed for the containing tree. -/
theorem extension_of_containment {n : ℕ} (a : (boringSystem S).Approx n)
    (A : (boringSystem S).Point) (ha : a.val.carrier ⊆ A.val.carrier) :
    ((boringSystem S).neighborhood a A).Nonempty := by
  let R := toSafe S A
  let b := toFiniteBoring S a
  have hb : b.val.carrier ⊆ (R.strong 0).carrier := ha
  let u := pullApprox R b hb
  let P := realize (Refinement.system R) u
  let Q := Refinement.compose R P
  have hQ : Q.Refines R := Refinement.compose_refines R P
  have hprefix : ofSafe S Q n = b := by
    change ofSafe S (Refinement.compose R P) n = b
    rw [← pushApprox_ofSafe R P n, ofSafe_realize (Refinement.system R) u]
    exact push_pullApprox R b hb
  refine ⟨ofSafePoint S Q, ?_, ?_⟩
  · change (Q.strong 0).carrier ⊆ A.val.carrier
    exact hQ.2 0
  · apply Subtype.ext
    apply FiniteApprox.ext_carrier
    exact congrArg (fun v : FiniteBoringApprox S n => v.val.carrier) hprefix

/-- Translate the actual restricted book finitization to the ordinary
one, retaining its exact depth, not merely a bound on depth. -/
theorem ordinaryDepth {n d : ℕ} (a : (boringSystem S).Approx n)
    (B : (boringSystem S).Point) (hd : (boringFin S).HasDepth a B d) :
    (generalBookFinitization (T S)).HasDepth a.val B.val d := hd

theorem depth_containment {n d : ℕ} (a : (boringSystem S).Approx n)
    (B : (boringSystem S).Point) (hd : (boringFin S).HasDepth a B d) :
    a.val.carrier ⊆ B.val.carrier := by
  have h := (bookLeFin_iff.mp (ordinaryDepth S a B hd).1).1
  exact h.trans (B.val.initialPart_subset d)

/-- A.3(1) follows immediately from containment and the finite
completion theorem. In particular there is no second proof of
ordinary strong-tree amalgamation. -/
theorem boringAmalgamation_nonempty {n : ℕ} (a : (boringSystem S).Approx n)
    (B : (boringSystem S).Point) {d : ℕ}
    (hd : (boringFin S).HasDepth a B d) :
    ∀ ⦃A : (boringSystem S).Point⦄,
      A ∈ (boringSystem S).levelNeighborhood d B →
        ((boringSystem S).neighborhood a A).Nonempty := by
  intro A hA
  apply extension_of_containment S a A
  have hsub : a.val.carrier ⊆ (r d B.val).carrier :=
    (bookLeFin_iff.mp (ordinaryDepth S a B hd).1).1
  have he : r d A.val = r d B.val := congrArg Subtype.val hA.2
  have hsub' : a.val.carrier ⊆ (r d A.val).carrier :=
    (congrArg (fun b : SFinite (T S) d => a.val.carrier ⊆ b.carrier) he).mpr hsub
  exact hsub'.trans (A.val.initialPart_subset d)

theorem boringDepth_zero (a : (boringSystem S).Approx 0)
    (B : (boringSystem S).Point) {d : ℕ}
    (hd : (boringFin S).HasDepth a B d) : d = 0 :=
  bookDepth_zero_of_empty a.val B.val (ordinaryDepth S a B hd)

/-- For a positive-height stem, book depth is exactly the source
level containing its terminal frontier, plus one. -/
theorem boringDepth_succ {k d : ℕ} (a : (boringSystem S).Approx (k+1))
    (B : (boringSystem S).Point) (hd : (boringFin S).HasDepth a B d) :
    ∃ j : ℕ, d = j+1 ∧ top S (toFiniteBoring S a) = (toSafe S B).levels j := by
  obtain ⟨j,he,hfront⟩ := bookDepth_succ_lastLevel a.val B.val
    (ordinaryDepth S a B hd)
  let R := realize S (toFiniteBoring S a)
  have hp : r (k+1) (R.strong 0) = a.val :=
    FiniteApprox.ext_carrier (realize_prefix S (toFiniteBoring S a))
  have hmax : (R.strong 0).sourceLevel k = maxLevel a.val := by
    rw [← maxLevel_r_succ, hp]
  obtain ⟨z,hz⟩ := (R.strong 0).sourceLevel_nonempty k
  have hzB : z ∈ B.val.sourceLevel j := hfront
    ((congrArg (fun C : Set (T S) => z ∈ C) hmax).mp hz)
  exact ⟨j,he,hz.2.symm.trans hzB.2⟩

end
end AxiomatizedMilliken.Ellentuck
