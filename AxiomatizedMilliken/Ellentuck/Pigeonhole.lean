import AxiomatizedMilliken.Ellentuck.Extension
import AxiomatizedMilliken.RelativeSingleton
import AxiomatizedMilliken.StabilizationFusion

/-!
# A.4 from the established relative one-step pigeonhole interface

There is no need to establish A.3 first: the one-step approximations
in a basic neighborhood are represented by actual safe points, and
are therefore among the contained intrinsic finite boring subtrees
already covered by the relative finite-colouring theorem.
-/

namespace AxiomatizedMilliken.Ellentuck
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.SingleTree
noncomputable section

variable (S : System 1)

def binaryColour {α : Type*} (O : Set α) (b : α) : Fin 2 := by
  classical
  exact if b ∈ O then 0 else 1

theorem binaryColour_homogeneous {α : Type*} (E O : Set α) (c : Fin 2)
    (h : ∀ b ∈ E, binaryColour O b = c) :
    E ⊆ O ∨ Disjoint E O := by
  classical
  by_cases hc : c = 0
  · left
    intro b hb
    by_contra hn
    have he := h b hb
    simp [binaryColour, hn, hc] at he
  · right
    apply Set.disjoint_left.mpr
    intro b hb ho
    have he := h b hb
    exact hc (he.symm.trans (by simp [binaryColour, ho]))

/-- The binary coloring of the actual approximation space is
transported to the already implemented intrinsic finite object. -/
theorem boringPigeonhole {n : ℕ} (a : (boringSystem S).Approx n)
    (B : (boringSystem S).Point) {d : ℕ}
    (hd : (boringFin S).HasDepth a B d)
    (O : Set ((boringSystem S).Approx (n+1))) :
    ∃ A, A ∈ (boringSystem S).levelNeighborhood d B ∧
      ((boringSystem S).oneStepApproximations a A ⊆ O ∨
        Disjoint ((boringSystem S).oneStepApproximations a A) O) := by
  classical
  let R := toSafe S B
  let col : FiniteBoringApprox S (n+1) → Fin 2 :=
    fun b => binaryColour O (fromFiniteBoring S b)
  cases n with
  | zero =>
      have hd0 := boringDepth_zero S a B hd
      subst d
      obtain ⟨Q,c,hQR,hcol⟩ := singleton_in_refinement_of_dense S denseMatrix R col
      let A := ofSafePoint S Q
      refine ⟨A, ⟨hQR.2 0, ?_⟩, ?_⟩
      · apply Subtype.ext
        exact r_zero_eq _ _
      · apply binaryColour_homogeneous _ O c
        intro b hb
        obtain ⟨X,hXA,hXb⟩ := hb
        have hsub : (ofSafe S (toSafe S X) 1).val.carrier ⊆ (Q.strong 0).carrier :=
          ((toSafe S X).strong 0).initialPart_subset 1 |>.trans hXA.1
        have he := hcol (ofSafe S (toSafe S X) 1) hsub
        change binaryColour O (fromFiniteBoring S (ofSafe S (toSafe S X) 1)) = c at he
        rw [fromFiniteBoring_ofSafe S X 1, hXb] at he
        exact he
  | succ k =>
      obtain ⟨j,hdj,htop⟩ := boringDepth_succ S a B hd
      let a' := toFiniteBoring S a
      have ha : a'.val.carrier ⊆ (R.strong 0).carrier :=
        depth_containment S a B hd
      obtain ⟨Q,hQR,_,hp,c,hcol⟩ :=
        relative_in_refinement_of_dense R denseMatrix a' ha j htop col
      let A := ofSafePoint S Q
      refine ⟨A,⟨hQR.2 0,?_⟩,?_⟩
      · apply Subtype.ext
        change r d (Q.strong 0) = r d B.val
        rw [hdj]
        exact hp
      · apply binaryColour_homogeneous _ O c
        intro b hb
        obtain ⟨X,hXA,hXb⟩ := hb
        let v := ofSafe S (toSafe S X) (k+2)
        have hv : v.val.carrier ⊆ (Q.strong 0).carrier :=
          ((toSafe S X).strong 0).initialPart_subset (k+2) |>.trans hXA.1
        have ht : trunc S v (k+1) = a' := by
          change trunc S (ofSafe S (toSafe S X) (k+2)) (k+1) = toFiniteBoring S a
          rw [trunc_ofSafe S (toSafe S X) (by omega : k+1 ≤ k+2)]
          rw [← toFiniteBoring_approx S X (k+1), hXA.2]
        have he := hcol v ht hv
        change binaryColour O (fromFiniteBoring S (ofSafe S (toSafe S X) (k+2))) = c at he
        rw [fromFiniteBoring_ofSafe S X (k+2), hXb] at he
        exact he

/-- The only remaining input to the imported abstract theorem is
the genuine boringness-sensitive A.3(2). This is a conditional
assembly statement, not the final unconditional result. -/
theorem boringEllentuck_of_amalgamation
    (amalgamation : ∀ {n : ℕ} (a : (boringSystem S).Approx n)
      (B : (boringSystem S).Point) {d : ℕ},
      (boringFin S).HasDepth a B d → ∀ {A : (boringSystem S).Point},
      (boringSystem S).le A B →
      ((boringSystem S).neighborhood a A).Nonempty →
      ∃ C, C ∈ (boringSystem S).levelNeighborhood d B ∧
        (boringSystem S).neighborhood a C ⊆ (boringSystem S).neighborhood a A) :
    RamseySpace.IsTopologicalRamseySpaceTextbook (S := boringSystem S) :=
  boringEllentuck_of_instance S {
    fin := boringFin S
    amalgamation_nonempty := boringAmalgamation_nonempty S
    amalgamation_refine := amalgamation
    pigeonhole := boringPigeonhole S }

end
end AxiomatizedMilliken.Ellentuck
