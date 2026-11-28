import AxiomatizedMilliken.Ellentuck.Pigeonhole
import AxiomatizedMilliken.Ellentuck.ProtectedTail
import Milliken.GeneralTree.ProtectedTail

/-!
# Boring A.3(2) and the abstract Ellentuck theorem

Pull the witnessing safe refinement into the intrinsic system of B.
Protect its used terminal cones by the endpoint-completion schedule,
then compose back. The already proved ordinary protected-tail lemma
gives the exact neighborhood inclusion. No new Ramsey axiom enters.
-/

namespace AxiomatizedMilliken.Ellentuck
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.SingleTree
noncomputable section

variable (S : System 1)

/-- In dimension one, inclusion of the carrier implies inclusion
of the selected level sequence. -/
theorem safeRefines_of_carrier (X B : S.SafeStrong)
    (h : (X.strong 0).carrier ⊆ (B.strong 0).carrier) : X.Refines B := by
  constructor
  · rintro l ⟨k,rfl⟩
    obtain ⟨j,hj⟩ := StrongSubtree.selectedLevel_of_refines h k
    exact ⟨j,(congrFun (B.synchronized 0) j).symm.trans
      (hj.symm.trans (congrFun (X.synchronized 0) k))⟩
  · intro i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact h

theorem boringAmalgamation_refine {n : ℕ} (a : (boringSystem S).Approx n)
    (B : (boringSystem S).Point) {d : ℕ}
    (hd : (boringFin S).HasDepth a B d)
    {A : (boringSystem S).Point} (hAB : (boringSystem S).le A B)
    (hne : ((boringSystem S).neighborhood a A).Nonempty) :
    ∃ C, C ∈ (boringSystem S).levelNeighborhood d B ∧
      (boringSystem S).neighborhood a C ⊆ (boringSystem S).neighborhood a A := by
  cases n with
  | zero =>
      have hd0 := boringDepth_zero S a B hd
      subst d
      refine ⟨A,⟨hAB,?_⟩,Set.Subset.rfl⟩
      apply Subtype.ext
      exact r_zero_eq _ _
  | succ k =>
      obtain ⟨Z,hZA,hZa⟩ := hne
      let R := toSafe S B
      let X := toSafe S Z
      have hXB : X.Refines R := safeRefines_of_carrier S X R (hZA.trans hAB)
      let L := Refinement.system R
      let W := Refinement.pull R X hXB
      obtain ⟨j,hdj,htop⟩ := boringDepth_succ S a B hd
      have he : r (k+1) (X.strong 0) = a.val := congrArg Subtype.val hZa
      have ha : (X.strong 0).initialPart (k+1) = (toFiniteBoring S a).val.carrier :=
        congrArg FiniteApprox.carrier he
      have hXlev : X.levels k = R.levels j :=
        (congrFun (X.synchronized 0) k).symm.trans
          ((top_eq_of_realization S (toFiniteBoring S a) X ha).symm.trans htop)
      have hcut : W.levels k = j := R.strict.injective
        ((Refinement.pullIndices_spec R X hXB k).trans hXlev)
      let P := SingleTree.ProtectedTail.protectedTree W k
      have hfix : FixesBefore L P (j+1) := by
        have hh := SingleTree.ProtectedTail.fixes_prefix W k
        change FixesBefore L P (W.levels k+1) at hh
        rw [hcut] at hh
        exact hh
      let Q := Refinement.compose R P
      have hQR := Refinement.compose_refines R P
      obtain ⟨_,hp⟩ := compose_fixed_prefix R P j hfix
      let C := ofSafePoint S Q
      have htail : ∀ z ∈ (Q.strong 0).carrier,
          (∃ w ∈ (X.strong 0).sourceLevel k, w ≤ z) →
          z ∈ (X.strong 0).carrier := by
        intro z hz hw
        obtain ⟨w,hw,hwz⟩ := hw
        change z ∈ Refinement.nodeValue R 0 '' (P.strong 0).carrier at hz
        obtain ⟨v,hv,rfl⟩ := hz
        let u := Refinement.nodePreimage R 0 w (hXB.2 0 hw.1)
        have huval : Refinement.nodeValue R 0 u = w :=
          Refinement.nodeValue_preimage R 0 w _
        have hu : u ∈ (W.strong 0).carrier := by
          change Refinement.nodeValue R 0 u ∈ (X.strong 0).carrier
          rw [huval]
          exact hw.1
        have hul : (T L).level u = (W.strong 0).levels k := by
          change (T L).level u = Refinement.pullIndices R X hXB k
          apply Refinement.nodePreimage_level
          exact (hw.2.trans (congrFun (X.synchronized 0) k)).trans
            (Refinement.pullIndices_spec R X hXB k).symm
        have huv : u ≤ v := (Refinement.nodeValue_le_iff R 0 _ _).mp (by
          rw [huval]
          exact hwz)
        have hW := SingleTree.ProtectedTail.tail_confined W k v hv ⟨u,⟨hu,hul⟩,huv⟩
        exact hW
      refine ⟨C,⟨hQR.2 0,?_⟩,?_⟩
      · apply Subtype.ext
        change r d (Q.strong 0) = r d B.val
        rw [hdj]
        exact hp
      · intro Y hY
        have hYstem : r (k+1) Y.val = r (k+1) (X.strong 0) :=
          (congrArg Subtype.val hY.2).trans he.symm
        have hYX : Y.val.Refines (X.strong 0) :=
          refines_of_protected_tail (X.strong 0) (Q.strong 0) Y.val k hY.1 hYstem htail
        exact ⟨hYX.trans hZA,hY.2⟩

/-- All four axioms with the literal book finite order. -/
def boringRamseySpace : RamseySpace.AbstractRamseySpace (boringSystem S) where
  fin := boringFin S
  amalgamation_nonempty := boringAmalgamation_nonempty S
  amalgamation_refine := boringAmalgamation_refine S
  pigeonhole := boringPigeonhole S

/-- The manuscript's topological Ramsey-space conclusion, using the
pinned, already formalized abstract Ellentuck theorem. -/
theorem boringEllentuck :
    RamseySpace.IsTopologicalRamseySpaceTextbook (S := boringSystem S) :=
  RamseySpace.abstractEllentuck_textbook (boringRamseySpace S) (boringTychonoffClosed S)

end
end AxiomatizedMilliken.Ellentuck
