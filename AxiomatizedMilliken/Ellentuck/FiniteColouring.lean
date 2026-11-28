import AxiomatizedMilliken.Ellentuck.Amalgamation
import RamseySpace.FiniteColouring

/-!
# Independent recovery of finite Milliken from abstract Ellentuck

The abstract finite-approximation colouring theorem is already proved
in the pinned RamseySpace library. Apply it to the restricted boring
space. The only extra bridge is extension_of_containment, ensuring
that every intrinsic finite approximation in the homogeneous carrier
with the prescribed stem is an actual approximation of a point in
the homogeneous neighborhood.

This file deliberately does not import HeightFusion, HeightInduction,
or MillikenMain. In particular the topological proof and the direct
height-induction proof have no circular dependency.
-/

namespace AxiomatizedMilliken.Ellentuck
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.SingleTree
noncomputable section

variable (S : System 1)

/-- Finite colourings of intrinsic boring approximations recover the
same relative statement as the direct finite-height induction.
The fixed prefix can be an arbitrary safe containing tree's prefix. -/
theorem fixedStemMilliken_of_ellentuck : FixedStemMilliken S := by
  intro m ell q hm A colour
  let B := ofSafePoint S A
  let a := (boringSystem S).approx ell B
  let col : (boringSystem S).Approx m → Fin (q+1) :=
    fun b => colour (toFiniteBoring S b)
  have hne : ((boringSystem S).neighborhood a B).Nonempty :=
    ⟨B,(boringSystem S).le_refl B,rfl⟩
  obtain ⟨C,hCB,hmono⟩ :=
    RamseySpace.finiteApproximationColouring (boringEllentuck S) a B hne col
  let R := toSafe S C
  have hRA : R.Refines A := safeRefines_of_carrier S R A hCB.1
  have hprefix : r ell (R.strong 0) = r ell (A.strong 0) :=
    congrArg Subtype.val hCB.2
  have hCC : C ∈ (boringSystem S).neighborhood a C :=
    ⟨(boringSystem S).le_refl C,hCB.2⟩
  refine ⟨R,hRA,hprefix,col ((boringSystem S).approx m C),?_⟩
  intro b htr hb
  let b' := fromFiniteBoring S b
  have hb' : b'.val.carrier ⊆ C.val.carrier := by
    change (fromFiniteBoring S b).val.carrier ⊆ C.val.carrier
    rw [fromFiniteBoring_carrier S b]
    exact hb
  obtain ⟨X,hXC,hXb⟩ := extension_of_containment S b' C hb'
  have hbX : ofSafe S (toSafe S X) m = b := by
    apply finiteBoringApprox_ext S
    have he : (X.val.initialPart m) = b'.val.carrier :=
      congrArg (fun v : (boringSystem S).Approx m => v.val.carrier) hXb
    exact he.trans (fromFiniteBoring_carrier S b)
  have ht : ofSafe S (toSafe S X) ell = ofSafe S A ell :=
    (trunc_ofSafe S (toSafe S X) hm).symm.trans
      ((congrArg (fun v : FiniteBoringApprox S m => trunc S v ell) hbX).trans htr)
  have hXa : (boringSystem S).approx ell X = a := by
    apply Subtype.ext
    apply FiniteApprox.ext_carrier
    exact congrArg (fun v : FiniteBoringApprox S ell => v.val.carrier) ht
  have hX : X ∈ (boringSystem S).neighborhood a C := ⟨hXC,hXa⟩
  have h := hmono X hX C hCC
  change colour (toFiniteBoring S ((boringSystem S).approx m X)) =
    col ((boringSystem S).approx m C) at h
  rw [toFiniteBoring_approx S X m,hbX] at h
  exact h

end
end AxiomatizedMilliken.Ellentuck
