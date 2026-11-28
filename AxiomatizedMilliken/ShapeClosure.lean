import AxiomatizedMilliken.ShapeMonoid

/-!
# The weaker hypothesis in the manuscript's monoid remark

The partition conclusion uses only closure under composition of all
safe canonical maps. It does not use reflection of boring steps, or
even forward preservation, except as a sufficient condition for
that closure. This file checks that distinction with the same
finite-map approximation type and the already proved direct Milliken
theorem. No alternative Ramsey principle is invoked.
-/

namespace AxiomatizedMilliken.Shape
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.SingleTree
noncomputable section

variable {S : System 1} {α : Type} (L : Labelling (T S) α)

/-- Composition closure as a property of the actual set of maps. -/
def CompositionClosed : Prop :=
  ∀ f g : T S → T S, f ∈ safeMaps L → g ∈ safeMaps L →
    f ∘ g ∈ safeMaps L

theorem compositionClosed_of_preserves (hp : PreservesBoring L) :
    CompositionClosed L := by
  intro f g hf hg
  exact safeMaps_comp L hp hf hg

theorem compositionClosed_of_twoSided (hp : ReflectsAndPreserves L) :
    CompositionClosed L :=
  compositionClosed_of_preserves L (preserves_of_twoSided L hp)

/-- Even the weaker composition-only hypothesis supplies a submonoid. -/
def closedShapeMonoid (hc : CompositionClosed L) :
    Submonoid (Function.End (T S)) where
  carrier := safeMaps L
  one_mem' := identity_mem L
  mul_mem' := fun hf hg => hc _ _ hf hg

/-- Witness that composition of the restricted maps remains an
approximation, without choosing any particular geometric image. -/
def composeApprox_of_closed (hc : CompositionClosed L) (n k : ℕ)
    (R : S.SafeStrong) (hR : Fixed L R n) (a : Approx L n k) :
    Approx L n k := by
  refine ⟨fun x => param L R (a.val x),?_⟩
  obtain ⟨Q,hQ,he⟩ := a.property
  obtain ⟨P,hP⟩ := hc (param L R) (param L Q) ⟨R,rfl⟩ ⟨Q,rfl⟩
  refine ⟨P,?_,?_⟩
  · intro x hx
    have h := congrFun hP x
    change param L P x = param L R (param L Q x) at h
    exact h.trans ((congrArg (param L R) (hQ x hx)).trans (hR x hx))
  · funext x
    have h := congrFun hP x.val
    change param L P x.val = param L R (param L Q x.val) at h
    exact (congrArg (param L R) (congrFun he x)).trans h.symm

theorem composeApprox_of_closed_eq (hc : CompositionClosed L)
    (hp : PreservesBoring L) (n k : ℕ) (R : S.SafeStrong)
    (hR : Fixed L R n) (a : Approx L n k) :
    composeApprox_of_closed L hc n k R hR a =
      composeApprox L hp n k R hR a :=
  Subtype.ext rfl

/-- Composition closure is sufficient for the relative finite Ramsey
property of all canonical map restrictions. The underlying safe
carrier of a composite is contained in the outer carrier simply
because the range of the composite is contained in its range. -/
theorem shapeRamsey_of_compClosed (hc : CompositionClosed L)
    (n k q : ℕ) (colour : Approx L n k → Fin (q+1)) :
    ∃ (R : S.SafeStrong) (hR : Fixed L R n) (c : Fin (q+1)),
      ∀ a : Approx L n k,
        colour (composeApprox_of_closed L hc n k R hR a) = c := by
  obtain ⟨R,hRA,hprefix,c,hcol⟩ :=
    fixedStemMilliken S (n+k) n q (by omega) S.identitySafeStrong
      (transferColour L n k q colour)
  have hR : Fixed L R n := (fixed_iff_prefix L R n).mpr hprefix
  refine ⟨R,hR,c,?_⟩
  intro a
  obtain ⟨Q,hQ,ha⟩ := a.property
  obtain ⟨P,hPmap⟩ := hc (param L R) (param L Q) ⟨R,rfl⟩ ⟨Q,rfl⟩
  have hP : Fixed L P n := by
    intro x hx
    have h := congrFun hPmap x
    change param L P x = param L R (param L Q x) at h
    exact h.trans ((congrArg (param L R) (hQ x hx)).trans (hR x hx))
  have htr : trunc S (ofSafe S P (n+k)) n =
      ofSafe S S.identitySafeStrong n := by
    rw [trunc_ofSafe S P (by omega : n ≤ n+k)]
    apply finiteBoringApprox_ext S
    exact congrArg FiniteApprox.carrier ((fixed_iff_prefix L P n).mp hP)
  have hcar : (P.strong 0).carrier ⊆ (R.strong 0).carrier := by
    intro y hy
    have hyr : y ∈ Set.range (param L P) := by
      change y ∈ Set.range (L.ambientParam (P.strong 0))
      rw [L.ambientParam_range]
      exact hy
    obtain ⟨x,hx⟩ := hyr
    have h : param L P x = param L R (param L Q x) :=
      congrFun hPmap x
    have he : param L R (param L Q x) = y := h.symm.trans hx
    rw [← he]
    exact L.ambientParam_mem (R.strong 0) (param L Q x)
  have hsub : (ofSafe S P (n+k)).val.carrier ⊆ (R.strong 0).carrier :=
    ((P.strong 0).initialPart_subset (n+k)).trans hcar
  have h := hcol (ofSafe S P (n+k)) htr hsub
  rw [transferColour_ofSafe L n k q colour P hP] at h
  have he : composeApprox_of_closed L hc n k R hR a =
      mkApprox L n k P hP := by
    apply Subtype.ext
    funext x
    change param L R (a.val x) = param L P x.val
    exact (congrArg (param L R) (congrFun ha x)).trans
      (congrFun hPmap x.val).symm
  rw [he]
  exact h

/-- Literal two-sided retained-step hypothesis of the introductory
corollary, using the existing stronger one-sided result. -/
theorem shapeRamsey_of_twoSided (hp : ReflectsAndPreserves L)
    (n k q : ℕ) (colour : Approx L n k → Fin (q+1)) :
    ∃ (R : S.SafeStrong) (hR : Fixed L R n) (c : Fin (q+1)),
      ∀ a : Approx L n k,
        colour (composeApprox L (preserves_of_twoSided L hp) n k R hR a) = c :=
  shapeRamsey L (preserves_of_twoSided L hp) n k q colour

end
end AxiomatizedMilliken.Shape
