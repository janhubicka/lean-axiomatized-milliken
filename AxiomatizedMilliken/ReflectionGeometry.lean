import AxiomatizedMilliken.RefinementComposition
import Milliken.AmbientChild

/-!
# Inverse geometry of intrinsic refinements

The value map is an order isomorphism onto the selected carrier.
The ambient immediate-child cone below an intrinsic child is
uniquely determined; comparisons within that cone are reflected.
These lemmas permit both finite and infinite reflection using the
preimage of the old carrier, without choosing new successors.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section
namespace Refinement

variable {d : ℕ} {S : System d} (R : S.SafeStrong)

theorem exists_nodeValue (i : Fin d) (z : S.forest.tree i)
    (hz : z ∈ (R.strong i).carrier) :
    ∃ x : (forest R).tree i, nodeValue R i x = z := by
  obtain ⟨j, hj⟩ := (R.strong i).carrier_levels z hz
  exact ⟨⟨j, ⟨z, hz, hj⟩⟩, rfl⟩

def nodePreimage (i : Fin d) (z : S.forest.tree i)
    (hz : z ∈ (R.strong i).carrier) : (forest R).tree i :=
  Classical.choose (exists_nodeValue R i z hz)

@[simp] theorem nodeValue_preimage (i : Fin d) (z : S.forest.tree i)
    (hz : z ∈ (R.strong i).carrier) :
    nodeValue R i (nodePreimage R i z hz) = z :=
  Classical.choose_spec (exists_nodeValue R i z hz)

theorem nodePreimage_level (i : Fin d) (z : S.forest.tree i)
    (hz : z ∈ (R.strong i).carrier) (j : ℕ)
    (hl : (S.forest.tree i).level z = R.levels j) :
    ((forest R).tree i).level (nodePreimage R i z hz) = j := by
  apply R.strict.injective
  have h := nodeValue_level R i (nodePreimage R i z hz)
  rw [nodeValue_preimage R i z hz] at h
  exact h.symm.trans hl

theorem nodePreimage_le (i : Fin d) (x : (forest R).tree i)
    (z : S.forest.tree i) (hz : z ∈ (R.strong i).carrier)
    (h : nodeValue R i x ≤ z) : x ≤ nodePreimage R i z hz :=
  (nodeValue_le_iff R i _ _).mp ((nodeValue_preimage R i z hz).symm ▸ h)

/-- An intrinsic child has an actual old child below it. The two
cones agree on all selected descendants of the outer subtree. -/
theorem child_cone_correspondence (i : Fin d)
    {x y : (forest R).tree i} (hxy : x ⋖ y) :
    ∃ u : S.forest.tree i, nodeValue R i x ⋖ u ∧
      ∀ w : (forest R).tree i, y ≤ w ↔ u ≤ nodeValue R i w := by
  have hv : nodeValue R i x < nodeValue R i y := by
    apply lt_of_le_of_ne ((nodeValue_le_iff R i x y).mpr hxy.le)
    intro he
    exact hxy.lt.ne (nodeValue_injective R i he)
  obtain ⟨u, hu, huy⟩ := (S.forest.tree i).exists_child_le_of_lt hv
  refine ⟨u, hu, fun w => ⟨?_, ?_⟩⟩
  · intro hw
    exact huy.trans ((nodeValue_le_iff R i y w).mpr hw)
  · exact direction_below R i x y w u hu hxy huy

/-- Pull back an ordinary strong tree using an explicitly prescribed
increasing reindexing. No safety of the inner tree is needed here. -/
def pullStrong (i : Fin d) (Q : StrongSubtree (S.forest.tree i))
    (hsub : Q.Refines (R.strong i)) (a : ℕ → ℕ) (ha : StrictMono a)
    (hl : ∀ k, Q.levels k = R.levels (a k)) :
    StrongSubtree ((forest R).tree i) where
  carrier := nodeValue R i ⁻¹' Q.carrier
  levels := a
  levels_strictMono := ha
  root := nodePreimage R i Q.root (hsub Q.root_mem)
  root_mem := by
    change nodeValue R i (nodePreimage R i Q.root (hsub Q.root_mem)) ∈ Q.carrier
    rw [nodeValue_preimage]
    exact Q.root_mem
  root_level := nodePreimage_level R i Q.root _ (a 0) (Q.root_level.trans (hl 0))
  root_below := by
    intro x hx
    apply (nodeValue_le_iff R i _ _).mp
    rw [nodeValue_preimage]
    exact Q.root_below _ hx
  carrier_levels := by
    intro x hx
    obtain ⟨k, hk⟩ := Q.carrier_levels (nodeValue R i x) hx
    exact ⟨k, R.strict.injective ((nodeValue_level R i x).symm.trans (hk.trans (hl k)))⟩
  predecessor_exists := by
    intro k x hx hxl
    have hxlev : (S.forest.tree i).level (nodeValue R i x) = Q.levels (k+1) :=
      (nodeValue_level R i x).trans ((congrArg R.levels hxl).trans (hl (k+1)).symm)
    obtain ⟨p, hp, hpl, hpx⟩ := Q.predecessor_exists k (nodeValue R i x) hx hxlev
    let y := nodePreimage R i p (hsub hp)
    have he : nodeValue R i y = p := nodeValue_preimage R i p _
    refine ⟨y, ?_, nodePreimage_level R i p _ (a k) (hpl.trans (hl k)), ?_⟩
    · change nodeValue R i y ∈ Q.carrier
      rw [he]
      exact hp
    · exact (nodeValue_le_iff R i y x).mp (he.symm ▸ hpx)
  successor_unique := by
    intro k x hx hxl y hxy
    have hxlev : (S.forest.tree i).level (nodeValue R i x) = Q.levels k :=
      (nodeValue_level R i x).trans ((congrArg R.levels hxl).trans (hl k).symm)
    obtain ⟨u, hu, hcone⟩ := child_cone_correspondence R i hxy
    obtain ⟨z, hz, huniq⟩ := Q.successor_unique k (nodeValue R i x) hx hxlev u hu
    let w := nodePreimage R i z (hsub hz.1)
    have he : nodeValue R i w = z := nodeValue_preimage R i z _
    refine ⟨w, ⟨?_, nodePreimage_level R i z _ (a (k+1)) (hz.2.1.trans (hl (k+1))), ?_⟩, ?_⟩
    · change nodeValue R i w ∈ Q.carrier
      rw [he]
      exact hz.1
    · apply (hcone w).mpr
      rw [he]
      exact hz.2.2
    · intro v hv
      apply nodeValue_injective R i
      rw [he]
      have hvl : (S.forest.tree i).level (nodeValue R i v) = Q.levels (k+1) :=
        (nodeValue_level R i v).trans ((congrArg R.levels hv.2.1).trans (hl (k+1)).symm)
      exact huniq _ ⟨hv.1, hvl, (hcone v).mp hv.2.2⟩

/-- The preimage construction is exact on every finite prefix. -/
theorem pullStrong_prefix (i : Fin d) (Q : StrongSubtree (S.forest.tree i))
    (hsub : Q.Refines (R.strong i)) (a : ℕ → ℕ) (ha : StrictMono a)
    (hl : ∀ k, Q.levels k = R.levels (a k)) (k : ℕ) :
    (pullStrong R i Q hsub a ha hl).initialPart k =
      nodeValue R i ⁻¹' Q.initialPart k := by
  ext x
  constructor
  · rintro ⟨hx,j,hj,hlev⟩
    exact ⟨hx,j,hj,(nodeValue_level R i x).trans ((congrArg R.levels hlev).trans (hl j).symm)⟩
  · rintro ⟨hx,j,hj,hlev⟩
    exact ⟨hx,j,hj,R.strict.injective ((nodeValue_level R i x).symm.trans (hlev.trans (hl j)))⟩

theorem mapStrong_prefix (i : Fin d) (Q : StrongSubtree ((forest R).tree i)) (k : ℕ) :
    (mapStrong R i Q).initialPart k = nodeValue R i '' Q.initialPart k := by
  ext z
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,j,hj,hlev⟩
    exact ⟨x,⟨hx,j,hj,R.strict.injective ((nodeValue_level R i x).symm.trans hlev)⟩,rfl⟩
  · rintro ⟨x,⟨hx,j,hj,hlev⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,j,hj,(nodeValue_level R i x).trans (congrArg R.levels hlev)⟩

end Refinement
end
end AxiomatizedMilliken
