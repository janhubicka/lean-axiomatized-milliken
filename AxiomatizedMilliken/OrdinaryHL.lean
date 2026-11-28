import AxiomatizedMilliken.Compression
import Milliken.GeneralTree.HeterogeneousUniversalMilliken
import Milliken.GeneralTree.HeterogeneousWedgeComponentCones

/-!
# Ordinary Halpern–Läuchli as the induction base

For positive dimension, the checked unrestricted heterogeneous HL theorem
of lean-milliken applies to the components of the common-root wedge.
The old tuple is recovered with its exact level and its coordinate tags.
Dimension zero is handled separately: the colour can depend on the
level even though the underlying tuple is empty.

We import only an existing unrestricted theorem, not a successor-operation
Ramsey theorem for the constrained system.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree

noncomputable section

namespace Forest

variable {d : ℕ} (F : Forest d)

def taggedTuple (x : Σ n : ℕ, F.Tuple n) :
    Fin d → WedgeNode F.tree :=
  fun i => WedgeNode.embed F.tree i (x.2 i).val

theorem taggedTuple_injective (hd : 0 < d) :
    Function.Injective F.taggedTuple := by
  rintro ⟨m, x⟩ ⟨n, y⟩ h
  let i₀ : Fin d := ⟨0, hd⟩
  have he : WedgeNode.embed F.tree i₀ (x i₀).val =
      WedgeNode.embed F.tree i₀ (y i₀).val := congrFun h i₀
  have hm := WedgeNode.ambient_level_embed F.tree hd i₀ (x i₀).val
  have hn := WedgeNode.ambient_level_embed F.tree hd i₀ (y i₀).val
  rw [(x i₀).property, he] at hm
  rw [(y i₀).property] at hn
  have hmn : m = n := by omega
  subst n
  have hxy : x = y := by
    funext i
    apply Subtype.ext
    have hi : WedgeNode.embed F.tree i (x i).val =
        WedgeNode.embed F.tree i (y i).val := congrFun h i
    exact le_antisymm
      ((WedgeNode.embed_le_embed_iff F.tree i _ _).mp (le_of_eq hi))
      ((WedgeNode.embed_le_embed_iff F.tree i _ _).mp (le_of_eq hi.symm))
  subst y
  rfl

/-- Extend the level-indexed colouring to arbitrary tuples of wedge nodes.
The chosen preimage is unique in positive dimension. -/
def taggedColour {q : ℕ}
    (colour : (Σ n : ℕ, F.Tuple n) → Fin (q + 1))
    (z : Fin d → WedgeNode F.tree) : Fin (q + 1) := by
  classical
  exact if h : ∃ x, F.taggedTuple x = z then colour (Classical.choose h) else 0

theorem taggedColour_taggedTuple (hd : 0 < d) {q : ℕ}
    (colour : (Σ n : ℕ, F.Tuple n) → Fin (q + 1))
    (x : Σ n : ℕ, F.Tuple n) :
    F.taggedColour colour (F.taggedTuple x) = colour x := by
  classical
  unfold taggedColour
  have h : ∃ y, F.taggedTuple y = F.taggedTuple x := ⟨x, rfl⟩
  rw [dif_pos h]
  rw [F.taggedTuple_injective hd (Classical.choose_spec h)]

/-- Every node in a component at wedge level n+1 is an original
coordinate node of level n. -/
theorem exists_tagged_at (hd : 0 < d) (i : Fin d) {n : ℕ}
    (z : WedgeNode F.tree)
    (hz : z ∈ (WedgeNode.componentStrong F.tree hd i).carrier)
    (hn : (WedgeNode.ambientTree F.tree hd).level z = n + 1) :
    ∃ x : AtLevel (F.tree i) n, WedgeNode.embed F.tree i x.val = z := by
  obtain ⟨x, hx⟩ := WedgeNode.exists_embed_of_mem_componentStrong F.tree hd i z hz
  have hl := WedgeNode.ambient_level_embed F.tree hd i x
  rw [hx, hn] at hl
  exact ⟨⟨x, by omega⟩, hx⟩

/-- Every actual child direction is retained by the wedge encoding. -/
theorem tagged_child (hd : 0 < d) (i : Fin d) {n : ℕ}
    (x : AtLevel (F.tree i) n) (y : AtLevel (F.tree i) (n + 1))
    (hxy : x.val ≤ y.val) :
    WedgeNode.embed F.tree i x.val ⋖ WedgeNode.embed F.tree i y.val := by
  let U := WedgeNode.ambientTree F.tree hd
  let a : U := WedgeNode.embed F.tree i x.val
  let b : U := WedgeNode.embed F.tree i y.val
  have ha : U.level a = n + 1 := by
    dsimp [a, U]
    rw [WedgeNode.ambient_level_embed, x.property]
  have hb : U.level b = n + 1 + 1 := by
    dsimp [b, U]
    rw [WedgeNode.ambient_level_embed, y.property]
  have hab : a ≤ b := (WedgeNode.embed_le_embed_iff F.tree i _ _).mpr hxy
  have hlt : a < b := by
    apply lt_of_le_of_ne hab
    intro he
    rw [he] at ha
    omega
  refine ⟨hlt, ?_⟩
  intro z haz hzb
  have h₁ : U.level a < U.level z := U.level_lt haz
  have h₂ : U.level z < U.level b := U.level_lt hzb
  omega

end Forest

namespace System

variable {d : ℕ} (S : System d)

/-- In the unprofiled case every skipped interval is boring. -/
theorem interval_unprofiled (hfree : S.profiled = ∅)
    {n h : ℕ} (X : Set (S.forest.Node h)) :
    S.BoringInterval n X := by
  intro t ht hn
  apply (S.rule t).boring_of_subset_ignored
  intro z hz
  exact Or.inl (by simp [hfree])

/-- One-step ordinary HL, retaining every actual immediate child.
The target is the second nonroot selected level so it is strictly
later than the complete demand level. -/
theorem oneStep_unprofiled (hfree : S.profiled = ∅) :
    S.OneStepProperty := by
  classical
  intro q colour
  by_cases hd : 0 < d
  · let U := WedgeNode.ambientTree S.forest.tree hd
    let P : Fin d → StrongSubtree U :=
      WedgeNode.componentStrong S.forest.tree hd
    obtain ⟨c, M, R, hM, hR, hmono⟩ :=
      heterogeneousFiniteSynchronizedHL_of_all_hdhl (U := U) d hd
        (fun Q => heterogeneousHDHL_unconditional d hd U Q)
        q P (fun n => n + 1)
        (WedgeNode.componentStrong_levels S.forest.tree hd)
        (S.forest.taggedColour colour)
    have hroot_mem (i : Fin d) : (R i).root ∈ (P i).carrier :=
      (hR i).1 (R i).root_mem
    have hroot_level (i : Fin d) : U.level (R i).root = M 0 :=
      (R i).root_level.trans (congrFun (hR i).2 0)
    let i₀ : Fin d := ⟨0, hd⟩
    have hM0 : 1 ≤ M 0 := by
      obtain ⟨x, hx⟩ := WedgeNode.exists_embed_of_mem_componentStrong
        S.forest.tree hd i₀ (R i₀).root (hroot_mem i₀)
      have hh := WedgeNode.ambient_level_embed S.forest.tree hd i₀ x
      change U.level (WedgeNode.embed S.forest.tree i₀ x) = _ at hh
      rw [hx, hroot_level i₀] at hh
      omega
    let r := M 0 - 1
    let H := M 2 - 1
    have h01 := hM (show 0 < 1 by decide)
    have h12 := hM (show 1 < 2 by decide)
    have hr : M 0 = r + 1 := by dsimp [r]; omega
    have hH : M 2 = H + 1 := by dsimp [H]; omega
    have hstrict : r + 1 < H := by dsimp [r, H]; omega
    have hroots (i : Fin d) : ∃ x : AtLevel (S.forest.tree i) r,
        WedgeNode.embed S.forest.tree i x.val = (R i).root :=
      S.forest.exists_tagged_at hd i (R i).root (hroot_mem i)
        ((hroot_level i).trans hr)
    let eta : S.forest.Tuple r := fun i => Classical.choose (hroots i)
    have heta (i : Fin d) : WedgeNode.embed S.forest.tree i (eta i).val =
        (R i).root := Classical.choose_spec (hroots i)
    have hrep (i : Fin d) (x : {a // a ∈ S.coneDemands eta (r + 1) i}) :
        ∃ y : AtLevel (S.forest.tree i) H,
          x.val.val ≤ y.val ∧
          WedgeNode.embed S.forest.tree i y.val ∈ (R i).sourceLevel 2 := by
      have hchild : (R i).root ⋖ WedgeNode.embed S.forest.tree i x.val.val := by
        rw [← heta i]
        exact S.forest.tagged_child hd i (eta i) x.val x.property
      obtain ⟨z, hz, hxz⟩ := (R i).exists_sourceLevel_descendant_in_childCone
        (show 0 < 2 by decide)
        (show (R i).root ∈ (R i).sourceLevel 0 from ⟨(R i).root_mem, (R i).root_level⟩)
        hchild
      have hzlev : U.level z = H + 1 :=
        hz.2.trans ((congrFun (hR i).2 2).trans hH)
      obtain ⟨y, hy⟩ := S.forest.exists_tagged_at hd i z ((hR i).1 hz.1) hzlev
      refine ⟨y, ?_, ?_⟩
      · rw [← hy] at hxz
        exact (WedgeNode.embed_le_embed_iff S.forest.tree i _ _).mp hxz
      · rw [hy]
        exact hz
    let L : S.Lift (S.coneDemands eta (r + 1)) H := {
      map := fun i x => Classical.choose (hrep i x)
      extends_node := fun i x => (Classical.choose_spec (hrep i x)).1
      boring := S.interval_unprofiled hfree _ }
    refine ⟨r, eta, c, S.interval_unprofiled hfree _, H, hstrict, L, ?_⟩
    intro x hx
    have htag (i : Fin d) :
        S.forest.taggedTuple ⟨H, L.newTuple x⟩ i ∈ (R i).sourceLevel 2 :=
      (Classical.choose_spec (hrep i (x i))).2
    have hcol := hmono 2 (S.forest.taggedTuple ⟨H, L.newTuple x⟩) htag
    rwa [S.forest.taggedColour_taggedTuple hd] at hcol
  · have he : d = 0 := by omega
    subst d
    let e (n : ℕ) : S.forest.Tuple n := fun i => Fin.elim0 i
    let L : S.Lift (S.coneDemands (e 0) 1) 2 :=
      S.zeroLift (by decide) (S.coneDemands (e 0) 1)
    refine ⟨0, e 0, colour ⟨2, e 2⟩, S.interval_refl _, 2, by decide, L, ?_⟩
    intro x hx
    have heq : L.newTuple x = e 2 := by
      funext i
      exact Fin.elim0 i
    rw [heq]

/-- Full ordinary dense HL follows by the same complete-level reduction
as the constrained theorem. The reduction does not change the profiled
coordinate set. -/
theorem denseMatrix_unprofiled (hfree : S.profiled = ∅) :
    S.DenseMatrixProperty := by
  apply Compression.denseMatrix_of_oneStep_compressions S
  intro a
  exact (Compression.system S a).oneStep_unprofiled hfree

end System
end
end AxiomatizedMilliken
