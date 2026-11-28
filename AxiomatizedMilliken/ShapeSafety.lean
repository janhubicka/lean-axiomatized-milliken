import AxiomatizedMilliken.ShapeComposition
import AxiomatizedMilliken.FinitePrefix
import AxiomatizedMilliken.Refinement

/-!
# The one-sided retained-step hypothesis for shape composition

The exact word-tree hypothesis concerns only the first ambient edge
at each selected step. All other edges of an outer gap are already
boring on its entire selected frontier. This file translates that
hypothesis into boring interval preservation and safe composition.
No converse preservation is needed for the monoid conclusion.
-/

namespace AxiomatizedMilliken.Shape
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.SingleTree
noncomputable section

variable {S : System 1} {α : Type} (L : Labelling (T S) α)

abbrev param (R : S.SafeStrong) : T S → T S :=
  L.ambientParam (R.strong 0)

theorem param_level (R : S.SafeStrong) (x : T S) :
    (T S).level (param L R x) = R.levels ((T S).level x) :=
  (L.ambientParam_level (R.strong 0) x).trans
    (congrFun (R.synchronized 0) ((T S).level x))

def paramNode (R : S.SafeStrong) {n : ℕ} (z : S.forest.Node n) :
    S.forest.Node (R.levels n) := by
  rcases z with ⟨i,x⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact ⟨0,⟨param L R x.val,
    (param_level L R x.val).trans (congrArg R.levels x.property)⟩⟩

theorem paramNode_zero (R : S.SafeStrong) {n : ℕ} (x : AtLevel (T S) n) :
    paramNode L R ⟨0,x⟩ = (⟨0,⟨param L R x.val,
      (param_level L R x.val).trans (congrArg R.levels x.property)⟩⟩ :
        S.forest.Node (R.levels n)) := rfl

theorem paramNode_ancestor (R : S.SafeStrong) {n h : ℕ}
    (hn : n ≤ h) (x : S.forest.Node h) :
    paramNode L R (S.forest.ancestor hn x) =
      S.forest.ancestor (R.strict.monotone hn) (paramNode L R x) := by
  rcases x with ⟨i,x⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  apply congrArg (fun y : AtLevel (T S) (R.levels n) =>
    (⟨0,y⟩ : S.forest.Node (R.levels n)))
  symm
  apply AtLevel.ancestor_eq_of_le
  exact L.ambientParam_mono (R.strong 0) (AtLevel.ancestor_le (T S) hn x)

theorem paramNode_ancestor_image (R : S.SafeStrong) {n h : ℕ}
    (hn : n ≤ h) (X : Set (S.forest.Node h)) :
    paramNode L R '' (S.forest.ancestor hn '' X) =
      S.forest.ancestor (R.strict.monotone hn) '' (paramNode L R '' X) := by
  rw [Set.image_image,Set.image_image]
  apply congrArg (fun f : S.forest.Node h → S.forest.Node (R.levels n) => f '' X)
  funext x
  exact paramNode_ancestor L R hn x

theorem paramNode_selected (R : S.SafeStrong) {n : ℕ}
    (X : Set (S.forest.Node n)) :
    paramNode L R '' X ⊆ S.selectedNodes R.strong (R.levels n) := by
  rintro _ ⟨⟨i,x⟩,hx,rfl⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  exact L.ambientParam_mem (R.strong 0) x.val

/-- Image of a next-level family at the first old edge, rather than
at the far end of the padding interval. -/
def firstImage (R : S.SafeStrong) (n : ℕ) (X : Set (S.forest.Node (n+1))) :
    Set (S.forest.Node (R.levels n+1)) :=
  S.forest.ancestor (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n))) ''
    (paramNode L R '' X)

/-- The manuscript's weaker sufficient condition. Since the level
sets are finite, quantifying over sets is the same as finite families. -/
def PreservesBoring : Prop :=
  ∀ (R : S.SafeStrong) (n : ℕ) (X : Set (S.forest.Node (n+1))),
    S.BoringStep n X → S.BoringStep (R.levels n) (firstImage L R n X)

/-- The corresponding two-sided condition implies the one-sided
hypothesis without any additional geometric assumption. -/
def ReflectsAndPreserves : Prop :=
  ∀ (R : S.SafeStrong) (n : ℕ) (X : Set (S.forest.Node (n+1))),
    S.BoringStep n X ↔ S.BoringStep (R.levels n) (firstImage L R n X)

theorem preserves_of_twoSided (h : ReflectsAndPreserves L) : PreservesBoring L :=
  fun R n X => (h R n X).mp

theorem firstImage_ancestor (R : S.SafeStrong) {j h : ℕ}
    (hj : j < h) (X : Set (S.forest.Node h)) :
    firstImage L R j (S.forest.ancestor (Nat.succ_le_of_lt hj) '' X) =
      S.forest.ancestor (Nat.succ_le_of_lt (R.strict hj)) '' (paramNode L R '' X) := by
  unfold firstImage
  rw [paramNode_ancestor_image L R, S.forest.ancestor_image_comp]

/-- The outer padding is handled by heredity and the actual complete
outer frontier, not by a weaker transversal condition. -/
theorem interval_image (hp : PreservesBoring L) (R : S.SafeStrong)
    {n h : ℕ} (X : Set (S.forest.Node h)) (hX : S.BoringInterval n X) :
    S.BoringInterval (R.levels n) (paramNode L R '' X) := by
  intro t ht hn
  obtain ⟨j,hjn,hjh,hjl,hjr⟩ := Refinement.exists_gap R.levels R.strict hn ht
  by_cases he : t = R.levels j
  · subst t
    have hh := hp R j _ (hX j hjh hjn)
    rw [firstImage_ancestor L R hjh X] at hh
    exact hh
  · let Y := S.forest.ancestor (Nat.succ_le_of_lt hjh) '' X
    have hY := S.interval_mono (paramNode_selected L R Y) (R.gaps_boring j)
    change S.BoringInterval (R.levels j+1)
      (paramNode L R '' (S.forest.ancestor (Nat.succ_le_of_lt hjh) '' X)) at hY
    rw [paramNode_ancestor_image L R] at hY
    have hh := hY t hjr (by omega)
    rw [S.forest.ancestor_image_comp] at hh
    exact hh

abbrev imageTree (R Q : S.SafeStrong) :=
  L.imageStrong (R.strong 0) (Q.strong 0)

theorem imageTree_levels (R Q : S.SafeStrong) :
    (imageTree L R Q).levels = R.levels ∘ Q.levels := by
  funext k
  change (R.strong 0).levels ((Q.strong 0).levels k) = R.levels (Q.levels k)
  rw [R.synchronized 0,Q.synchronized 0]

theorem imageTree_frontier (R Q : S.SafeStrong) (k : ℕ) :
    S.selectedNodes (singleRows S (imageTree L R Q)) (R.levels (Q.levels k)) =
      paramNode L R '' S.selectedNodes Q.strong (Q.levels k) := by
  rw [selected_singleRows]
  ext z
  rcases z with ⟨i,z⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  constructor
  · rintro ⟨y,hy,he⟩
    have hyz : y = z := eq_of_heq (Sigma.mk.inj he).2
    subst y
    change z.val ∈ param L R '' (Q.strong 0).carrier at hy
    obtain ⟨x,hx,hxz⟩ := hy
    have hxlev : (T S).level x = Q.levels k :=
      R.strict.injective ((param_level L R x).symm.trans
        ((congrArg (T S).level hxz).trans z.property))
    let u : AtLevel (T S) (Q.levels k) := ⟨x,hxlev⟩
    refine ⟨⟨0,u⟩,hx,?_⟩
    exact congrArg (fun v : AtLevel (T S) (R.levels (Q.levels k)) =>
      (⟨0,v⟩ : S.forest.Node (R.levels (Q.levels k)))) (Subtype.ext hxz)
  · rintro ⟨⟨i,x⟩,hx,he⟩
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have hv : param L R x.val = z.val := congrArg Subtype.val
      (eq_of_heq (Sigma.mk.inj he).2 :
        (⟨param L R x.val,(param_level L R x.val).trans
          (congrArg R.levels x.property)⟩ :
            AtLevel (T S) (R.levels (Q.levels k))) = z)
    exact ⟨z,⟨x.val,hx,hv⟩,rfl⟩

/-- The actual ordinary strong image is safe under the one-sided
hypothesis. This is not an assumption of composition closure. -/
def imageSafe (hp : PreservesBoring L) (R Q : S.SafeStrong) : S.SafeStrong where
  levels := R.levels ∘ Q.levels
  strict := R.strict.comp Q.strict
  strong := singleRows S (imageTree L R Q)
  synchronized i := (singleRows_levels S (imageTree L R Q) i).trans
    (imageTree_levels L R Q)
  root_boring := by
    change S.BoringInterval 0
      (S.selectedNodes (singleRows S (imageTree L R Q)) (R.levels (Q.levels 0)))
    rw [imageTree_frontier L R Q 0]
    apply (S.interval_split (Nat.zero_le (R.levels 0))
      (R.strict.monotone (Nat.zero_le (Q.levels 0))) _).mpr
    constructor
    · rw [← paramNode_ancestor_image L R (Nat.zero_le (Q.levels 0))]
      exact S.interval_mono (paramNode_selected L R _) R.root_boring
    · exact interval_image L hp R _ Q.root_boring
  gaps_boring k := by
    change S.BoringInterval (R.levels (Q.levels k)+1)
      (S.selectedNodes (singleRows S (imageTree L R Q)) (R.levels (Q.levels (k+1))))
    rw [imageTree_frontier L R Q (k+1)]
    let h := Nat.succ_le_of_lt (Q.strict (Nat.lt_succ_self k))
    let e := Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self (Q.levels k)))
    apply (S.interval_split e (R.strict.monotone h) _).mpr
    constructor
    · rw [← paramNode_ancestor_image L R h]
      exact S.interval_mono (paramNode_selected L R _) (R.gaps_boring (Q.levels k))
    · exact interval_image L hp R _ (Q.gaps_boring k)

theorem param_imageSafe (hp : PreservesBoring L) (R Q : S.SafeStrong) :
    param L (imageSafe L hp R Q) = param L R ∘ param L Q :=
  L.ambientParam_imageStrong (R.strong 0) (Q.strong 0)

end
end AxiomatizedMilliken.Shape
