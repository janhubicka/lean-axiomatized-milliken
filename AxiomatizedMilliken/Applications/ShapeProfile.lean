import AxiomatizedMilliken.Applications.ProfileRepresentation
import AxiomatizedMilliken.ShapeMonoid

/-!
# Full-level profile preservation implies shape compatibility

The certificate may have arbitrary partially ordered values. It
suffices to compare the full level families, as in the manuscript:
pullback gives the comparisons for subfamilies and repetitions.

A safe canonical map carries the interval between successive source
levels to a full outer gap. Profile equality detects that whole
interval. The outer padding after the first mandatory edge is
already boring, so the full-interval comparison is precisely the
retained-edge comparison used by the shape-monoid theorem.
-/

namespace AxiomatizedMilliken.Applications.ShapeProfile
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.SingleTree
noncomputable section

variable (S : System 1) (P : Certificate S.forest S.ignored)

abbrev U := Certificate.toSystem S P

variable {α : Type} (L : Shape.Labelling (T (U S P)) α)

def imageFamily (R : (U S P).SafeStrong) {K : Type} {h : ℕ}
    (f : K → AtLevel (T S) h) :
    K → AtLevel (T S) (R.levels h) :=
  fun x => ⟨Shape.param (S := U S P) L R (f x).val,
    (Shape.param_level (S := U S P) L R (f x).val).trans (congrArg R.levels (f x).property)⟩

/-- The source-facing hypothesis of the manuscript's profile
certificate criterion, on literal full level sets. -/
def PreservesFull : Prop :=
  ∀ (R : (U S P).SafeStrong) (h : ℕ),
    P.value (fun _ : AtLevel (T S) h => (0 : Fin 1))
      (imageFamily S P L R (id : AtLevel (T S) h → AtLevel (T S) h)) =
    P.value (fun _ : AtLevel (T S) h => (0 : Fin 1))
      (id : AtLevel (T S) h → AtLevel (T S) h)

/-- Naturality restricts full-level preservation to any labelled
family, including repetitions and the empty family. -/
theorem preserves_family (hp : PreservesFull S P L)
    (R : (U S P).SafeStrong) {K : Type} [Finite K] {h : ℕ}
    (f : K → AtLevel (T S) h) :
    P.value (fun _ : K => (0 : Fin 1)) (imageFamily S P L R f) =
      P.value (fun _ : K => (0 : Fin 1)) f := by
  let σ : AtLevel (T S) h → Fin 1 := fun _ => 0
  let g : AtLevel (T S) h → AtLevel (T S) (R.levels h) :=
    imageFamily S P L R id
  have he := congrArg (P.pull σ f) (hp R h)
  calc
    P.value (fun _ : K => (0 : Fin 1)) (imageFamily S P L R f) =
        P.pull σ f (P.value σ g) :=
      P.natural σ f g
    _ = P.pull σ f (P.value σ id) := he
    _ = P.value (fun _ : K => (0 : Fin 1)) f :=
      (P.natural σ f (id : AtLevel (T S) h → AtLevel (T S) h)).symm

theorem image_truncate (R : (U S P).SafeStrong)
    {K : Type} {n h : ℕ} (hn : n ≤ h) (f : K → AtLevel (T S) h) :
    truncateFamily S.forest (R.strict.monotone hn)
      (σ := fun _ : K => (0 : Fin 1)) (imageFamily S P L R f) =
    imageFamily S P L R
      (truncateFamily S.forest hn (σ := fun _ : K => (0 : Fin 1)) f) := by
  funext x
  apply AtLevel.ancestor_eq_of_le
  change L.ambientParam (R.strong 0) (AtLevel.ancestor (T S) hn (f x)).val ≤
    L.ambientParam (R.strong 0) (f x).val
  exact L.ambientParam_mono (R.strong 0) (AtLevel.ancestor_le (T S) hn (f x))

theorem tag_image (R : (U S P).SafeStrong)
    {K : Type} {h : ℕ} (f : K → AtLevel (T S) h) :
    Set.range (tagFamily S.forest (σ := fun _ : K => (0 : Fin 1))
      (imageFamily S P L R f)) =
    Shape.paramNode (S := U S P) L R ''
      Set.range (tagFamily S.forest (σ := fun _ : K => (0 : Fin 1)) f) := by
  have he (k : K) :
      Shape.paramNode (S := U S P) L R
        (⟨0,f k⟩ : S.forest.Node h) =
      tagFamily S.forest (σ := fun _ : K => (0 : Fin 1))
        (imageFamily S P L R f) k := by
    rw [Shape.paramNode_zero]
    rfl
  ext x
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨⟨0,f k⟩,⟨k,rfl⟩,he k⟩
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k,(he k).symm⟩

/-- Full-level equality implies preservation and reflection of all
intervals on all finite families. -/
theorem interval_of_full (hp : PreservesFull S P L)
    (R : (U S P).SafeStrong) {n h : ℕ} (hn : n ≤ h)
    (X : Set (S.forest.Node h)) :
    (U S P).BoringInterval n X ↔
      (U S P).BoringInterval (R.levels n) (Shape.paramNode (S := U S P) L R '' X) := by
  let A : Set (AtLevel (T S) h) := {x | (⟨0,x⟩ : S.forest.Node h) ∈ X}
  let f : A → AtLevel (T S) h := fun x => x.val
  let σ : A → Fin 1 := fun _ => 0
  have hX : Set.range (tagFamily S.forest (σ := σ) f) = X := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hz
      rcases z with ⟨i,x⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact ⟨⟨x,hz⟩,rfl⟩
  have hY : Set.range (tagFamily S.forest (σ := σ)
      (imageFamily S P L R f)) = Shape.paramNode (S := U S P) L R '' X := by
    rw [tag_image S P L R f,hX]
  have hs := Certificate.interval_iff_value S P hn (σ := σ) f
  have ht := Certificate.interval_iff_value S P (R.strict.monotone hn)
    (σ := σ) (imageFamily S P L R f)
  rw [hX] at hs
  rw [hY,image_truncate S P L R hn f,
    preserves_family S P L hp R f,
    preserves_family S P L hp R (truncateFamily S.forest hn (σ := σ) f)] at ht
  exact hs.trans ht.symm

/-- The precise two-sided retained-step hypothesis, not an
identification of the first edge with the far end of its padding. -/
theorem shape_compatibility (hp : PreservesFull S P L) :
    Shape.ReflectsAndPreserves (S := U S P) L := by
  intro R n X
  let V := U S P
  let h : R.levels n+1 ≤ R.levels (n+1) :=
    Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n))
  let Y := Shape.paramNode (S := U S P) L R '' X
  have hpad : V.BoringInterval (R.levels n+1) Y :=
    V.interval_mono (Shape.paramNode_selected (S := U S P) L R X) (R.gaps_boring n)
  have hsplit := V.interval_split (Nat.le_succ (R.levels n)) h Y
  have hfirst : V.BoringInterval (R.levels n) Y ↔
      V.BoringStep (R.levels n) (Shape.firstImage (S := U S P) L R n X) := by
    constructor
    · intro hb
      exact (ProfileCount.interval_succ_iff V _).mp ((hsplit.mp hb).1)
    · intro hb
      exact hsplit.mpr ⟨(ProfileCount.interval_succ_iff V _).mpr hb,hpad⟩
  exact (ProfileCount.interval_succ_iff V X).symm.trans
    ((interval_of_full S P L hp R (Nat.le_succ n) X).trans hfirst)

/-- The profile-certified finite-map Ramsey theorem, with its
actual finite restriction type and the fixed initial prefix. -/
theorem profileRamsey (hp : PreservesFull S P L)
    (n k q : ℕ) (colour : Shape.Approx (S := U S P) L n k → Fin (q+1)) :
    ∃ (R : (U S P).SafeStrong) (hR : Shape.Fixed (S := U S P) L R n) (c : Fin (q+1)),
      ∀ a : Shape.Approx (S := U S P) L n k,
        colour (Shape.composeApprox (S := U S P) L
          (Shape.preserves_of_twoSided (S := U S P) L (shape_compatibility S P L hp))
          n k R hR a) = c :=
  Shape.shapeRamsey_of_twoSided (S := U S P) L (shape_compatibility S P L hp) n k q colour

end
end AxiomatizedMilliken.Applications.ShapeProfile
