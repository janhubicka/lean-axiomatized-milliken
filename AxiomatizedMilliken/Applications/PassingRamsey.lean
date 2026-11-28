import AxiomatizedMilliken.Applications.WordProfiles

/-!
# Passing-pattern Ramsey monoid on the actual word tree

Induct on the source height for an arbitrary finite labelled family.
The first ambient edge of each canonical image is the same letter
as in the source. This follows from the existing canonical child
geometry, not from the desired shape compatibility. All subsequent
padding preserves the profile by safety. The column-insertion lemma
then gives equality of the source and target profiles.

This proves the full-level preservation hypothesis without assuming
it, and hence instantiates the already established shape theorem.
-/

namespace AxiomatizedMilliken.Applications.WordProfiles
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.SingleTree
noncomputable section

variable {α : Type} [Finite α] (zero : α)

def appendAt {n : ℕ} (x : AtLevel (tree zero) n) (a : α) :
    AtLevel (tree zero) (n+1) :=
  (tower zero).encode (Fin.snoc ((tower zero).decode x) a)

theorem appendAt_val {n : ℕ} (x : AtLevel (tree zero) n) (a : α) :
    (appendAt zero x a).val = (labelling zero).childValue x.val a := by
  have he := congrArg Subtype.val ((tower zero).encode_decode x)
  calc
    (appendAt zero x a).val =
        appendNode zero ((tower zero).encode ((tower zero).decode x)).val a := rfl
    _ = appendNode zero x.val a := congrArg (fun y => appendNode zero y a) he
    _ = (labelling zero).childValue x.val a := (labelling_childValue zero x.val a).symm

theorem appendAt_last {n : ℕ} (x : AtLevel (tree zero) n) (a : α) :
    (tower zero).decode (appendAt zero x a) (Fin.last n) = a := by
  unfold appendAt
  rw [(tower zero).decode_encode]
  exact Fin.snoc_last _ _

theorem appendAt_split {n : ℕ} (x : AtLevel (tree zero) (n+1)) :
    appendAt zero (AtLevel.ancestor (tree zero) (Nat.le_succ n) x)
      ((tower zero).decode x (Fin.last n)) = x := by
  apply ((tower zero).levelEquiv (n+1)).injective
  change (tower zero).decode (appendAt zero _ _) = (tower zero).decode x
  unfold appendAt
  rw [(tower zero).decode_encode,(tower zero).decode_ancestor]
  change Fin.snoc (Fin.init ((tower zero).decode x))
    ((tower zero).decode x (Fin.last n)) = (tower zero).decode x
  exact Fin.snoc_init_self

abbrev image (R : (system zero).SafeStrong) {K : Type} {h : ℕ}
    (f : K → AtLevel (tree zero) h) :
    K → AtLevel (tree zero) (R.levels h) :=
  ShapeProfile.imageFamily (template zero) (certificate zero) (labelling zero) R f

/-- The first edge of a canonical gap preserves the actual source
letter. No profile assumption is used here. -/
theorem first_edge (R : (system zero).SafeStrong) {n : ℕ}
    (x : AtLevel (tree zero) (n+1)) :
    AtLevel.ancestor (tree zero)
        (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n)))
        (image zero R (id : AtLevel (tree zero) (n+1) → _) x) =
      appendAt zero
        (image zero R (id : AtLevel (tree zero) n → _)
          (AtLevel.ancestor (tree zero) (Nat.le_succ n) x))
        ((tower zero).decode x (Fin.last n)) := by
  apply AtLevel.ancestor_eq_of_le
  rw [appendAt_val]
  let p := AtLevel.ancestor (tree zero) (Nat.le_succ n) x
  let a := (tower zero).decode x (Fin.last n)
  have hx : (labelling zero).childValue p.val a = x.val :=
    (appendAt_val zero p a).symm.trans (congrArg Subtype.val (appendAt_split zero x))
  have hh := (labelling zero).ambientParam_child_above (R.strong 0) p.val a
  rw [hx] at hh
  exact hh

theorem first_lastColumn (R : (system zero).SafeStrong)
    {K : Type} {n : ℕ} (f : K → AtLevel (tree zero) (n+1)) :
    lastColumn zero (σ := fun _ : K => (0 : Fin 1))
      (truncateFamily (forest zero)
        (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n)))
        (σ := fun _ : K => (0 : Fin 1)) (image zero R f)) =
      lastColumn zero (σ := fun _ : K => (0 : Fin 1)) f := by
  funext k
  change (tower zero).decode
    (AtLevel.ancestor (tree zero)
      (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n)))
      (image zero R (id : AtLevel (tree zero) (n+1) → _) (f k)))
    (Fin.last (R.levels n)) =
      (tower zero).decode (f k) (Fin.last n)
  rw [first_edge zero R (f k),appendAt_last]

/-- Profile preservation for every finite labelled family follows
by induction on height. At height zero the entire image interval
is boring. At a successor height use the common appended letter
column and the already boring outer padding. -/
theorem image_profile (R : (system zero).SafeStrong) {K : Type} [Finite K]
    (h : ℕ) (f : K → AtLevel (tree zero) h) :
    (certificate zero).value (fun _ : K => (0 : Fin 1)) (image zero R f) =
      (certificate zero).value (fun _ : K => (0 : Fin 1)) f := by
  let σ : K → Fin 1 := fun _ => 0
  induction h with
  | zero =>
      let F := image zero R f
      have hsub : Set.range (tagFamily (forest zero) (σ := σ) F) ⊆
          (system zero).selectedNodes R.strong (R.levels 0) := by
        rw [ShapeProfile.tag_image (template zero) (certificate zero) (labelling zero) R f]
        exact Shape.paramNode_selected (labelling zero) R _
      have hb := (system zero).interval_mono hsub R.root_boring
      have he := (Certificate.interval_iff_value (template zero) (certificate zero)
        (Nat.zero_le (R.levels 0)) (σ := σ) F).mp hb
      have hroot : truncateFamily (forest zero) (Nat.zero_le (R.levels 0))
          (σ := σ) F = f := by
        funext k
        apply ((tower zero).levelEquiv 0).injective
        funext j
        exact Fin.elim0 j
      rw [hroot] at he
      exact he
  | succ n ih =>
      let hgap : R.levels n + 1 ≤ R.levels (n+1) :=
        Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n))
      let F := image zero R f
      let G := truncateFamily (forest zero) hgap (σ := σ) F
      let p := truncateFamily (forest zero) (Nat.le_succ n) (σ := σ) f
      have hsub : Set.range (tagFamily (forest zero) (σ := σ) F) ⊆
          (system zero).selectedNodes R.strong (R.levels (n+1)) := by
        rw [ShapeProfile.tag_image (template zero) (certificate zero) (labelling zero) R f]
        exact Shape.paramNode_selected (labelling zero) R _
      have hb := (system zero).interval_mono hsub (R.gaps_boring n)
      have hpad := (Certificate.interval_iff_value (template zero) (certificate zero)
        hgap (σ := σ) F).mp hb
      have hp : truncateFamily (forest zero) (Nat.le_succ (R.levels n))
          (σ := σ) G = image zero R p := by
        change truncateFamily (forest zero) (Nat.le_succ (R.levels n))
          (σ := σ) (truncateFamily (forest zero) hgap (σ := σ) F) = image zero R p
        rw [truncateFamily_comp]
        exact ShapeProfile.image_truncate (template zero) (certificate zero)
          (labelling zero) R (Nat.le_succ n) f
      have hc : lastColumn zero (σ := σ) G = lastColumn zero (σ := σ) f :=
        first_lastColumn zero R f
      have he := ih p
      change PassingPatterns.profile zero (columns zero (σ := σ) (image zero R p)) =
        PassingPatterns.profile zero (columns zero (σ := σ) p) at he
      have hstep : (certificate zero).value σ G = (certificate zero).value σ f := by
        change PassingPatterns.profile zero (columns zero (σ := σ) G) =
          PassingPatterns.profile zero (columns zero (σ := σ) f)
        rw [columns_succ zero G,columns_succ zero f,hp,hc]
        ext q
        rw [PassingPatterns.profile_insert,PassingPatterns.profile_insert,he]
      exact hpad.trans hstep

theorem preservesFull :
    ShapeProfile.PreservesFull (template zero) (certificate zero) (labelling zero) := by
  intro R h
  exact image_profile zero R h (id : AtLevel (tree zero) h → AtLevel (tree zero) h)

theorem passing_shape_compatibility :
    Shape.ReflectsAndPreserves (S := system zero) (labelling zero) :=
  ShapeProfile.shape_compatibility (template zero) (certificate zero)
    (labelling zero) (preservesFull zero)

/-- The actual monoid of canonical word maps with the masked-replay
boringness rule, with the fixed-prefix finite Ramsey conclusion. -/
def passingMonoid : Submonoid (Function.End (tree zero)) :=
  Shape.shapeMonoid (S := system zero) (labelling zero)
    (Shape.preserves_of_twoSided (labelling zero) (passing_shape_compatibility zero))

theorem passingRamsey (n k q : ℕ)
    (colour : Shape.Approx (S := system zero) (labelling zero) n k → Fin (q+1)) :
    ∃ (R : (system zero).SafeStrong)
      (hR : Shape.Fixed (labelling zero) R n) (c : Fin (q+1)),
      ∀ a : Shape.Approx (labelling zero) n k,
        colour (Shape.composeApprox (labelling zero)
          (Shape.preserves_of_twoSided (labelling zero) (passing_shape_compatibility zero))
          n k R hR a) = c :=
  Shape.shapeRamsey_of_twoSided (labelling zero) (passing_shape_compatibility zero)
    n k q colour

end
end AxiomatizedMilliken.Applications.WordProfiles
