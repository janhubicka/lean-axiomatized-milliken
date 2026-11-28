import AxiomatizedMilliken.IntrinsicGeometry

/-!
# Pullback of the boring rule through a safe refinement

The new rule tests only the mandatory first old step; the remainder
of the gap is already boring for the entire outer frontier. This is
different from full-level compression, which tests the whole block.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Refinement

variable {d : ℕ} {S : System d} (R : S.SafeStrong)

def system : System d where
  forest := forest R
  profiled := S.profiled
  rule n := {
    allowed := {X | S.BoringStep (R.levels n) (firstStep R n '' X)}
    empty_mem := by
      change S.BoringStep (R.levels n) (firstStep R n '' (∅ : Set ((forest R).Node (n + 1))))
      rw [Set.image_empty]
      exact (S.rule _).boring_empty _
    downward := by
      intro X Y hXY hY
      exact S.step_mono (Set.image_mono hXY) hY }

theorem firstStep_ignored (n : ℕ) (x : (system R).forest.Node (n + 1))
    (hx : x ∈ (system R).ignored n) :
    firstStep R n x ∈ S.ignored (R.levels n) := by
  rcases x with ⟨i, x⟩
  rcases hx with hi | ⟨y, hy⟩
  · exact Or.inl hi
  · have he : (forest R).zeroStep i y = x := Subtype.ext hy
    subst x
    change (⟨i, AtLevel.ancestor (S.forest.tree i) _
      (decode R i ((forest R).zeroStep i y))⟩ : S.forest.Node (R.levels n + 1))
      ∈ S.ignored (R.levels n)
    rw [decode_zero_first]
    exact S.zeroStep_ignored i (decode R i y)

theorem boringStep_iff (n : ℕ) (X : Set ((system R).forest.Node (n + 1))) :
    (system R).BoringStep n X ↔ S.BoringStep (R.levels n) (firstStep R n '' X) := by
  change S.BoringStep (R.levels n) (firstStep R n '' (X \ (system R).ignored n)) ↔ _
  constructor
  · intro h
    have hz : firstStep R n '' (X ∩ (system R).ignored n) ⊆ S.ignored (R.levels n) := by
      rintro _ ⟨x, hx, rfl⟩
      exact firstStep_ignored R n x hx.2
    have hh := (S.rule (R.levels n)).boring_union_ignored h hz
    apply S.step_mono _ hh
    rintro _ ⟨x, hx, rfl⟩
    by_cases hi : x ∈ (system R).ignored n
    · exact Or.inr ⟨x, ⟨hx, hi⟩, rfl⟩
    · exact Or.inl ⟨x, ⟨hx, hi⟩, rfl⟩
  · intro h
    apply S.step_mono _ h
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx.1, rfl⟩

/-- A level in a half-open interval of selected levels lies in
one consecutive selected gap. The first selected level need not be zero. -/
theorem exists_gap (a : ℕ → ℕ) (ha : StrictMono a) {n h t : ℕ}
    (hn : a n ≤ t) (ht : t < a h) :
    ∃ j, n ≤ j ∧ j < h ∧ a j ≤ t ∧ t < a (j + 1) := by
  induction h with
  | zero =>
      have h0 := ha.monotone (Nat.zero_le n)
      omega
  | succ h ih =>
      by_cases hb : t < a h
      · obtain ⟨j, hjn, hjh, hjl, hjr⟩ := ih hb
        exact ⟨j, hjn, hjh.trans (Nat.lt_succ_self h), hjl, hjr⟩
      · have hnh : n ≤ h := by
          by_contra hnot
          have hh : h + 1 ≤ n := by omega
          have hle := ha.monotone hh
          omega
        exact ⟨h, hnh, Nat.lt_succ_self h, Nat.le_of_not_gt hb, ht⟩

theorem firstStep_ancestor_image {j h : ℕ} (hj : j < h)
    (X : Set ((forest R).Node h)) :
    firstStep R j '' ((forest R).ancestor (Nat.succ_le_of_lt hj) '' X) =
      S.forest.ancestor (Nat.succ_le_of_lt (R.strict hj)) '' (decodeNode R '' X) := by
  change S.forest.ancestor (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self j))) ''
    (decodeNode R '' ((forest R).ancestor (Nat.succ_le_of_lt hj) '' X)) = _
  rw [decode_ancestor_image R, S.forest.ancestor_image_comp]

/-- The main geometric transport: an intrinsic boring interval
corresponds to an old boring interval. Skipped outer padding is
safe by the full-frontier property, not by single-cell admissibility. -/
theorem boringInterval_iff {n h : ℕ} (X : Set ((system R).forest.Node h)) :
    (system R).BoringInterval n X ↔
      S.BoringInterval (R.levels n) (decodeNode R '' X) := by
  constructor
  · intro hX t ht hn
    obtain ⟨j, hjn, hjh, hjl, hjr⟩ := exists_gap R.levels R.strict hn ht
    by_cases he : t = R.levels j
    · subst t
      have hh := (boringStep_iff R j _).mp (hX j hjh hjn)
      rw [firstStep_ancestor_image R hjh X] at hh
      exact hh
    · have hstart : R.levels j + 1 ≤ t := by omega
      let Y := (forest R).ancestor (Nat.succ_le_of_lt hjh) '' X
      have hp := S.interval_mono (decode_subset_selected R Y) (R.gaps_boring j)
      rw [decode_ancestor_image R] at hp
      have hh := hp t hjr hstart
      rw [S.forest.ancestor_image_comp] at hh
      exact hh
  · intro hX j hjh hjn
    apply (boringStep_iff R j _).mpr
    rw [firstStep_ancestor_image R hjh X]
    exact hX (R.levels j) (R.strict hjh) (R.strict.monotone hjn)

/-- Root localization is safe, so admissibility is preserved and
reflected by an intrinsic safe refinement. -/
theorem admissible_iff {n : ℕ} (x : (system R).forest.Tuple n) :
    (system R).Admissible x ↔ S.Admissible (decodeTuple R x) := by
  unfold System.Admissible
  rw [boringInterval_iff R, ← decode_tupleSet R x]
  have hroot : S.BoringInterval 0
      (S.forest.ancestor (R.strict.monotone (Nat.zero_le n)) ''
        (decodeNode R '' (forest R).tupleSet x)) := by
    rw [← decode_ancestor_image R]
    exact S.interval_mono (decode_subset_selected R _) R.root_boring
  exact ((S.interval_split (Nat.zero_le _) (R.strict.monotone (Nat.zero_le n)) _).trans
    (and_iff_right hroot)).symm

end Refinement
end
end AxiomatizedMilliken
