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
    have hh : AtLevel.ancestor (S.forest.tree i)
        (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n))) (decode R i x) =
          S.forest.zeroStep i (decode R i y) :=
      (congrArg (fun z => AtLevel.ancestor (S.forest.tree i)
        (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n))) (decode R i z)) he).symm.trans
        (decode_zero_first R i y)
    change (⟨i, AtLevel.ancestor (S.forest.tree i)
      (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n))) (decode R i x)⟩ :
        S.forest.Node (R.levels n + 1)) ∈ S.ignored (R.levels n)
    rw [hh]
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
  let k := Nat.succ_le_of_lt hj
  let e := Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self j))
  change ((S.forest.ancestor e) ∘ decodeNode R) '' ((forest R).ancestor k '' X) = _
  calc
    ((S.forest.ancestor e) ∘ decodeNode R) '' ((forest R).ancestor k '' X) =
        S.forest.ancestor e '' (decodeNode R '' ((forest R).ancestor k '' X)) :=
      by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨decodeNode R x, ⟨x, hx, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
    _ = S.forest.ancestor e '' (S.forest.ancestor (R.strict.monotone k) '' (decodeNode R '' X)) :=
      congrArg (fun Y => S.forest.ancestor e '' Y) (decode_ancestor_image R k X)
    _ = _ := S.forest.ancestor_image_comp e (R.strict.monotone k) _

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
      change S.BoringStep (R.levels j)
        (firstStep R j '' ((forest R).ancestor (Nat.succ_le_of_lt hjh) '' X)) at hh
      rw [firstStep_ancestor_image R hjh X] at hh
      exact hh
    · have hstart : R.levels j + 1 ≤ t := by omega
      let Y := (forest R).ancestor (Nat.succ_le_of_lt hjh) '' X
      have hp := S.interval_mono (decode_subset_selected R Y) (R.gaps_boring j)
      change S.BoringInterval (R.levels j + 1)
        (decodeNode R '' ((forest R).ancestor (Nat.succ_le_of_lt hjh) '' X)) at hp
      rw [decode_ancestor_image R (Nat.succ_le_of_lt hjh) X] at hp
      have hh := hp t hjr hstart
      rw [S.forest.ancestor_image_comp] at hh
      exact hh
  · intro hX j hjh hjn
    apply (boringStep_iff R j _).mpr
    change S.BoringStep (R.levels j)
      (firstStep R j '' ((forest R).ancestor (Nat.succ_le_of_lt hjh) '' X))
    rw [firstStep_ancestor_image R hjh X]
    exact hX (R.levels j) (R.strict hjh) (R.strict.monotone hjn)

/-- Root localization is safe, so admissibility is preserved and
reflected by an intrinsic safe refinement. -/
theorem admissible_iff {n : ℕ} (x : (system R).forest.Tuple n) :
    (system R).Admissible x ↔ S.Admissible (decodeTuple R x) := by
  change (system R).BoringInterval 0 ((forest R).tupleSet x) ↔
    S.BoringInterval 0 (S.forest.tupleSet (decodeTuple R x))
  have he := decode_tupleSet R x
  have hroot : S.BoringInterval 0
      (S.forest.ancestor (R.strict.monotone (Nat.zero_le n)) ''
        (decodeNode R '' (forest R).tupleSet x)) := by
    rw [← decode_ancestor_image R (Nat.zero_le n) ((forest R).tupleSet x)]
    exact S.interval_mono (decode_subset_selected R _) R.root_boring
  calc
    (system R).BoringInterval 0 ((forest R).tupleSet x) ↔
        S.BoringInterval (R.levels 0) (decodeNode R '' (forest R).tupleSet x) :=
      boringInterval_iff R _
    _ ↔ S.BoringInterval 0 (decodeNode R '' (forest R).tupleSet x) :=
      ((S.interval_split (Nat.zero_le _) (R.strict.monotone (Nat.zero_le n)) _).trans
        (and_iff_right hroot)).symm
    _ ↔ S.BoringInterval 0 (S.forest.tupleSet (decodeTuple R x)) :=
      Iff.of_eq (congrArg (S.BoringInterval 0) he)

end Refinement
end
end AxiomatizedMilliken
