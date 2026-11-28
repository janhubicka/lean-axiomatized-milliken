import AxiomatizedMilliken.CompressionGeometry
import AxiomatizedMilliken.CutSelection

/-!
# Compression of the boring rule and the complete one-step reduction

The new hereditary rule tests the whole old interval. Ignoring a
compressed zero endpoint is legitimate because it follows the full old
zero path. Compression transports legal cells AND complete-frontier
boring lifts. The resulting reduction is independent of the subsequent
section stabilization and induction.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree CompressedSourceSelection

namespace Compression

variable {d : ℕ}

noncomputable def system (S : System d) (a : CompressedSourceSelection) : System d where
  forest := forest S.forest a
  profiled := S.profiled
  rule n := {
    allowed := {X | S.BoringInterval (a.indices n) (decodeNode S.forest a '' X)}
    empty_mem := by
      change S.BoringInterval (a.indices n)
        (decodeNode S.forest a '' (∅ : Set ((forest S.forest a).Node (n + 1))))
      rw [Set.image_empty]
      exact S.interval_empty _ _
    downward := by
      intro X Y hXY hY
      exact S.interval_mono (Set.image_mono hXY) hY }

theorem decode_ignored (S : System d) (a : CompressedSourceSelection)
    {n : ℕ} (x : (system S a).forest.Node (n + 1))
    (hx : x ∈ (system S a).ignored n)
    (t : ℕ) (ht : t < a.indices (n + 1)) (hn : a.indices n ≤ t) :
    S.forest.ancestor (Nat.succ_le_of_lt ht) (decodeNode S.forest a x)
      ∈ S.ignored t := by
  rcases x with ⟨i, x⟩
  rcases hx with hi | ⟨y, hy⟩
  · exact Or.inl hi
  · have he : (forest S.forest a).zeroStep i y = x := Subtype.ext hy
    change (⟨i, AtLevel.ancestor (S.forest.tree i) (Nat.succ_le_of_lt ht)
      (decode (S.forest.tree i) a x)⟩ :
        S.forest.Node (t + 1)) ∈ S.ignored t
    have hdecode : decode (S.forest.tree i) a x =
        S.forest.zeroTo i (a.strictMono.monotone (Nat.le_succ n))
          (decode (S.forest.tree i) a y) :=
      (congrArg (decode (S.forest.tree i) a) he).symm.trans
        (decode_zeroStep S.forest a i y)
    rw [hdecode]
    exact S.zeroTo_ancestor_ignored i
      (a.strictMono.monotone (Nat.le_succ n)) hn ht (decode (S.forest.tree i) a y)

/-- A step of the compression is boring exactly when the full old
block is boring, including all alternatives of the frontier. -/
theorem boringStep_iff (S : System d) (a : CompressedSourceSelection)
    (n : ℕ) (X : Set ((system S a).forest.Node (n + 1))) :
    (system S a).BoringStep n X ↔
      S.BoringInterval (a.indices n) (decodeNode S.forest a '' X) := by
  change S.BoringInterval (a.indices n)
    (decodeNode S.forest a '' (X \ (system S a).ignored n)) ↔ _
  constructor
  · intro h
    have hz : ∀ t (ht : t < a.indices (n + 1)), a.indices n ≤ t →
        S.forest.ancestor (Nat.succ_le_of_lt ht) ''
          (decodeNode S.forest a '' (X ∩ (system S a).ignored n)) ⊆ S.ignored t := by
      intro t ht hn z hz
      obtain ⟨y, ⟨x, hx, rfl⟩, rfl⟩ := hz
      exact decode_ignored S a x hx.2 t ht hn
    apply S.interval_mono _ (S.interval_zero_completion h hz)
    rintro z ⟨x, hx, rfl⟩
    by_cases hi : x ∈ (system S a).ignored n
    · exact Or.inr ⟨x, ⟨hx, hi⟩, rfl⟩
    · exact Or.inl ⟨x, ⟨hx, hi⟩, rfl⟩
  · intro h
    apply S.interval_mono _ h
    rintro z ⟨x, hx, rfl⟩
    exact ⟨x, hx.1, rfl⟩

/-- Every old step inside an interval of selected levels lies in
a unique constituent block (existence is all that is needed here). -/
theorem exists_cut_block (a : CompressedSourceSelection) {n h t : ℕ}
    (hn : a.indices n ≤ t) (ht : t < a.indices h) :
    ∃ j, n ≤ j ∧ j < h ∧ a.indices j ≤ t ∧ t < a.indices (j + 1) := by
  induction h with
  | zero =>
    rw [a.zero] at ht
    omega
  | succ h ih =>
    by_cases hb : t < a.indices h
    · obtain ⟨j, hjn, hjh, hjl, hjr⟩ := ih hb
      exact ⟨j, hjn, hjh.trans (Nat.lt_succ_self h), hjl, hjr⟩
    · have hnh : n ≤ h := by
        by_contra hnot
        have hh : h + 1 ≤ n := by omega
        have hle := a.strictMono.monotone hh
        omega
      exact ⟨h, hnh, Nat.lt_succ_self h, Nat.le_of_not_gt hb, ht⟩

theorem boringInterval_iff (S : System d) (a : CompressedSourceSelection)
    {n h : ℕ} (X : Set ((system S a).forest.Node h)) :
    (system S a).BoringInterval n X ↔
      S.BoringInterval (a.indices n) (decodeNode S.forest a '' X) := by
  constructor
  · intro hX t ht hn
    obtain ⟨j, hjn, hjh, hjl, hjr⟩ := exists_cut_block a hn ht
    have hb := (boringStep_iff S a j _).1 (hX j hjh hjn)
    change S.BoringInterval (a.indices j)
      (decodeNode S.forest a '' ((forest S.forest a).ancestor (Nat.succ_le_of_lt hjh) '' X)) at hb
    rw [decode_ancestor_image S.forest a (Nat.succ_le_of_lt hjh) X] at hb
    have hh := hb t hjr hjl
    rw [S.forest.ancestor_image_comp] at hh
    exact hh
  · intro hX j hjh hjn
    apply (boringStep_iff S a j _).2
    change S.BoringInterval (a.indices j)
      (decodeNode S.forest a '' ((forest S.forest a).ancestor (Nat.succ_le_of_lt hjh) '' X))
    rw [decode_ancestor_image S.forest a (Nat.succ_le_of_lt hjh) X]
    intro t ht hn
    rw [S.forest.ancestor_image_comp]
    exact hX t (ht.trans_le (a.strictMono.monotone (Nat.succ_le_of_lt hjh)))
      ((a.strictMono.monotone hjn).trans hn)

theorem admissible_iff (S : System d) (a : CompressedSourceSelection)
    {n : ℕ} (x : (system S a).forest.Tuple n) :
    (system S a).Admissible x ↔ S.Admissible (decodeTuple S.forest a x) := by
  unfold System.Admissible
  rw [boringInterval_iff S a]
  change S.BoringInterval (a.indices 0)
      (decodeNode S.forest a '' (forest S.forest a).tupleSet x) ↔
    S.BoringInterval 0 (S.forest.tupleSet (decodeTuple S.forest a x))
  calc
    S.BoringInterval (a.indices 0)
        (decodeNode S.forest a '' (forest S.forest a).tupleSet x) ↔
      S.BoringInterval (a.indices 0) (S.forest.tupleSet (decodeTuple S.forest a x)) :=
        Iff.of_eq (congrArg (S.BoringInterval (a.indices 0)) (decode_tupleSet S.forest a x))
    _ ↔ S.BoringInterval 0 (S.forest.tupleSet (decodeTuple S.forest a x)) := by rw [a.zero]

noncomputable def pullColour (S : System d) (a : CompressedSourceSelection)
    {q : ℕ} (colour : S.LevelTuple → Fin (q + 1)) :
    (system S a).LevelTuple → Fin (q + 1) :=
  fun x => colour ⟨a.indices x.1, decodeTuple S.forest a x.2⟩

noncomputable def encodeDemand (S : System d) (a : CompressedSourceSelection)
    {r n : ℕ} (eta : (system S a).forest.Tuple r) (i : Fin d)
    (x : {x // x ∈ S.coneDemands (decodeTuple S.forest a eta) (a.indices n) i}) :
    {x // x ∈ (system S a).coneDemands eta n i} :=
  ⟨encode (S.forest.tree i) a x.val, by
    change (eta i).val ≤ (encode (S.forest.tree i) a x.val).val
    apply (decode_le_iff (S.forest.tree i) a _ _).1
    have hp : (decode (S.forest.tree i) a (eta i)).val ≤ x.val.val :=
      x.property
    simpa only [decode_encode] using hp⟩

/-- Transport the complete dense map, not only a product of legal
cells. Every original demand at the cut is included. -/
noncomputable def decodeLift (S : System d) (a : CompressedSourceSelection)
    {r n H : ℕ} (eta : (system S a).forest.Tuple r)
    (L : (system S a).Lift ((system S a).coneDemands eta n) H) :
    S.Lift (S.coneDemands (decodeTuple S.forest a eta) (a.indices n)) (a.indices H) where
  map i x := decode (S.forest.tree i) a (L.map i (encodeDemand S a eta i x))
  extends_node i x := by
    have hh := (decode_le_iff (S.forest.tree i) a _ _).2
      (L.extends_node i (encodeDemand S a eta i x))
    simpa only [encodeDemand, decode_encode] using hh
  boring := by
    apply S.interval_mono _ ((boringInterval_iff S a _).1 L.boring)
    rintro z ⟨⟨i, x⟩, rfl⟩
    exact ⟨⟨i, L.map i (encodeDemand S a eta i x)⟩,
      ⟨⟨i, encodeDemand S a eta i x⟩, rfl⟩, rfl⟩

theorem denseAt_decode (S : System d) (a : CompressedSourceSelection)
    {q r n H : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (eta : (system S a).forest.Tuple r) (c : Fin (q + 1))
    (h : (system S a).DenseAt (pullColour S a colour) eta c n H) :
    S.DenseAt colour (decodeTuple S.forest a eta) c (a.indices n) (a.indices H) := by
  obtain ⟨L, hL⟩ := h
  refine ⟨decodeLift S a eta L, ?_⟩
  intro x hx
  let y : (i : Fin d) → {u // u ∈ (system S a).coneDemands eta n i} :=
    fun i => encodeDemand S a eta i (x i)
  have he : decodeTuple S.forest a
      (System.Lift.oldTuple (S := system S a) (X := (system S a).coneDemands eta n) y) =
        System.Lift.oldTuple (S := S)
          (X := S.coneDemands (decodeTuple S.forest a eta) (a.indices n)) x := by
    funext i
    exact decode_encode (S.forest.tree i) a (x i).val
  have hy : (system S a).Admissible
      (System.Lift.oldTuple (S := system S a) (X := (system S a).coneDemands eta n) y) := by
    apply (admissible_iff S a _).2
    rw [he]
    exact hx
  exact hL y hy

/-- The precise reduction used in the manuscript. To obtain high
density in S it is enough to solve one-step density in every full
compression of S. No partition theorem is assumed here. -/
theorem denseMatrix_of_oneStep_compressions (S : System d)
    (hOne : ∀ a : CompressedSourceSelection, (system S a).OneStepProperty) :
    S.DenseMatrixProperty := by
  classical
  apply S.denseMatrixProperty_iff.mpr
  intro q colour
  by_contra hn
  obtain ⟨a, ha⟩ := S.exists_obstructing_cuts colour hn
  obtain ⟨r, eta, c, he, H, hH, hL⟩ := hOne a q (pullColour S a colour)
  have he' := (admissible_iff S a eta).1 he
  have hm := denseAt_decode S a colour eta c hL
  exact ha r (decodeTuple S.forest a eta) c he'
    ⟨a.indices H, a.strictMono hH, hm⟩

end Compression
end AxiomatizedMilliken
