import AxiomatizedMilliken.LevelTower
import AxiomatizedMilliken.Statements

/-!
# Intrinsic geometry of strong subtrees

A strong subtree is itself a rooted tree. Its levels are the full
selected frontiers, and its zero child is the unique next selected
node above the ambient zero child. No claim of literal ambient zero
padding is made for the rest of this gap.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Intrinsic

variable {T : AmbientTree} (R : StrongSubtree T)
    (z : T → T) (hz : ∀ x, x ⋖ z x)

abbrev Level (n : ℕ) := {x : T // x ∈ R.sourceLevel n}

def truncate {m n : ℕ} (h : m ≤ n) (x : Level R n) : Level R m :=
  ⟨R.sourceAncestorAt h x.property, (R.sourceAncestorAt_spec h x.property).1⟩

theorem truncate_le {m n : ℕ} (h : m ≤ n) (x : Level R n) :
    (truncate R h x).val ≤ x.val :=
  (R.sourceAncestorAt_spec h x.property).2

theorem truncate_eq_of_le {m n : ℕ} (h : m ≤ n) (x : Level R m) (y : Level R n)
    (hxy : x.val ≤ y.val) : truncate R h y = x := by
  apply Subtype.ext
  have hl := truncate_le R h y
  have he : T.level (truncate R h y).val = T.level x.val :=
    (truncate R h y).property.2.trans x.property.2.symm
  rcases le_total_of_directed hl hxy with h₁ | h₂
  · exact (T.eq_of_le_of_level_eq h₁ he.symm).symm
  · exact T.eq_of_le_of_level_eq h₂ he

theorem truncate_comp {l m n : ℕ} (hl : l ≤ m) (hm : m ≤ n)
    (x : Level R n) :
    truncate R hl (truncate R hm x) = truncate R (hl.trans hm) x := by
  symm
  apply truncate_eq_of_le
  exact (truncate_le R hl (truncate R hm x)).trans (truncate_le R hm x)

include hz in
theorem next_zero_exists {n : ℕ} (x : Level R n) :
    ∃ y : Level R (n + 1), z x.val ≤ y.val := by
  obtain ⟨y, hy, _⟩ := R.successor_unique n x.val x.property.1 x.property.2
    (z x.val) (hz x.val)
  exact ⟨⟨y, hy.1, hy.2.1⟩, hy.2.2⟩

def zero {n : ℕ} (x : Level R n) : Level R (n + 1) :=
  Classical.choose (next_zero_exists R z hz x)

theorem zero_above {n : ℕ} (x : Level R n) :
    z x.val ≤ (zero R z hz x).val :=
  Classical.choose_spec (next_zero_exists R z hz x)

def tower : LevelTower where
  Level := Level R
  finite := fun n => (R.sourceLevel_finite n).to_subtype
  root := ⟨R.root, R.root_mem, R.root_level⟩
  root_unique := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    change x ∈ R.sourceLevel 0 at hx
    rw [R.sourceLevel_zero_eq_singleton] at hx
    exact hx
  truncate := truncate R
  truncate_self := fun x => truncate_eq_of_le R _ x x le_rfl
  truncate_comp := truncate_comp R
  zero := zero R z hz
  truncate_zero := fun x => truncate_eq_of_le R _ x _
    ((hz x.val).le.trans (zero_above R z hz x))

end Intrinsic

namespace Refinement

variable {d : ℕ} {S : System d} (R : S.SafeStrong)

def tower (i : Fin d) : LevelTower :=
  Intrinsic.tower (R.strong i) (S.forest.zero i) (S.forest.zero_child i)

def forest : Forest d where
  tree i := (tower R i).ambient
  zero i := (tower R i).zeroNode
  zero_child i := (tower R i).zeroNode_child

/-- Decode a selected node at its genuine old ambient level. -/
def decode (i : Fin d) {n : ℕ} (x : AtLevel ((forest R).tree i) n) :
    AtLevel (S.forest.tree i) (R.levels n) :=
  let y := (tower R i).decode x
  ⟨y.val, y.property.2.trans (congrFun (R.synchronized i) n)⟩

theorem decode_mem (i : Fin d) {n : ℕ} (x : AtLevel ((forest R).tree i) n) :
    (decode R i x).val ∈ (R.strong i).carrier :=
  ((tower R i).decode x).property.1

def decodeNode {n : ℕ} (x : (forest R).Node n) : S.forest.Node (R.levels n) :=
  ⟨x.1, decode R x.1 x.2⟩

def decodeTuple {n : ℕ} (x : (forest R).Tuple n) : S.forest.Tuple (R.levels n) :=
  fun i => decode R i (x i)

theorem decode_ancestor (i : Fin d) {m n : ℕ} (h : m ≤ n)
    (x : AtLevel ((forest R).tree i) n) :
    decode R i (AtLevel.ancestor ((forest R).tree i) h x) =
      AtLevel.ancestor (S.forest.tree i) (R.strict.monotone h) (decode R i x) := by
  symm
  apply AtLevel.ancestor_eq_of_le
  change ((tower R i).decode (AtLevel.ancestor ((forest R).tree i) h x)).val ≤
    ((tower R i).decode x).val
  have he := (tower R i).decode_ancestor h x
  have hh := Intrinsic.truncate_le (R.strong i) h ((tower R i).decode x)
  exact le_of_eq_of_le (congrArg Subtype.val he) hh

theorem decodeNode_ancestor {m n : ℕ} (h : m ≤ n) (x : (forest R).Node n) :
    decodeNode R ((forest R).ancestor h x) =
      S.forest.ancestor (R.strict.monotone h) (decodeNode R x) := by
  rcases x with ⟨i, x⟩
  change (⟨i, decode R i (AtLevel.ancestor ((forest R).tree i) h x)⟩ :
    S.forest.Node (R.levels m)) =
    ⟨i, AtLevel.ancestor (S.forest.tree i) (R.strict.monotone h) (decode R i x)⟩
  rw [decode_ancestor]

theorem decode_ancestor_image {m n : ℕ} (h : m ≤ n) (X : Set ((forest R).Node n)) :
    decodeNode R '' ((forest R).ancestor h '' X) =
      S.forest.ancestor (R.strict.monotone h) '' (decodeNode R '' X) := by
  simp only [Set.image_image]
  apply congrArg (fun f : (forest R).Node n → S.forest.Node (R.levels m) => f '' X)
  funext x
  exact decodeNode_ancestor R h x

theorem decode_tupleSet {n : ℕ} (x : (forest R).Tuple n) :
    decodeNode R '' (forest R).tupleSet x = S.forest.tupleSet (decodeTuple R x) := by
  ext a
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, x i⟩, ⟨i, rfl⟩, rfl⟩

theorem decode_subset_selected {n : ℕ} (X : Set ((forest R).Node n)) :
    decodeNode R '' X ⊆ S.selectedNodes R.strong (R.levels n) := by
  rintro _ ⟨⟨i, x⟩, hx, rfl⟩
  exact decode_mem R i x

theorem decode_zeroStep (i : Fin d) {n : ℕ} (x : AtLevel ((forest R).tree i) n) :
    ((tower R i).decode ((forest R).zeroStep i x)) =
      (tower R i).zero ((tower R i).decode x) := by
  obtain ⟨⟨m, y⟩, hy⟩ := x
  have he : m = n := ((tower R i).level_eq_rank ⟨m, y⟩).symm.trans hy
  subst m
  rfl

/-- An intrinsic zero child follows the old zero child at the
mandatory first step, even if later padding is not literally zero. -/
theorem decode_zero_first (i : Fin d) {n : ℕ}
    (x : AtLevel ((forest R).tree i) n) :
    AtLevel.ancestor (S.forest.tree i)
      (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n)))
      (decode R i ((forest R).zeroStep i x)) =
        S.forest.zeroStep i (decode R i x) := by
  apply AtLevel.ancestor_eq_of_le
  change S.forest.zero i ((tower R i).decode x).val ≤
    ((tower R i).decode ((forest R).zeroStep i x)).val
  rw [decode_zeroStep]
  exact Intrinsic.zero_above (R.strong i) (S.forest.zero i) (S.forest.zero_child i)
    ((tower R i).decode x)

/-- First mandatory old successor of a selected endpoint. -/
def firstStep (n : ℕ) (x : (forest R).Node (n + 1)) :
    S.forest.Node (R.levels n + 1) :=
  S.forest.ancestor (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n))) (decodeNode R x)

end Refinement
end
end AxiomatizedMilliken
