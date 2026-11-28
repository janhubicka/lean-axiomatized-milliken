import AxiomatizedMilliken.Tree

/-!
# Boring intervals and safe maps of complete frontiers

The rule is tested on the whole set of labelled (coordinate-tagged)
endpoints at each skipped level. Admissibility of individual cells
does not replace this test.
-/

namespace AxiomatizedMilliken

structure System (d : ℕ) where
  forest : Forest d
  profiled : Finset (Fin d)
  rule : (n : ℕ) → BoringFamily (forest.Node (n + 1))

namespace System

variable {d : ℕ} (S : System d)

/-- Ignored endpoints: independent coordinates, or a distinguished zero
child of a node at the preceding level. -/
def ignored (n : ℕ) : Set (S.forest.Node (n + 1)) :=
  {x | x.1 ∉ S.profiled ∨
    ∃ y : AtLevel (S.forest.tree x.1) n,
      (S.forest.zeroStep x.1 y).val = x.2.val}

def BoringStep (n : ℕ) (X : Set (S.forest.Node (n + 1))) : Prop :=
  (S.rule n).Boring (S.ignored n) X

theorem step_mono {n : ℕ} {X Y : Set (S.forest.Node (n + 1))}
    (hXY : X ⊆ Y) (hY : S.BoringStep n Y) : S.BoringStep n X :=
  (S.rule n).boring_mono hXY hY

theorem zeroStep_ignored (i : Fin d) {n : ℕ}
    (x : AtLevel (S.forest.tree i) n) :
    (⟨i, S.forest.zeroStep i x⟩ : S.forest.Node (n + 1)) ∈ S.ignored n :=
  Or.inr ⟨x, rfl⟩

/-- All old steps from n up to h-1 are boring for the complete
endpoint family X. In particular the interval of length zero is boring. -/
def BoringInterval (n : ℕ) {h : ℕ} (X : Set (S.forest.Node h)) : Prop :=
  ∀ (t : ℕ) (ht : t < h), n ≤ t →
    S.BoringStep t (S.forest.ancestor (Nat.succ_le_of_lt ht) '' X)

theorem interval_mono {n h : ℕ} {X Y : Set (S.forest.Node h)}
    (hXY : X ⊆ Y) (hY : S.BoringInterval n Y) :
    S.BoringInterval n X := by
  intro t ht hn
  apply S.step_mono _ (hY t ht hn)
  rintro z ⟨x, hx, rfl⟩
  exact ⟨x, hXY hx, rfl⟩

theorem interval_empty (n h : ℕ) :
    S.BoringInterval n (∅ : Set (S.forest.Node h)) := by
  intro t ht hn
  simpa only [BoringStep, Set.image_empty] using
    (S.rule t).boring_empty (S.ignored t)

theorem interval_refl {h : ℕ} (X : Set (S.forest.Node h)) :
    S.BoringInterval h X := by
  intro t ht hn
  omega

theorem interval_suffix {m n h : ℕ} {X : Set (S.forest.Node h)}
    (hmn : m ≤ n) (hX : S.BoringInterval m X) :
    S.BoringInterval n X :=
  fun t ht hn => hX t ht (hmn.trans hn)

/-- Inactive endpoints may follow zero rays while an active family moves
through a boring interval. This is the exact safe-completion operation. -/
theorem interval_zero_completion {n h : ℕ}
    {X Y : Set (S.forest.Node h)} (hX : S.BoringInterval n X)
    (hY : ∀ (t : ℕ) (ht : t < h), n ≤ t →
      S.forest.ancestor (Nat.succ_le_of_lt ht) '' Y ⊆ S.ignored t) :
    S.BoringInterval n (X ∪ Y) := by
  intro t ht hn
  rw [Set.image_union]
  exact (S.rule t).boring_union_ignored (hX t ht hn) (hY t ht hn)

/-- Splitting an interval at an intermediate complete level is exact. -/
theorem interval_split {m n h : ℕ} (hmn : m ≤ n) (hnh : n ≤ h)
    (X : Set (S.forest.Node h)) :
    S.BoringInterval m X ↔
      S.BoringInterval m (S.forest.ancestor hnh '' X) ∧
      S.BoringInterval n X := by
  have himage (t : ℕ) (ht : t < n) :
      S.forest.ancestor (Nat.succ_le_of_lt ht) '' (S.forest.ancestor hnh '' X) =
        S.forest.ancestor (Nat.succ_le_of_lt (lt_of_lt_of_le ht hnh)) '' X := by
    rw [Set.image_image]
    apply congrArg (fun f : S.forest.Node h → S.forest.Node (t + 1) => f '' X)
    funext x
    exact S.forest.ancestor_comp (Nat.succ_le_of_lt ht) hnh x
  constructor
  · intro hX
    refine ⟨?_, S.interval_suffix hmn hX⟩
    intro t ht hmt
    rw [himage t ht]
    exact hX t (lt_of_lt_of_le ht hnh) hmt
  · rintro ⟨hpre, hpost⟩ t ht hmt
    by_cases htn : t < n
    · have hh := hpre t htn hmt
      rw [himage t htn] at hh
      exact hh
    · exact hpost t ht (Nat.le_of_not_gt htn)

def Admissible {n : ℕ} (x : S.forest.Tuple n) : Prop :=
  S.BoringInterval 0 (S.forest.tupleSet x)

abbrev Demands (n : ℕ) := (i : Fin d) → Set (AtLevel (S.forest.tree i) n)

structure Lift {n : ℕ} (X : S.Demands n) (H : ℕ) where
  map : (i : Fin d) → {x // x ∈ X i} → AtLevel (S.forest.tree i) H
  extends_node : ∀ i x, x.val.val ≤ (map i x).val
  boring : S.BoringInterval n
    (Set.range (fun p : Σ i : Fin d, {x // x ∈ X i} =>
      (⟨p.1, map p.1 p.2⟩ : S.forest.Node H)))

namespace Lift

variable {S : System d} {n H : ℕ} {X : S.Demands n}
    (L : S.Lift X H)

def oldTuple (x : (i : Fin d) → {a // a ∈ X i}) : S.forest.Tuple n :=
  fun i => (x i).val

def newTuple (x : (i : Fin d) → {a // a ∈ X i}) : S.forest.Tuple H :=
  fun i => L.map i (x i)

theorem tuple_interval (x : (i : Fin d) → {a // a ∈ X i}) :
    S.BoringInterval n (S.forest.tupleSet (L.newTuple x)) := by
  apply S.interval_mono _ L.boring
  rintro z ⟨i, rfl⟩
  exact ⟨⟨i, x i⟩, rfl⟩

theorem tuple_ancestor (hn : n ≤ H)
    (x : (i : Fin d) → {a // a ∈ X i}) :
    S.forest.ancestor hn '' S.forest.tupleSet (L.newTuple x) =
      S.forest.tupleSet (oldTuple (S := S) (X := X) x) := by
  ext z
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    change (⟨i, (x i).val⟩ : S.forest.Node n) =
      ⟨i, AtLevel.ancestor (S.forest.tree i) hn (L.map i (x i))⟩
    rw [AtLevel.ancestor_eq_of_le _ hn _ _ (L.extends_node i (x i))]
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i, L.map i (x i)⟩, ⟨i, rfl⟩, ?_⟩
    change (⟨i, AtLevel.ancestor (S.forest.tree i) hn (L.map i (x i))⟩ :
      S.forest.Node n) = ⟨i, (x i).val⟩
    rw [AtLevel.ancestor_eq_of_le _ hn _ _ (L.extends_node i (x i))]

/-- Full-frontier safety both preserves and reflects eligible cells. -/
theorem admissible_iff (hn : n ≤ H)
    (x : (i : Fin d) → {a // a ∈ X i}) :
    S.Admissible (L.newTuple x) ↔ S.Admissible (oldTuple (S := S) (X := X) x) := by
  unfold Admissible
  rw [S.interval_split (Nat.zero_le n) hn, L.tuple_ancestor hn x]
  exact and_iff_left (L.tuple_interval x)

end Lift
end System
end AxiomatizedMilliken
