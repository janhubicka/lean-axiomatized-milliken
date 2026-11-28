import AxiomatizedMilliken.SectionGeometry
import AxiomatizedMilliken.Statements

/-!
# The finite evaluation rule and reduced system

A reduced step is boring precisely when every evaluation is boring
together with its spectator. The entire frontier, not just cells that
are individually admissible, is evaluated. The independent controller
coordinate is already included by the added singleton, so deleting it
from the tested endpoints does not change the rule.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace BoringFamily

variable {α V A : Type} (B : BoringFamily α)

theorem sections_boring_iff_or_spectator
    (Z : Set α) (Z' : Set A) (ev : V → A → α)
    (spectator : V → α) (hs : ∀ v, B.Boring Z {spectator v})
    (hz : ∀ v a, a ∈ Z' → ev v a ∈ Z ∨ ev v a = spectator v)
    (X : Set A) :
    (B.sections Z ev spectator hs).Boring Z' X ↔
      ∀ v, B.Boring Z (ev v '' X ∪ {spectator v}) := by
  change (∀ v, B.Boring Z (ev v '' (X \ Z') ∪ {spectator v})) ↔ _
  constructor
  · intro h v
    apply B.downward _ (h v)
    intro b hb
    rcases hb.1 with hbX | hbS
    · obtain ⟨a, ha, rfl⟩ := hbX
      by_cases haZ : a ∈ Z'
      · rcases hz v a haZ with he | he
        · exact (hb.2 he).elim
        · exact ⟨Or.inr he, hb.2⟩
      · exact ⟨Or.inl ⟨a, ⟨ha, haZ⟩, rfl⟩, hb.2⟩
    · exact ⟨Or.inr hbS, hb.2⟩
  · intro h v
    apply B.boring_mono _ (h v)
    rintro b (hb | hb)
    · obtain ⟨a, ha, rfl⟩ := hb
      exact Or.inl ⟨a, ha.1, rfl⟩
    · exact Or.inr hb

end BoringFamily

namespace Section

variable {d : ℕ} (S : System d) (star : Fin d)

theorem spectator_lastStep (n : ℕ) (v : Controller S star (n + 1)) :
    S.BoringStep n {spectatorNode S star v} := by
  have h := S.spectatorValue_neutral star v
  have hb := h n (Nat.lt_succ_self n) (Nat.zero_le n)
  change S.BoringStep n
    (S.forest.ancestor (le_refl (n + 1)) '' {spectatorNode S star v}) at hb
  rw [Set.image_singleton] at hb
  simpa [Forest.ancestor, spectatorNode, AtLevel.ancestor_self] using hb

def system : System d where
  forest := forest S star
  profiled := S.profiled.erase star
  rule n := (S.rule n).sections (S.ignored n)
    (evalNode S star) (spectatorNode S star) (spectator_lastStep S star n)

theorem profiled_card (hs : star ∈ S.profiled) :
    (system S star).profiled.card + 1 = S.profiled.card :=
  Finset.card_erase_add_one hs

theorem eval_ignored (n : ℕ) (v : Controller S star (n + 1))
    (x : (forest S star).Node (n + 1))
    (hx : x ∈ (system S star).ignored n) :
    evalNode S star v x ∈ S.ignored n ∨
      evalNode S star v x = spectatorNode S star v := by
  rcases x with ⟨i, x⟩
  by_cases hi : i = star
  · subst i
    exact Or.inr (evalNode_star S star v x)
  · rcases hx with hp | ⟨y, hy⟩
    · have hp' : i ∉ S.profiled := by
        intro hmem
        exact hp (Finset.mem_erase.mpr ⟨hi, hmem⟩)
      exact Or.inl (Or.inl hp')
    · have he : (forest S star).zeroStep i y = x := Subtype.ext hy
      exact Or.inl (by
        change evalNode S star v ⟨i, x⟩ ∈ S.ignored n
        rw [← he]
        exact evalNode_zero S star v i hi y)

def evalFrontier {n : ℕ} (v : Controller S star n)
    (X : Set ((forest S star).Node n)) : Set (S.forest.Node n) :=
  evalNode S star v '' X ∪ {spectatorNode S star v}

theorem boringStep_iff (n : ℕ) (X : Set ((forest S star).Node (n + 1))) :
    (system S star).BoringStep n X ↔
      ∀ v : Controller S star (n + 1), S.BoringStep n (evalFrontier S star v X) :=
  (S.rule n).sections_boring_iff_or_spectator (S.ignored n)
    ((system S star).ignored n) (evalNode S star) (spectatorNode S star)
    (spectator_lastStep S star n) (eval_ignored S star n) X

theorem evalFrontier_ancestor {m n : ℕ} (h : m ≤ n)
    (v : Controller S star n) (X : Set ((forest S star).Node n)) :
    evalFrontier S star (AtLevel.ancestor (S.spectatorTree star) h v)
      ((forest S star).ancestor h '' X) =
        S.forest.ancestor h '' evalFrontier S star v X := by
  unfold evalFrontier
  rw [Set.image_union, Set.image_singleton, spectatorNode_ancestor S star h]
  simp only [Set.image_image]
  apply congrArg (fun Y : Set (S.forest.Node m) =>
    Y ∪ {S.forest.ancestor h (spectatorNode S star v)})
  apply congrArg (fun f : (forest S star).Node n → S.forest.Node m => f '' X)
  funext x
  exact evalNode_ancestor S star h v x

/-- Exactly the finite endpoint form (T) in the manuscript. For
the converse, every intermediate controller node has a continuation
to the final level; it need not occur in any coloured cell. -/
theorem boringInterval_iff {n h : ℕ} (X : Set ((forest S star).Node h)) :
    (system S star).BoringInterval n X ↔
      ∀ v : Controller S star h, S.BoringInterval n (evalFrontier S star v X) := by
  constructor
  · intro hb v t ht hn
    have hh := (boringStep_iff S star t _).mp (hb t ht hn)
      (AtLevel.ancestor (S.spectatorTree star) (Nat.succ_le_of_lt ht) v)
    change S.BoringStep t (evalFrontier S star
      (AtLevel.ancestor (S.spectatorTree star) (Nat.succ_le_of_lt ht) v)
      ((forest S star).ancestor (Nat.succ_le_of_lt ht) '' X)) at hh
    rw [evalFrontier_ancestor S star] at hh
    exact hh
  · intro hb t ht hn
    apply (boringStep_iff S star t _).mpr
    intro w
    obtain ⟨v, hv⟩ := controller_extension S star (Nat.succ_le_of_lt ht) w
    have hh := hb v t ht hn
    rw [← evalFrontier_ancestor S star (Nat.succ_le_of_lt ht) v X, hv] at hh
    exact hh

theorem evalFrontier_tuple {n : ℕ} (v : Controller S star n)
    (x : (forest S star).Tuple n) :
    evalFrontier S star v ((forest S star).tupleSet x) =
      S.forest.tupleSet (evalTuple S star v x) := by
  unfold evalFrontier
  rw [eval_tupleSet S star v x]
  apply Set.union_eq_left.mpr
  intro z hz
  have he : z = spectatorNode S star v := hz
  subst z
  refine ⟨star, ?_⟩
  exact evalNode_star S star v (x star)

/-- Reduced admissibility tests every controller, even though the
colouring below selects just one. -/
theorem admissible_iff {n : ℕ} (x : (forest S star).Tuple n) :
    (system S star).Admissible x ↔
      ∀ v : Controller S star n, S.Admissible (evalTuple S star v x) := by
  unfold System.Admissible
  change (system S star).BoringInterval 0 ((forest S star).tupleSet x) ↔ _
  rw [boringInterval_iff S star]
  simp only [evalFrontier_tuple S star]

/-- A single zero step of any tuple is a boring lift of its singleton
demands. In particular the extra protecting step in (C) is legal. -/
theorem admissible_zeroTuple {n : ℕ} (x : S.forest.Tuple n)
    (hx : S.Admissible x) :
    S.Admissible (fun i => S.forest.zeroStep i (x i)) := by
  let X : S.Demands n := fun i => {x i}
  let L := S.zeroLift (Nat.le_succ n) X
  let cell : (i : Fin d) → {a // a ∈ X i} := fun i => ⟨x i, rfl⟩
  have h := (L.admissible_iff (Nat.le_succ n) cell).mpr hx
  have he : L.newTuple cell = fun i => S.forest.zeroStep i (x i) := by
    funext i
    change S.forest.zeroTo i (Nat.le_succ n) (x i) = _
    rw [S.forest.zeroTo_succ i (le_refl n), Forest.zeroTo_self]
  rwa [he] at h

def protectedEvaluation {n : ℕ} (x : (forest S star).Tuple n) :
    S.forest.Tuple (n + 1) :=
  fun i => S.forest.zeroStep i (evalTuple S star (chosenController S star x) x i)

theorem protectedEvaluation_admissible {n : ℕ} (x : (forest S star).Tuple n)
    (hx : (system S star).Admissible x) :
    S.Admissible (protectedEvaluation S star x) :=
  admissible_zeroTuple S _ ((admissible_iff S star x).mp hx (chosenController S star x))

def evaluationColour {q : ℕ} (colour : S.LevelTuple → Fin (q + 1)) :
    (system S star).LevelTuple → Fin (q + 1) :=
  fun x => colour ⟨x.1 + 1, protectedEvaluation S star x.2⟩

end Section
end
end AxiomatizedMilliken
