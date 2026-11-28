import AxiomatizedMilliken.ConeGeometry
import AxiomatizedMilliken.Statements

/-!
# Cone localization: transport of the boring rule

The cone system uses one factor for each selected tagged root.
There is no requirement that the roots themselves form an admissible
tuple: it is the interval AFTER the cone roots that must be boring.
The new rule forgets cone tags, not old coordinate tags.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Cone

variable {d e m : ℕ} (S : System d) (roots : Fin e → S.forest.Node m)

def system : System e where
  forest := forest S.forest roots
  profiled := Finset.univ.filter (fun j => (roots j).1 ∈ S.profiled)
  rule n := {
    allowed := {X | S.BoringStep (m + n) (decodeNode S.forest roots '' X)}
    empty_mem := by
      change S.BoringStep (m + n) (decodeNode S.forest roots '' (∅ :
        Set ((forest S.forest roots).Node (n + 1))))
      rw [Set.image_empty]
      exact (S.rule _).boring_empty _
    downward := by
      intro X Y hXY hY
      exact S.step_mono (Set.image_mono hXY) hY }

theorem profiled_iff (j : Fin e) :
    j ∈ (system S roots).profiled ↔ (roots j).1 ∈ S.profiled := by
  change j ∈ Finset.univ.filter (fun j => (roots j).1 ∈ S.profiled) ↔ _
  simp

theorem decode_ignored (n : ℕ) (x : (forest S.forest roots).Node (n + 1))
    (hx : x ∈ (system S roots).ignored n) :
    decodeNode S.forest roots x ∈ S.ignored (m + n) := by
  rcases x with ⟨j, x⟩
  rcases hx with hp | ⟨y, hy⟩
  · exact Or.inl (fun h => hp ((profiled_iff S roots j).mpr h))
  · have he : (forest S.forest roots).zeroStep j y = x := Subtype.ext hy
    have hd : (decode S.forest (roots j) x).val =
        S.forest.zeroStep (roots j).1 (decode S.forest (roots j) y).val :=
      (congrArg (fun z => (decode S.forest (roots j) z).val) he).symm.trans
        (decode_zeroStep S.forest roots j y)
    change (⟨(roots j).1, (decode S.forest (roots j) x).val⟩ :
      S.forest.Node (m + n + 1)) ∈ S.ignored (m + n)
    rw [hd]
    exact S.zeroStep_ignored (roots j).1 _

theorem boringStep_iff (n : ℕ) (X : Set ((forest S.forest roots).Node (n + 1))) :
    (system S roots).BoringStep n X ↔
      S.BoringStep (m + n) (decodeNode S.forest roots '' X) := by
  change S.BoringStep (m + n)
    (decodeNode S.forest roots '' (X \ (system S roots).ignored n)) ↔ _
  constructor
  · intro h
    have hz : decodeNode S.forest roots '' (X ∩ (system S roots).ignored n) ⊆
        S.ignored (m + n) := by
      rintro _ ⟨x, hx, rfl⟩
      exact decode_ignored S roots n x hx.2
    apply S.step_mono _ ((S.rule (m + n)).boring_union_ignored h hz)
    rintro _ ⟨x, hx, rfl⟩
    by_cases hi : x ∈ (system S roots).ignored n
    · exact Or.inr ⟨x, ⟨hx, hi⟩, rfl⟩
    · exact Or.inl ⟨x, ⟨hx, hi⟩, rfl⟩
  · intro h
    apply S.step_mono _ h
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx.1, rfl⟩

theorem boringInterval_iff {n h : ℕ} (X : Set ((forest S.forest roots).Node h)) :
    (system S roots).BoringInterval n X ↔
      S.BoringInterval (m + n) (decodeNode S.forest roots '' X) := by
  constructor
  · intro hb t ht hnt
    have htm : m ≤ t := (Nat.le_add_right m n).trans hnt
    let j := t - m
    have hj : m + j = t := by dsimp [j]; omega
    have hjh : j < h := by omega
    have hnj : n ≤ j := by omega
    have hh := (boringStep_iff S roots j _).mp (hb j hjh hnj)
    change S.BoringStep (m + j)
      (decodeNode S.forest roots ''
        ((forest S.forest roots).ancestor (Nat.succ_le_of_lt hjh) '' X)) at hh
    rw [decode_ancestor_image S.forest roots (Nat.succ_le_of_lt hjh) X] at hh
    have haux : ∀ (u : ℕ) (hu : u < m + h), m + j = u →
        S.BoringStep u (S.forest.ancestor (Nat.succ_le_of_lt hu) ''
          (decodeNode S.forest roots '' X)) := by
      intro u hu he
      subst u
      exact hh
    exact haux t ht hj
  · intro hb j hjh hnj
    apply (boringStep_iff S roots j _).mpr
    change S.BoringStep (m + j)
      (decodeNode S.forest roots ''
        ((forest S.forest roots).ancestor (Nat.succ_le_of_lt hjh) '' X))
    rw [decode_ancestor_image S.forest roots (Nat.succ_le_of_lt hjh) X]
    exact hb (m + j) (Nat.add_lt_add_left hjh m) (Nat.add_le_add_left hnj m)

def decodeTupleSet {n : ℕ} (x : (forest S.forest roots).Tuple n) :
    Set (S.forest.Node (m + n)) :=
  Set.range (fun j : Fin e => decodeNode S.forest roots ⟨j, x j⟩)

theorem decode_tupleSet {n : ℕ} (x : (forest S.forest roots).Tuple n) :
    decodeNode S.forest roots '' (forest S.forest roots).tupleSet x =
      decodeTupleSet S roots x := by
  ext z
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨j, x j⟩, ⟨j, rfl⟩, rfl⟩

/-- Admissibility of cone cells is exactly boringness after the cone
base. No boringness of the older history is assumed or needed. -/
theorem admissible_iff {n : ℕ} (x : (forest S.forest roots).Tuple n) :
    (system S roots).Admissible x ↔
      S.BoringInterval m (decodeTupleSet S roots x) := by
  change (system S roots).BoringInterval 0 ((forest S.forest roots).tupleSet x) ↔ _
  have he := boringInterval_iff S roots (n := 0) ((forest S.forest roots).tupleSet x)
  exact he.trans (Iff.of_eq (congrArg (S.BoringInterval m) (decode_tupleSet S roots x)))

end Cone
end
end AxiomatizedMilliken
