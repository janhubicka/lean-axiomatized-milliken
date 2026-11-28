import AxiomatizedMilliken.Boring
import Milliken.GeneralTree.HeterogeneousTruncation

/-!
# Mathlib-based tree geometry

Milliken.AmbientTree is a wrapper of Mathlib.RootedTree adding finite
children and prunedness. Reuse its proved rank and ancestor calculus.
No bounded alphabet and no second competing rooted-tree structure.
-/

namespace AxiomatizedMilliken

open Milliken Milliken.GeneralTree

abbrev AtLevel (T : AmbientTree) (n : ℕ) :=
  {x : T // T.level x = n}

namespace AtLevel

instance finite (T : AmbientTree) (n : ℕ) : Finite (AtLevel T n) :=
  (T.levelSet_finite n).to_subtype

noncomputable def ancestor (T : AmbientTree) {m n : ℕ}
    (hmn : m ≤ n) (x : AtLevel T n) : AtLevel T m :=
  let S := identityStrongSubtree T
  let hx : x.val ∈ S.sourceLevel n := ⟨Set.mem_univ _, x.property⟩
  ⟨S.sourceAncestorAt hmn hx, (S.sourceAncestorAt_spec hmn hx).1.2⟩

theorem ancestor_le (T : AmbientTree) {m n : ℕ}
    (hmn : m ≤ n) (x : AtLevel T n) :
    (ancestor T hmn x).val ≤ x.val := by
  exact (identityStrongSubtree T).sourceAncestorAt_spec hmn
    (show x.val ∈ (identityStrongSubtree T).sourceLevel n from
      ⟨Set.mem_univ _, x.property⟩) |>.2

theorem ancestor_eq_of_le (T : AmbientTree) {m n : ℕ}
    (hmn : m ≤ n) (x : AtLevel T m) (y : AtLevel T n)
    (hxy : x.val ≤ y.val) : ancestor T hmn y = x := by
  apply Subtype.ext
  have h := ancestor_le T hmn y
  have heq : T.level (ancestor T hmn y).val = T.level x.val :=
    (ancestor T hmn y).property.trans x.property.symm
  rcases le_total_of_directed h hxy with hax | hxa
  · exact (T.eq_of_le_of_level_eq hax heq.symm).symm
  · exact T.eq_of_le_of_level_eq hxa heq

@[simp] theorem ancestor_self (T : AmbientTree) {n : ℕ}
    (x : AtLevel T n) : ancestor T (le_refl n) x = x :=
  ancestor_eq_of_le T (le_refl n) x x le_rfl

theorem ancestor_comp (T : AmbientTree) {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) (x : AtLevel T n) :
    ancestor T hlm (ancestor T hmn x) =
      ancestor T (hlm.trans hmn) x := by
  symm
  apply ancestor_eq_of_le
  exact (ancestor_le T hlm (ancestor T hmn x)).trans
    (ancestor_le T hmn x)

end AtLevel

/-- A finite vector of genuine locally finite rooted trees, each with a
distinguished child. The dimension may be zero. -/
structure Forest (d : ℕ) where
  tree : Fin d → AmbientTree
  zero : (i : Fin d) → tree i → tree i
  zero_child : ∀ i x, x ⋖ zero i x

namespace Forest

variable {d : ℕ} (F : Forest d)

abbrev Node (n : ℕ) := Σ i : Fin d, AtLevel (F.tree i) n
abbrev Tuple (n : ℕ) := (i : Fin d) → AtLevel (F.tree i) n

noncomputable def ancestor {m n : ℕ} (hmn : m ≤ n)
    (x : F.Node n) : F.Node m :=
  ⟨x.1, AtLevel.ancestor (F.tree x.1) hmn x.2⟩

theorem ancestor_comp {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) (x : F.Node n) :
    F.ancestor hlm (F.ancestor hmn x) =
      F.ancestor (hlm.trans hmn) x := by
  rcases x with ⟨i, x⟩
  change (⟨i, AtLevel.ancestor (F.tree i) hlm
    (AtLevel.ancestor (F.tree i) hmn x)⟩ : F.Node l) =
      ⟨i, AtLevel.ancestor (F.tree i) (hlm.trans hmn) x⟩
  rw [AtLevel.ancestor_comp]

theorem ancestor_image_comp {l m n : ℕ}
    (hlm : l ≤ m) (hmn : m ≤ n) (X : Set (F.Node n)) :
    F.ancestor hlm '' (F.ancestor hmn '' X) =
      F.ancestor (hlm.trans hmn) '' X := by
  rw [Set.image_image]
  apply congrArg (fun f : F.Node n → F.Node l => f '' X)
  funext x
  exact F.ancestor_comp hlm hmn x

def zeroStep (i : Fin d) {n : ℕ}
    (x : AtLevel (F.tree i) n) : AtLevel (F.tree i) (n + 1) :=
  ⟨F.zero i x.val, by rw [(F.tree i).level_covBy (F.zero_child i x.val), x.property]⟩

def tupleSet {n : ℕ} (x : F.Tuple n) : Set (F.Node n) :=
  Set.range (fun i => ⟨i, x i⟩)

end Forest
end AxiomatizedMilliken
