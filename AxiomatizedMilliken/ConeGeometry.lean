import AxiomatizedMilliken.LevelTower
import AxiomatizedMilliken.LiftCompletion

/-!
# The complete cone at a tagged root

Each cone has the same ambient zero directions and its height is
the difference of the original rank and the root rank. The shared
finite-level tower constructor supplies its Mathlib rooted tree.
This constructor will also serve the boundary cones used in the
relative one-step theorem and abstract amalgamation.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Cone

variable {d : ℕ} (F : Forest d) {m : ℕ} (w : F.Node m)

abbrev Level (n : ℕ) :=
  {x : AtLevel (F.tree w.1) (m + n) // w.2.val ≤ x.val}

theorem root_le_ancestor {n h : ℕ} (hn : n ≤ h) (x : Level F w h) :
    w.2.val ≤ (AtLevel.ancestor (F.tree w.1) (Nat.add_le_add_left hn m) x.val).val := by
  let T := F.tree w.1
  let hm : m ≤ m + n := by omega
  let hk : m + n ≤ m + h := Nat.add_le_add_left hn m
  have he : AtLevel.ancestor T (hm.trans hk) x.val = w.2 :=
    AtLevel.ancestor_eq_of_le T _ _ _ x.property
  have hc := AtLevel.ancestor_comp T hm hk x.val
  have hh := AtLevel.ancestor_le T hm (AtLevel.ancestor T hk x.val)
  rw [hc, he] at hh
  exact hh

def truncate {n h : ℕ} (hn : n ≤ h) (x : Level F w h) : Level F w n :=
  ⟨AtLevel.ancestor (F.tree w.1) (Nat.add_le_add_left hn m) x.val,
    root_le_ancestor F w hn x⟩

def zero {n : ℕ} (x : Level F w n) : Level F w (n + 1) :=
  ⟨F.zeroStep w.1 x.val, x.property.trans (F.zero_child w.1 x.val.val).le⟩

def root : Level F w 0 := ⟨w.2, le_rfl⟩

theorem root_unique (x : Level F w 0) : x = root F w := by
  apply Subtype.ext
  apply Subtype.ext
  exact ((F.tree w.1).eq_of_le_of_level_eq x.property
    (w.2.property.trans x.val.property.symm)).symm

def tower : LevelTower where
  Level := Level F w
  finite n := inferInstance
  root := root F w
  root_unique := root_unique F w
  truncate := truncate F w
  truncate_self := by
    intro n x
    apply Subtype.ext
    exact AtLevel.ancestor_self _ _
  truncate_comp := by
    intro l n h hln hnh x
    apply Subtype.ext
    exact AtLevel.ancestor_comp _ _ _ _
  zero := zero F w
  truncate_zero := by
    intro n x
    apply Subtype.ext
    apply AtLevel.ancestor_eq_of_le
    exact (F.zero_child w.1 x.val.val).le

def ambient : AmbientTree := (tower F w).ambient

def decode {n : ℕ} (x : AtLevel (ambient F w) n) : Level F w n :=
  (tower F w).decode x

def encode {n : ℕ} (x : Level F w n) : AtLevel (ambient F w) n :=
  (tower F w).encode x

theorem decode_encode {n : ℕ} (x : Level F w n) :
    decode F w (encode F w x) = x :=
  (tower F w).decode_encode x

theorem encode_decode {n : ℕ} (x : AtLevel (ambient F w) n) :
    encode F w (decode F w x) = x :=
  (tower F w).encode_decode x

def levelEquiv (n : ℕ) : AtLevel (ambient F w) n ≃ Level F w n :=
  (tower F w).levelEquiv n

theorem decode_ancestor {n h : ℕ} (hn : n ≤ h)
    (x : AtLevel (ambient F w) h) :
    (decode F w (AtLevel.ancestor (ambient F w) hn x)).val =
      AtLevel.ancestor (F.tree w.1) (Nat.add_le_add_left hn m)
        (decode F w x).val :=
  congrArg (fun y : Level F w n => y.val) ((tower F w).decode_ancestor hn x)

theorem decode_le_iff {n h : ℕ} (x : AtLevel (ambient F w) n)
    (y : AtLevel (ambient F w) h) :
    x.val ≤ y.val ↔ (decode F w x).val.val ≤ (decode F w y).val.val := by
  constructor
  · intro hxy
    have hnh : n ≤ h := by
      have hh := (ambient F w).level_mono hxy
      rw [x.property, y.property] at hh
      exact hh
    have he := AtLevel.ancestor_eq_of_le (ambient F w) hnh x y hxy
    have hd := decode_ancestor F w hnh y
    rw [he] at hd
    rw [hd]
    exact AtLevel.ancestor_le _ _ _
  · intro hxy
    have hh := (F.tree w.1).level_mono hxy
    rw [(decode F w x).val.property, (decode F w y).val.property] at hh
    have hnh : n ≤ h := by omega
    have hd := decode_ancestor F w hnh y
    have he := AtLevel.ancestor_eq_of_le (F.tree w.1)
      (Nat.add_le_add_left hnh m) (decode F w x).val (decode F w y).val hxy
    have he' : decode F w (AtLevel.ancestor (ambient F w) hnh y) = decode F w x :=
      Subtype.ext (hd.trans he)
    have ha : AtLevel.ancestor (ambient F w) hnh y = x :=
      (levelEquiv F w n).injective he'
    rw [← ha]
    exact AtLevel.ancestor_le _ _ _

/-- Finite cone systems can be enumerated by arbitrary Fin e, retaining
the original row tags when evaluating their nodes. -/
def forest {e : ℕ} (roots : Fin e → F.Node m) : Forest e where
  tree j := ambient F (roots j)
  zero j := (tower F (roots j)).zeroNode
  zero_child j := (tower F (roots j)).zeroNode_child

def decodeNode {e n : ℕ} (roots : Fin e → F.Node m)
    (x : (forest F roots).Node n) : F.Node (m + n) :=
  ⟨(roots x.1).1, (decode F (roots x.1) x.2).val⟩

theorem decodeNode_ancestor {e n h : ℕ} (roots : Fin e → F.Node m)
    (hn : n ≤ h) (x : (forest F roots).Node h) :
    decodeNode F roots ((forest F roots).ancestor hn x) =
      F.ancestor (Nat.add_le_add_left hn m) (decodeNode F roots x) := by
  rcases x with ⟨j, x⟩
  exact congrArg (fun y : AtLevel (F.tree (roots j).1) (m + n) =>
    (⟨(roots j).1, y⟩ : F.Node (m + n))) (decode_ancestor F (roots j) hn x)

theorem decode_ancestor_image {e n h : ℕ} (roots : Fin e → F.Node m)
    (hn : n ≤ h) (X : Set ((forest F roots).Node h)) :
    decodeNode F roots '' ((forest F roots).ancestor hn '' X) =
      F.ancestor (Nat.add_le_add_left hn m) '' (decodeNode F roots '' X) := by
  simp only [Set.image_image]
  apply congrArg (fun f : (forest F roots).Node h → F.Node (m + n) => f '' X)
  funext x
  exact decodeNode_ancestor F roots hn x

theorem decode_zeroStep {e n : ℕ} (roots : Fin e → F.Node m)
    (j : Fin e) (x : AtLevel ((forest F roots).tree j) n) :
    (decode F (roots j) ((forest F roots).zeroStep j x)).val =
      F.zeroStep (roots j).1 (decode F (roots j) x).val := by
  obtain ⟨⟨k, y⟩, hy⟩ := x
  have he : k = n := ((tower F (roots j)).level_eq_rank ⟨k, y⟩).symm.trans hy
  subst k
  rfl

/-- The original root of a decoded cone node is recovered by taking
its ancestor at the cone's starting level. This is the disjoint-cone
fact needed to assemble the old frontier without any collisions. -/
theorem root_of_decode {e n : ℕ} (roots : Fin e → F.Node m)
    (x : (forest F roots).Node n) :
    F.ancestor (show m ≤ m + n by omega) (decodeNode F roots x) = roots x.1 := by
  rcases x with ⟨j, x⟩
  change (⟨(roots j).1, AtLevel.ancestor (F.tree (roots j).1) _
    (decode F (roots j) x).val⟩ : F.Node m) = roots j
  exact congrArg (fun y : AtLevel (F.tree (roots j).1) m =>
    (⟨(roots j).1, y⟩ : F.Node m))
    (AtLevel.ancestor_eq_of_le _ _ _ _ (decode F (roots j) x).property)

theorem decodeNode_injective {e n : ℕ} (roots : Fin e → F.Node m)
    (hr : Function.Injective roots) : Function.Injective
      (decodeNode F roots (n := n)) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ he
  have hij : i = j := hr ((root_of_decode F roots ⟨i, x⟩).symm.trans
    ((congrArg (F.ancestor (show m ≤ m + n by omega)) he).trans
      (root_of_decode F roots ⟨j, y⟩)))
  subst j
  have hd : (decode F (roots i) x).val = (decode F (roots i) y).val := by
    change (⟨(roots i).1, (decode F (roots i) x).val⟩ : F.Node (m + n)) =
      ⟨(roots i).1, (decode F (roots i) y).val⟩ at he
    exact eq_of_heq (Sigma.mk.inj he).2
  have hxy : x = y := (levelEquiv F (roots i) n).injective (Subtype.ext hd)
  subst y
  rfl

end Cone
end
end AxiomatizedMilliken
