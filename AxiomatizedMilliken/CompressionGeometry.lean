import AxiomatizedMilliken.ZeroPath
import Milliken.GeneralTree.CompressedSourceRank

/-!
# Full-level compression, with exact zero directions

Reuse the checked mathlib-rooted compression in lean-milliken, applied
to the identity strong subtree. The two level maps are genuine inverses:
there is no thinning and no discarded successor direction.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree CompressedSourceSelection

namespace Compression

noncomputable def tree (T : AmbientTree) (a : CompressedSourceSelection) :
    AmbientTree :=
  compressedAmbientTree (identityStrongSubtree T) a

noncomputable def encode (T : AmbientTree) (a : CompressedSourceSelection)
    {n : ℕ} (x : AtLevel T (a.indices n)) : AtLevel (tree T a) n := by
  let z : Node (identityStrongSubtree T) a :=
    ⟨n, ⟨x.val, ⟨Set.mem_univ _, x.property⟩⟩⟩
  exact ⟨z, compressedAmbient_level_eq_index (identityStrongSubtree T) a z⟩

theorem index_eq (T : AmbientTree) (a : CompressedSourceSelection)
    {n : ℕ} (x : AtLevel (tree T a) n) : x.val.fst = n :=
  (compressedAmbient_level_eq_index (identityStrongSubtree T) a x.val).symm.trans
    x.property

noncomputable def decode (T : AmbientTree) (a : CompressedSourceSelection)
    {n : ℕ} (x : AtLevel (tree T a) n) : AtLevel T (a.indices n) :=
  ⟨x.val.snd.val, by
    have hh := x.val.snd.property.2
    change T.level x.val.snd.val = a.indices x.val.fst at hh
    exact hh.trans (congrArg a.indices (index_eq T a x))⟩

@[simp] theorem decode_encode (T : AmbientTree) (a : CompressedSourceSelection)
    {n : ℕ} (x : AtLevel T (a.indices n)) :
    decode T a (encode T a x) = x := by
  apply Subtype.ext
  rfl

@[simp] theorem encode_decode (T : AmbientTree) (a : CompressedSourceSelection)
    {n : ℕ} (x : AtLevel (tree T a) n) :
    encode T a (decode T a x) = x := by
  apply Subtype.ext
  apply nodeValue_injective (identityStrongSubtree T) a
  rfl

noncomputable def levelEquiv (T : AmbientTree) (a : CompressedSourceSelection)
    (n : ℕ) : AtLevel (tree T a) n ≃ AtLevel T (a.indices n) where
  toFun := decode T a
  invFun := encode T a
  left_inv := encode_decode T a
  right_inv := decode_encode T a

theorem decode_le_iff (T : AmbientTree) (a : CompressedSourceSelection)
    {m n : ℕ} (x : AtLevel (tree T a) m) (y : AtLevel (tree T a) n) :
    (decode T a x).val ≤ (decode T a y).val ↔ x.val ≤ y.val :=
  (node_le_iff (identityStrongSubtree T) a x.val y.val).symm

variable {d : ℕ}

noncomputable def zeroNode (F : Forest d) (a : CompressedSourceSelection)
    (i : Fin d) (z : tree (F.tree i) a) : tree (F.tree i) a :=
  let x : AtLevel (F.tree i) (a.indices z.fst) :=
    ⟨z.snd.val, z.snd.property.2⟩
  (encode (F.tree i) a
    (F.zeroTo i (a.strictMono.monotone (Nat.le_succ z.fst)) x)).val

theorem zeroNode_child (F : Forest d) (a : CompressedSourceSelection)
    (i : Fin d) (z : tree (F.tree i) a) : z ⋖ zeroNode F a i z := by
  apply (node_covBy_iff (identityStrongSubtree (F.tree i)) a z _).mpr
  constructor
  · apply (node_le_iff (identityStrongSubtree (F.tree i)) a z _).mpr
    exact F.zeroTo_le i (a.strictMono.monotone (Nat.le_succ z.fst))
      ⟨z.snd.val, z.snd.property.2⟩
  · rfl

noncomputable def forest (F : Forest d) (a : CompressedSourceSelection) : Forest d where
  tree i := tree (F.tree i) a
  zero i := zeroNode F a i
  zero_child := zeroNode_child F a

/-- The distinguished compressed child is the full old zero block. -/
theorem decode_zeroStep (F : Forest d) (a : CompressedSourceSelection)
    (i : Fin d) {n : ℕ} (x : AtLevel ((forest F a).tree i) n) :
    decode (F.tree i) a ((forest F a).zeroStep i x) =
      F.zeroTo i (a.strictMono.monotone (Nat.le_succ n)) (decode (F.tree i) a x) := by
  obtain ⟨⟨k, z⟩, hk⟩ := x
  have he : k = n := index_eq (F.tree i) a ⟨⟨k, z⟩, hk⟩
  subst k
  apply Subtype.ext
  rfl

noncomputable def decodeNode (F : Forest d) (a : CompressedSourceSelection)
    {n : ℕ} (x : (forest F a).Node n) : F.Node (a.indices n) :=
  ⟨x.1, decode (F.tree x.1) a x.2⟩

noncomputable def decodeTuple (F : Forest d) (a : CompressedSourceSelection)
    {n : ℕ} (x : (forest F a).Tuple n) : F.Tuple (a.indices n) :=
  fun i => decode (F.tree i) a (x i)

theorem decode_ancestor (F : Forest d) (a : CompressedSourceSelection)
    {m n : ℕ} (hmn : m ≤ n) (x : (forest F a).Node n) :
    decodeNode F a ((forest F a).ancestor hmn x) =
      F.ancestor (a.strictMono.monotone hmn) (decodeNode F a x) := by
  rcases x with ⟨i, x⟩
  change (⟨i, decode (F.tree i) a
    (AtLevel.ancestor (tree (F.tree i) a) hmn x)⟩ : F.Node (a.indices m)) =
    ⟨i, AtLevel.ancestor (F.tree i) (a.strictMono.monotone hmn)
      (decode (F.tree i) a x)⟩
  apply congrArg (fun y : AtLevel (F.tree i) (a.indices m) =>
    (⟨i, y⟩ : F.Node (a.indices m)))
  symm
  apply AtLevel.ancestor_eq_of_le
  exact (decode_le_iff (F.tree i) a _ _).2
    (AtLevel.ancestor_le (tree (F.tree i) a) hmn x)

theorem decode_ancestor_image (F : Forest d) (a : CompressedSourceSelection)
    {m n : ℕ} (hmn : m ≤ n) (X : Set ((forest F a).Node n)) :
    decodeNode F a '' ((forest F a).ancestor hmn '' X) =
      F.ancestor (a.strictMono.monotone hmn) '' (decodeNode F a '' X) := by
  simp only [Set.image_image]
  apply congrArg (fun f : (forest F a).Node n → F.Node (a.indices m) => f '' X)
  funext x
  exact decode_ancestor F a hmn x

theorem decode_tupleSet (F : Forest d) (a : CompressedSourceSelection)
    {n : ℕ} (x : (forest F a).Tuple n) :
    decodeNode F a '' (forest F a).tupleSet x =
      F.tupleSet (decodeTuple F a x) := by
  ext z
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, x i⟩, ⟨i, rfl⟩, rfl⟩

end Compression
end AxiomatizedMilliken
