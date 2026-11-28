import AxiomatizedMilliken.ZeroPath

/-!
# Completing, reindexing, and composing full-frontier lifts

These operations implement the zero-completion argument used for
localization and for processing one spectator at a time. An active
lift can be used on any larger family, without losing its prescribed
values, and everything outside the active demands follows a literal
zero path. No assumption of joint safety for two separately chosen
active lifts is made.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree

namespace Forest
variable {d : ℕ} (F : Forest d)

theorem iterZero_add (i : Fin d) (x : F.tree i) (a b : ℕ) :
    F.iterZero i x (a + b) = F.iterZero i (F.iterZero i x a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.add_succ, iterZero_succ, iterZero_succ, ih]

theorem zeroTo_comp (i : Fin d) {n m h : ℕ} (hm : n ≤ m) (hh : m ≤ h)
    (x : AtLevel (F.tree i) n) :
    F.zeroTo i hh (F.zeroTo i hm x) = F.zeroTo i (hm.trans hh) x := by
  apply Subtype.ext
  change F.iterZero i (F.iterZero i x.val (m - n)) (h - m) =
    F.iterZero i x.val (h - n)
  rw [← F.iterZero_add]
  congr 1
  omega

@[simp] theorem ancestor_tag {n : ℕ} (x : F.Node n) {m : ℕ} (h : m ≤ n) :
    (F.ancestor h x).1 = x.1 := rfl

end Forest

namespace System.Lift

variable {d : ℕ} {S : System d} {n H : ℕ}
    {X : S.Demands n} (L : S.Lift X H)

/-- The completion can be evaluated on every old node, even one
outside the intended larger family. -/
noncomputable def completeNode (hn : n ≤ H) (i : Fin d)
    (x : AtLevel (S.forest.tree i) n) : AtLevel (S.forest.tree i) H := by
  classical
  exact if hx : x ∈ X i then L.map i ⟨x, hx⟩ else S.forest.zeroTo i hn x

theorem completeNode_mem (hn : n ≤ H) (i : Fin d)
    (x : AtLevel (S.forest.tree i) n) (hx : x ∈ X i) :
    L.completeNode hn i x = L.map i ⟨x, hx⟩ := by
  classical
  unfold completeNode
  exact dif_pos hx

theorem completeNode_not_mem (hn : n ≤ H) (i : Fin d)
    (x : AtLevel (S.forest.tree i) n) (hx : x ∉ X i) :
    L.completeNode hn i x = S.forest.zeroTo i hn x := by
  classical
  unfold completeNode
  exact dif_neg hx

theorem completeNode_above (hn : n ≤ H) (i : Fin d)
    (x : AtLevel (S.forest.tree i) n) :
    x.val ≤ (L.completeNode hn i x).val := by
  classical
  by_cases hx : x ∈ X i
  · rw [L.completeNode_mem hn i x hx]
    exact L.extends_node i ⟨x, hx⟩
  · rw [L.completeNode_not_mem hn i x hx]
    exact S.forest.zeroTo_le i hn x

/-- Joint safety on the entire enlarged family, not merely on each
cell: the nonignored endpoints at any intervening level already
come from the original active lift. -/
noncomputable def complete (hn : n ≤ H) (Y : S.Demands n) : S.Lift Y H where
  map i x := L.completeNode hn i x.val
  extends_node i x := L.completeNode_above hn i x.val
  boring := by
    intro t ht hnt
    apply (S.rule t).downward _ (L.boring t ht hnt)
    rintro z ⟨hz, hzi⟩
    rcases hz with ⟨w, ⟨p, rfl⟩, hw⟩
    rcases p with ⟨i, x⟩
    change S.forest.ancestor (Nat.succ_le_of_lt ht)
      ⟨i, L.completeNode hn i x.val⟩ = z at hw
    by_cases hx : x.val ∈ X i
    · rw [L.completeNode_mem hn i x.val hx] at hw
      exact ⟨⟨⟨i, L.map i ⟨x.val, hx⟩⟩,
        ⟨⟨i, ⟨x.val, hx⟩⟩, rfl⟩, hw⟩, hzi⟩
    · rw [L.completeNode_not_mem hn i x.val hx] at hw
      exact (hzi (hw ▸ S.zeroTo_ancestor_ignored i hn hnt ht x.val)).elim

theorem complete_agrees (hn : n ≤ H) (Y : S.Demands n)
    (i : Fin d) (x : {a // a ∈ Y i}) (hx : x.val ∈ X i) :
    (L.complete hn Y).map i x = L.map i ⟨x.val, hx⟩ :=
  L.completeNode_mem hn i x.val hx

theorem complete_zero (hn : n ≤ H) (Y : S.Demands n)
    (i : Fin d) (x : {a // a ∈ Y i}) (hx : x.val ∉ X i) :
    (L.complete hn Y).map i x = S.forest.zeroTo i hn x.val :=
  L.completeNode_not_mem hn i x.val hx

/-- Distinct demands in the same row have disjoint cones. -/
theorem map_injective (hn : n ≤ H) (i : Fin d) :
    Function.Injective (L.map i) := by
  intro x y hxy
  apply Subtype.ext
  calc
    x.val = AtLevel.ancestor (S.forest.tree i) hn (L.map i x) :=
      (AtLevel.ancestor_eq_of_le _ hn _ _ (L.extends_node i x)).symm
    _ = AtLevel.ancestor (S.forest.tree i) hn (L.map i y) :=
      congrArg (AtLevel.ancestor (S.forest.tree i) hn) hxy
    _ = y.val := AtLevel.ancestor_eq_of_le _ hn _ _ (L.extends_node i y)

/-- The image frontier, still tagged by the original rows. -/
def imageDemands : S.Demands H :=
  fun i => Set.range (L.map i)

/-- The image of any cell supplies a cell of the new demand family. -/
def imageCell (x : (i : Fin d) → {a // a ∈ X i}) :
    (i : Fin d) → {a // a ∈ L.imageDemands i} :=
  fun i => ⟨L.map i (x i), ⟨x i, rfl⟩⟩

theorem oldTuple_imageCell (x : (i : Fin d) → {a // a ∈ X i}) :
    oldTuple (S := S) (X := L.imageDemands) (L.imageCell x) = L.newTuple x := rfl

/-- Reindexing by the image is reversible, so sequential section lifts
do not lose cells or identify two spectators. -/
noncomputable def imageEquiv (hn : n ≤ H) (i : Fin d) :
    {a // a ∈ X i} ≃ {a // a ∈ L.imageDemands i} :=
  Equiv.ofBijective (fun x => ⟨L.map i x, ⟨x, rfl⟩⟩) (by
    constructor
    · intro x y he
      exact L.map_injective hn i (congrArg Subtype.val he)
    · rintro ⟨y, ⟨x, rfl⟩⟩
      exact ⟨x, rfl⟩)

/-- Compose at the exact image frontier. This is the operation used
during finite synchronization of successive spectator sections. -/
noncomputable def follow {K : ℕ} (hn : n ≤ H) (hK : H ≤ K)
    (M : S.Lift L.imageDemands K) : S.Lift X K :=
  L.comp M hn hK (fun i x => ⟨x, rfl⟩)

theorem follow_newTuple {K : ℕ} (hn : n ≤ H) (hK : H ≤ K)
    (M : S.Lift L.imageDemands K) (x : (i : Fin d) → {a // a ∈ X i}) :
    (L.follow hn hK M).newTuple x = M.newTuple (L.imageCell x) := rfl

end System.Lift
end AxiomatizedMilliken
