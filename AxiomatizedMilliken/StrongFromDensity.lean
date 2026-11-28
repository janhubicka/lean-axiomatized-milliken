import AxiomatizedMilliken.Density
import Milliken.GeneralTree.ChosenStrong

/-!
# From whole-frontier dense lifts to monochromatic strong subtrees

The levels can be chosen in advance: at each complete demand level
choose a dense lift, then iterate its target-height function. The
ordinary geometric LevelChoice constructor builds the strong trees.
Joint safety is proved on their entire chosen frontiers.

The dimension-zero case has the same explicit level sequence as
all other cases. No inference of its level from a coordinate is used.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace System
variable {d : ℕ} {S : System d}

/-- A choice of a safe lift at every complete demand level in the
cones above a fixed tuple. No colour or branching assumption enters
the geometric construction below. -/
structure LiftSchedule {r : ℕ} (eta : S.forest.Tuple r) where
  target : ℕ → ℕ
  later : ∀ n, n < target n
  lift : ∀ n, S.Lift (S.coneDemands eta n) (target n)

namespace LiftSchedule

variable {r : ℕ} {eta : S.forest.Tuple r} (A : LiftSchedule (S := S) eta)

def levels : ℕ → ℕ
  | 0 => A.target r
  | k + 1 => A.target (levels k + 1)

theorem levels_strict : StrictMono A.levels := by
  apply strictMono_nat_of_lt_succ
  intro k
  exact (Nat.lt_succ_self _).trans (A.later (A.levels k + 1))

theorem root_le_level (k : ℕ) : r ≤ A.levels k :=
  (A.later r).le.trans (A.levels_strict.monotone (Nat.zero_le k))

def rootDemand (_A : LiftSchedule (S := S) eta) (i : Fin d) : {x // x ∈ S.coneDemands eta r i} :=
  ⟨eta i, le_rfl⟩

def rootTuple : S.forest.Tuple (A.levels 0) :=
  (A.lift r).newTuple A.rootDemand

theorem root_above (i : Fin d) : (eta i).val ≤ (A.rootTuple i).val :=
  (A.lift r).extends_node i (A.rootDemand i)

/-- The selected levels of the identity tree are its actual ambient levels. -/
abbrev identity (S : System d) (i : Fin d) : StrongSubtree (S.forest.tree i) :=
  identityStrongSubtree (S.forest.tree i)

def childAt (i : Fin d) (k : ℕ) (x : S.forest.tree i)
    (hx : x ∈ (identity S i).sourceLevel (A.levels k))
    (y : ChildIndex (S.forest.tree i) x) :
    AtLevel (S.forest.tree i) (A.levels k + 1) :=
  ⟨y.val, ((S.forest.tree i).level_covBy y.property).trans
    (congrArg (fun n : ℕ => n + 1) hx.2)⟩

/-- LevelChoice requires representatives even outside the cones that
will actually be used. Give those unused arguments harmless zeros. -/
def nextAt (i : Fin d) (k : ℕ)
    (y : AtLevel (S.forest.tree i) (A.levels k + 1)) :
    AtLevel (S.forest.tree i) (A.levels (k + 1)) := by
  classical
  exact if hy : y ∈ S.coneDemands eta (A.levels k + 1) i then
    (A.lift (A.levels k + 1)).map i ⟨y, hy⟩
  else S.forest.zeroTo i (A.later (A.levels k + 1)).le y

theorem nextAt_above (i : Fin d) (k : ℕ)
    (y : AtLevel (S.forest.tree i) (A.levels k + 1)) :
    y.val ≤ (A.nextAt i k y).val := by
  classical
  by_cases hy : y ∈ S.coneDemands eta (A.levels k + 1) i
  · have he : A.nextAt i k y = (A.lift (A.levels k + 1)).map i ⟨y, hy⟩ := by
      unfold nextAt
      exact dif_pos hy
    rw [he]
    exact (A.lift _).extends_node i ⟨y, hy⟩
  · have he : A.nextAt i k y = S.forest.zeroTo i (A.later (A.levels k + 1)).le y := by
      unfold nextAt
      exact dif_neg hy
    rw [he]
    exact S.forest.zeroTo_le i _ y

theorem nextAt_eq (i : Fin d) (k : ℕ)
    (y : AtLevel (S.forest.tree i) (A.levels k + 1))
    (hy : y ∈ S.coneDemands eta (A.levels k + 1) i) :
    A.nextAt i k y = (A.lift (A.levels k + 1)).map i ⟨y, hy⟩ := by
  classical
  unfold nextAt
  exact dif_pos hy

def choice (i : Fin d) : StrongSubtree.LevelChoice (identity S i) A.levels where
  root := (A.rootTuple i).val
  root_mem := ⟨Set.mem_univ _, (A.rootTuple i).property⟩
  next k x hx y := (A.nextAt i k (A.childAt i k x hx y)).val
  next_mem k x hx y :=
    ⟨Set.mem_univ _, (A.nextAt i k (A.childAt i k x hx y)).property⟩
  next_above k x hx y := A.nextAt_above i k (A.childAt i k x hx y)

def strong (i : Fin d) : StrongSubtree (S.forest.tree i) :=
  (A.choice i).toStrongSubtree A.levels_strict

theorem strong_levels (i : Fin d) : (A.strong i).levels = A.levels := rfl

theorem root_frontier :
    S.selectedNodes A.strong (A.levels 0) = S.forest.tupleSet A.rootTuple := by
  ext z
  constructor
  · rintro hz
    rcases z with ⟨i, z⟩
    have hs : z.val ∈ (A.strong i).sourceLevel 0 := ⟨hz, z.property⟩
    rw [strong, StrongSubtree.LevelChoice.toStrongSubtree_sourceLevel,
      StrongSubtree.LevelChoice.level_zero] at hs
    have he : z = A.rootTuple i := Subtype.ext hs
    subst z
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact (A.strong i).root_mem

theorem selected_above (i : Fin d) (x : S.forest.tree i)
    (hx : x ∈ (A.strong i).carrier) : (eta i).val ≤ x :=
  (A.root_above i).trans ((A.strong i).root_below x hx)

/-- Every selected next-level node is the image under the scheduled
lift of an actual mandatory child. This assertion includes nodes in
no admissible cell. -/
theorem next_frontier_rep (i : Fin d) (k : ℕ)
    (z : AtLevel (S.forest.tree i) (A.levels (k + 1)))
    (hz : z.val ∈ (A.strong i).carrier) :
    ∃ x : {x // x ∈ S.coneDemands eta (A.levels k + 1) i},
      (A.lift (A.levels k + 1)).map i x = z := by
  have hs : z.val ∈ (A.strong i).sourceLevel (k + 1) := ⟨hz, z.property⟩
  rw [strong, StrongSubtree.LevelChoice.toStrongSubtree_sourceLevel] at hs
  obtain ⟨x, y, he⟩ := ((A.choice i).level_succ_iff k z.val).mp hs
  let hx := (A.choice i).level_subset_sourceLevel k x.property
  let u := A.childAt i k x.val hx y
  have hx' : x.val ∈ (A.strong i).carrier :=
    Set.mem_iUnion.mpr ⟨k, x.property⟩
  have hu : u ∈ S.coneDemands eta (A.levels k + 1) i := by
    change (eta i).val ≤ y.val
    exact (A.selected_above i x.val hx').trans y.property.le
  refine ⟨⟨u, hu⟩, ?_⟩
  apply Subtype.ext
  change z.val = (A.nextAt i k u).val at he
  rw [A.nextAt_eq i k u hu] at he
  exact he.symm

theorem gap_frontier_subset (k : ℕ) :
    S.selectedNodes A.strong (A.levels (k + 1)) ⊆
      Set.range (fun p : Σ i : Fin d,
        {x // x ∈ S.coneDemands eta (A.levels k + 1) i} =>
        (⟨p.1, (A.lift (A.levels k + 1)).map p.1 p.2⟩ :
          S.forest.Node (A.levels (k + 1)))) := by
  rintro ⟨i, z⟩ hz
  obtain ⟨x, hx⟩ := A.next_frontier_rep i k z hz
  refine ⟨⟨i, x⟩, ?_⟩
  change (⟨i, (A.lift (A.levels k + 1)).map i x⟩ :
    S.forest.Node (A.levels (k + 1))) = ⟨i, z⟩
  rw [hx]

def safeStrong (he : S.Admissible eta) : S.SafeStrong where
  levels := A.levels
  strict := A.levels_strict
  strong := A.strong
  synchronized := A.strong_levels
  root_boring := by
    rw [A.root_frontier]
    exact ((A.lift r).admissible_iff (A.later r).le A.rootDemand).mpr he
  gaps_boring k := S.interval_mono (A.gap_frontier_subset k) (A.lift _).boring

/-- A schedule whose lifts homogenize admissible demand cells produces
a homogeneous safe strong family on all of its selected levels. -/
theorem homogeneous {q : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (c : Fin (q + 1)) (he : S.Admissible eta)
    (hm : ∀ n, r ≤ n →
      ∀ x : (i : Fin d) → {a // a ∈ S.coneDemands eta n i},
        S.Admissible (Lift.oldTuple (S := S) (X := S.coneDemands eta n) x) →
        colour ⟨A.target n, (A.lift n).newTuple x⟩ = c)
    (k : ℕ) (z : S.forest.Tuple (A.levels k))
    (hz : ∀ i, (z i).val ∈ (A.strong i).carrier)
    (ha : S.Admissible z) : colour ⟨A.levels k, z⟩ = c := by
  classical
  cases k with
  | zero =>
    have hroot : z = A.rootTuple := by
      funext i
      have hi : (z i).val ∈ (A.strong i).sourceLevel 0 := ⟨hz i, (z i).property⟩
      rw [strong, StrongSubtree.LevelChoice.toStrongSubtree_sourceLevel,
        StrongSubtree.LevelChoice.level_zero] at hi
      exact Subtype.ext hi
    rw [hroot]
    exact hm r le_rfl A.rootDemand he
  | succ k =>
    let x (i : Fin d) := Classical.choose (A.next_frontier_rep i k (z i) (hz i))
    have heq : (A.lift (A.levels k + 1)).newTuple x = z := by
      funext i
      exact Classical.choose_spec (A.next_frontier_rep i k (z i) (hz i))
    have hx : S.Admissible
        (Lift.oldTuple (S := S) (X := S.coneDemands eta (A.levels k + 1)) x) := by
      apply ((A.lift (A.levels k + 1)).admissible_iff (A.later _).le x).mp
      rw [heq]
      exact ha
    have hc := hm (A.levels k + 1)
      ((A.root_le_level k).trans (Nat.le_succ _)) x hx
    rw [heq] at hc
    exact hc

end LiftSchedule

/-- The manuscript's dense-to-strong proposition, conditional only on
the precise dense-matrix property. No use of the constrained Milliken
theorem, and no assumptions on the unused or illegal cells. -/
theorem strong_of_dense (hd : S.DenseMatrixProperty)
    {q : ℕ} (colour : S.LevelTuple → Fin (q + 1)) :
    ∃ (R : S.SafeStrong) (c : Fin (q + 1)),
      ∀ k (x : S.forest.Tuple (R.levels k)),
        (∀ i, (x i).val ∈ (R.strong i).carrier) →
        S.Admissible x → colour ⟨R.levels k, x⟩ = c := by
  classical
  obtain ⟨r, eta, c, he, hden⟩ := (S.denseMatrixProperty_iff.mp hd) q colour
  have hall (n : ℕ) :
      ∃ H, n < H ∧
        ∃ L : S.Lift (S.coneDemands eta n) H,
          r ≤ n → ∀ x : (i : Fin d) → {a // a ∈ S.coneDemands eta n i},
            S.Admissible (Lift.oldTuple (S := S) (X := S.coneDemands eta n) x) →
            colour ⟨H, L.newTuple x⟩ = c := by
    by_cases hn : r ≤ n
    · obtain ⟨H, hH, L, hL⟩ := hden n hn
      exact ⟨H, hH, L, fun _ => hL⟩
    · refine ⟨n + 1, Nat.lt_succ_self n,
        S.zeroLift (Nat.le_succ n) (S.coneDemands eta n), ?_⟩
      exact fun h => (hn h).elim
  choose H hH L hL using hall
  let A : LiftSchedule (S := S) eta := ⟨H, hH, L⟩
  exact ⟨A.safeStrong he, c, A.homogeneous colour c he hL⟩

end System
end
end AxiomatizedMilliken
