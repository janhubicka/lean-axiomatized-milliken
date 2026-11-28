import AxiomatizedMilliken.EndpointLift
import Milliken.GeneralTree.ChosenStrong

/-!
# Strong trees from a prescribed level sequence and completed lifts

Unlike the dense-to-strong construction, padding intervals may be
empty. This is essential for a protected initial segment. The full
maps can also be specified on unused child cones; the geometric
LevelChoice constructor selects exactly the relevant representatives.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace System
variable {d : ℕ} (S : System d)

structure FullSchedule where
  levels : ℕ → ℕ
  strict : StrictMono levels
  root : S.forest.Tuple (levels 0)
  root_boring : S.Admissible root
  lift : ∀ k, S.Lift (n := levels k + 1) (fun _ => Set.univ) (levels (k + 1))

namespace FullSchedule
variable {S : System d} (A : S.FullSchedule)

abbrev identity (i : Fin d) := identityStrongSubtree (S.forest.tree i)

def childAt (i : Fin d) (k : ℕ) (x : S.forest.tree i)
    (hx : x ∈ (identity (S := S) i).sourceLevel (A.levels k))
    (y : ChildIndex (S.forest.tree i) x) :
    AtLevel (S.forest.tree i) (A.levels k + 1) :=
  ⟨y.val, ((S.forest.tree i).level_covBy y.property).trans
    (congrArg (fun n : ℕ => n + 1) hx.2)⟩

def choice (i : Fin d) : StrongSubtree.LevelChoice (identity (S := S) i) A.levels where
  root := (A.root i).val
  root_mem := ⟨Set.mem_univ _, (A.root i).property⟩
  next k x hx y := ((A.lift k).map i ⟨A.childAt i k x hx y, Set.mem_univ _⟩).val
  next_mem k x hx y :=
    ⟨Set.mem_univ _, ((A.lift k).map i
      ⟨A.childAt i k x hx y, Set.mem_univ _⟩).property⟩
  next_above k x hx y := (A.lift k).extends_node i ⟨A.childAt i k x hx y, Set.mem_univ _⟩

def strong (i : Fin d) : StrongSubtree (S.forest.tree i) :=
  (A.choice i).toStrongSubtree A.strict

theorem strong_levels (i : Fin d) : (A.strong i).levels = A.levels := rfl

theorem root_frontier :
    S.selectedNodes A.strong (A.levels 0) = S.forest.tupleSet A.root := by
  ext z
  constructor
  · intro hz
    rcases z with ⟨i, z⟩
    have hs : z.val ∈ (A.strong i).sourceLevel 0 := ⟨hz, z.property⟩
    rw [strong, StrongSubtree.LevelChoice.toStrongSubtree_sourceLevel,
      StrongSubtree.LevelChoice.level_zero] at hs
    have he : z = A.root i := Subtype.ext hs
    subst z
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact (A.strong i).root_mem

theorem next_frontier_rep (i : Fin d) (k : ℕ)
    (z : AtLevel (S.forest.tree i) (A.levels (k + 1)))
    (hz : z.val ∈ (A.strong i).carrier) :
    ∃ x : AtLevel (S.forest.tree i) (A.levels k + 1),
      (A.lift k).map i ⟨x, Set.mem_univ _⟩ = z := by
  have hs : z.val ∈ (A.strong i).sourceLevel (k + 1) := ⟨hz, z.property⟩
  rw [strong, StrongSubtree.LevelChoice.toStrongSubtree_sourceLevel] at hs
  obtain ⟨x, y, he⟩ := ((A.choice i).level_succ_iff k z.val).mp hs
  exact ⟨A.childAt i k x.val ((A.choice i).level_subset_sourceLevel k x.property) y,
    Subtype.ext he.symm⟩

/-- An actual mandatory child above a selected parent has its
scheduled representative in the next selected frontier. -/
theorem child_image_mem (i : Fin d) (k : ℕ)
    (p : AtLevel (S.forest.tree i) (A.levels k))
    (hp : p.val ∈ (A.strong i).carrier)
    (x : AtLevel (S.forest.tree i) (A.levels k + 1))
    (hpx : p.val ≤ x.val) :
    ((A.lift k).map i ⟨x, Set.mem_univ _⟩).val ∈ (A.strong i).carrier := by
  have hp' : p.val ∈ (A.choice i).level k := by
    have hh : p.val ∈ (A.strong i).sourceLevel k := ⟨hp, p.property⟩
    rw [strong, StrongSubtree.LevelChoice.toStrongSubtree_sourceLevel] at hh
    exact hh
  have hlt : p.val < x.val := by
    apply lt_of_le_of_ne hpx
    intro he
    have hh := p.property
    rw [he, x.property] at hh
    omega
  have hcov : p.val ⋖ x.val := by
    refine ⟨hlt, ?_⟩
    intro y hpy hyx
    have h1 : (S.forest.tree i).level p.val < (S.forest.tree i).level y :=
      (S.forest.tree i).level_lt hpy
    have h2 : (S.forest.tree i).level y < (S.forest.tree i).level x.val :=
      (S.forest.tree i).level_lt hyx
    rw [p.property] at h1
    rw [x.property] at h2
    omega
  apply Set.mem_iUnion.mpr
  refine ⟨k + 1, ((A.choice i).level_succ_iff k _).mpr ?_⟩
  refine ⟨⟨p.val, hp'⟩, ⟨x.val, hcov⟩, ?_⟩
  rfl

/-- Exact recurrence for the selected frontier. Its membership is
equivalent to membership of the preceding selected ancestor and
agreement with the scheduled lift at the mandatory child.
This criterion is independent of the construction of the lifts. -/
theorem next_mem_iff (i : Fin d) (k : ℕ)
    (z : AtLevel (S.forest.tree i) (A.levels (k + 1))) :
    z.val ∈ (A.strong i).carrier ↔
      (AtLevel.ancestor (S.forest.tree i)
        (A.strict.monotone (Nat.le_succ k)) z).val ∈ (A.strong i).carrier ∧
      (A.lift k).map i ⟨AtLevel.ancestor (S.forest.tree i)
        (Nat.succ_le_of_lt (A.strict (Nat.lt_succ_self k))) z, Set.mem_univ _⟩ = z := by
  let h := A.strict.monotone (Nat.le_succ k)
  let h' := Nat.succ_le_of_lt (A.strict (Nat.lt_succ_self k))
  let p := AtLevel.ancestor (S.forest.tree i) h z
  let x := AtLevel.ancestor (S.forest.tree i) h' z
  change z.val ∈ (A.strong i).carrier ↔ p.val ∈ (A.strong i).carrier ∧
    (A.lift k).map i ⟨x, Set.mem_univ _⟩ = z
  constructor
  · intro hz
    obtain ⟨u, hu, hul, huz⟩ :=
      (A.strong i).predecessor_exists k z.val hz z.property
    have hp : p = (⟨u, hul⟩ : AtLevel (S.forest.tree i) (A.levels k)) :=
      AtLevel.ancestor_eq_of_le _ h _ z huz
    have hp' : p.val ∈ (A.strong i).carrier :=
      (congrArg Subtype.val hp).symm ▸ hu
    obtain ⟨v, hv⟩ := A.next_frontier_rep i k z hz
    have he : x = v := AtLevel.ancestor_eq_of_le _ h' v z (by
      have hh := (A.lift k).extends_node i ⟨v, Set.mem_univ _⟩
      rw [hv] at hh
      exact hh)
    refine ⟨hp', ?_⟩
    rw [he]
    exact hv
  · rintro ⟨hp, hx⟩
    have he : AtLevel.ancestor (S.forest.tree i) (Nat.le_succ (A.levels k)) x = p :=
      AtLevel.ancestor_comp (S.forest.tree i) (Nat.le_succ (A.levels k)) h' z
    have hpx : p.val ≤ x.val := by
      have hh := AtLevel.ancestor_le (S.forest.tree i) (Nat.le_succ (A.levels k)) x
      rw [he] at hh
      exact hh
    have hh := A.child_image_mem i k p hp x hpx
    rw [hx] at hh
    exact hh

def safeStrong : S.SafeStrong where
  levels := A.levels
  strict := A.strict
  strong := A.strong
  synchronized := A.strong_levels
  root_boring := by
    rw [A.root_frontier]
    exact A.root_boring
  gaps_boring k := by
    apply S.interval_mono _ (A.lift k).boring
    rintro ⟨i, z⟩ hz
    obtain ⟨x, hx⟩ := A.next_frontier_rep i k z hz
    refine ⟨⟨i, ⟨x, Set.mem_univ _⟩⟩, ?_⟩
    change (⟨i, (A.lift k).map i ⟨x, Set.mem_univ _⟩⟩ :
      S.forest.Node (A.levels (k + 1))) = ⟨i, z⟩
    rw [hx]

/-- Whenever the selected levels are consecutive from the ambient
root, the selected frontier is the entire level. This is the
protected-prefix part of the graft construction. -/
theorem full_prefix (m : ℕ) (hfixed : ∀ j, j < m → A.levels j = j)
    (k : ℕ) (hk : k < m) (i : Fin d) (x : S.forest.tree i)
    (hx : (S.forest.tree i).level x = k) :
    x ∈ (A.strong i).carrier := by
  induction k generalizing x with
  | zero =>
    have hroot : (S.forest.tree i).level (A.root i).val = 0 :=
      (A.root i).property.trans (hfixed 0 hk)
    have he : x = (A.root i).val := by
      have hx0 : (⊥ : S.forest.tree i) = x :=
        (S.forest.tree i).eq_of_le_of_level_eq bot_le
          ((S.forest.tree i).level_root.trans hx.symm)
      have hr0 : (⊥ : S.forest.tree i) = (A.root i).val :=
        (S.forest.tree i).eq_of_le_of_level_eq bot_le
          ((S.forest.tree i).level_root.trans hroot.symm)
      exact hx0.symm.trans hr0
    rw [he]
    exact (A.strong i).root_mem
  | succ k ih =>
    let T := S.forest.tree i
    let p := AtLevel.ancestor T (Nat.le_succ k) ⟨x, hx⟩
    have hp : p.val ∈ (A.strong i).carrier :=
      ih (by omega) p.val p.property
    have hpx : p.val ≤ x := AtLevel.ancestor_le T _ ⟨x, hx⟩
    have hcov : p.val ⋖ x := by
      have hlt : p.val < x := by
        apply lt_of_le_of_ne hpx
        intro he
        have hh := p.property
        rw [he, hx] at hh
        omega
      refine ⟨hlt, ?_⟩
      intro y hpy hyx
      have h1 := T.level_lt hpy
      have h2 := T.level_lt hyx
      change T.level p.val < T.level y at h1
      change T.level y < T.level x at h2
      rw [p.property] at h1
      rw [hx] at h2
      omega
    have hp' : T.level p.val = (A.strong i).levels k :=
      p.property.trans (hfixed k (by omega)).symm
    obtain ⟨z, hz, _⟩ := (A.strong i).successor_unique k p.val hp hp' x hcov
    have hzlev : T.level z = T.level x :=
      hz.2.1.trans ((hfixed (k + 1) hk).trans hx.symm)
    have he : z = x := (T.eq_of_le_of_level_eq hz.2.2 hzlev.symm).symm
    rw [← he]
    exact hz.1

end FullSchedule
end System
end
end AxiomatizedMilliken
