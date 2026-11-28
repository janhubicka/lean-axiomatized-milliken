import AxiomatizedMilliken.Statements
import Milliken.GeneralTree.ProtectedFusionLimit

/-!
# Protected limits of safe synchronized strong refinements

Use the existing checked ordinary strong-tree fusion limit in each
coordinate. Safety of the limit follows from the finite-gap condition
on the joint frontier. This is independent of the coloring and can be
used later for both stabilization and the Ellentuck closedness proof.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace System
variable {d : ℕ} {S : System d}

/-- Include the level sets explicitly, even when d = 0. In positive
dimension the extra condition follows from the nonempty coordinate
frontiers, but in dimension zero it is indispensable. -/
def SafeStrong.Refines (R Q : S.SafeStrong) : Prop :=
  Set.range R.levels ⊆ Set.range Q.levels ∧
    ∀ i, (R.strong i).Refines (Q.strong i)

/-- Explicit synchronization of the protected level sequence is included
even when the coordinate set is empty. -/
structure ProtectedSequence (S : System d) where
  seq : ℕ → S.SafeStrong
  descending : ∀ n, (seq (n + 1)).Refines (seq n)
  protected_approx : ∀ n i, r (n + 1) ((seq (n + 1)).strong i) =
    r (n + 1) ((seq n).strong i)
  protected_levels : ∀ n j, j ≤ n → (seq (n + 1)).levels j = (seq n).levels j

namespace ProtectedSequence
variable (P : ProtectedSequence S)

theorem levels_stable {j m n : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) :
    (P.seq n).levels j = (P.seq m).levels j := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
      exact (P.protected_levels n j (hjm.trans hmn)).trans ih

def limitLevels (j : ℕ) : ℕ := (P.seq (j + 1)).levels j

theorem limitLevels_strict : StrictMono P.limitLevels := by
  apply strictMono_nat_of_lt_succ
  intro j
  change (P.seq (j + 1)).levels j < (P.seq (j + 2)).levels (j + 1)
  rw [← P.protected_levels (j + 1) j (Nat.le_succ j)]
  exact (P.seq (j + 2)).strict (Nat.lt_succ_self j)

def limitTree (i : Fin d) : StrongSubtree (S.forest.tree i) :=
  generalFusionLimit (fun n => (P.seq n).strong i)
    (fun n => P.protected_approx n i)

theorem limit_sourceLevel (i : Fin d) (j : ℕ) :
    (P.limitTree i).sourceLevel j = ((P.seq (j + 1)).strong i).sourceLevel j :=
  generalFusionLimit_sourceLevel (fun n => (P.seq n).strong i)
    (fun n => P.protected_approx n i) j

theorem limit_synchronized (i : Fin d) : (P.limitTree i).levels = P.limitLevels := by
  funext j
  obtain ⟨x, hx⟩ := (P.limitTree i).sourceLevel_nonempty j
  have h := hx
  rw [P.limit_sourceLevel i j] at h
  exact hx.2.symm.trans (h.2.trans (congrFun ((P.seq (j + 1)).synchronized i) j))

theorem limit_frontier (j : ℕ) :
    S.selectedNodes P.limitTree (P.limitLevels j) =
      S.selectedNodes (P.seq (j + 1)).strong (P.limitLevels j) := by
  ext x
  change x.2.val ∈ (P.limitTree x.1).carrier ↔
    x.2.val ∈ ((P.seq (j + 1)).strong x.1).carrier
  have h₁ : (S.forest.tree x.1).level x.2.val = (P.limitTree x.1).levels j :=
    x.2.property.trans (congrFun (P.limit_synchronized x.1) j).symm
  have h₂ : (S.forest.tree x.1).level x.2.val = ((P.seq (j + 1)).strong x.1).levels j :=
    x.2.property.trans (congrFun ((P.seq (j + 1)).synchronized x.1) j).symm
  constructor
  · intro hx
    have hmem : x.2.val ∈ (P.limitTree x.1).sourceLevel j := ⟨hx, h₁⟩
    rw [P.limit_sourceLevel] at hmem
    exact hmem.1
  · intro hx
    have hmem : x.2.val ∈ ((P.seq (j + 1)).strong x.1).sourceLevel j := ⟨hx, h₂⟩
    rw [← P.limit_sourceLevel] at hmem
    exact hmem.1

def limit : S.SafeStrong where
  levels := P.limitLevels
  strict := P.limitLevels_strict
  strong := P.limitTree
  synchronized := P.limit_synchronized
  root_boring := by
    rw [P.limit_frontier]
    exact (P.seq 1).root_boring
  gaps_boring := by
    intro j
    rw [P.limit_frontier]
    have he : P.limitLevels j = (P.seq (j + 2)).levels j :=
      (P.protected_levels (j + 1) j (Nat.le_succ j)).symm
    rw [he]
    exact (P.seq (j + 2)).gaps_boring j

theorem levelRanges_descend {m n : ℕ} (h : m ≤ n) :
    Set.range (P.seq n).levels ⊆ Set.range (P.seq m).levels := by
  induction n, h using Nat.le_induction with
  | base => exact Set.Subset.rfl
  | succ n hmn ih => exact (P.descending n).1.trans ih

theorem limit_refines (k : ℕ) : P.limit.Refines (P.seq k) := by
  constructor
  · rintro _ ⟨j, rfl⟩
    change P.limitLevels j ∈ Set.range (P.seq k).levels
    by_cases hk : k ≤ j + 1
    · exact P.levelRanges_descend hk ⟨j, rfl⟩
    · refine ⟨j, ?_⟩
      exact P.levels_stable (Nat.le_succ j) (by omega)
  · intro i
    exact generalFusionLimit_refines (fun n => (P.seq n).strong i)
      (fun n => (P.descending n).2 i) (fun n => P.protected_approx n i) k

theorem limit_approx (i : Fin d) (n : ℕ) :
    r n (P.limit.strong i) = r n ((P.seq n).strong i) :=
  generalFusionLimit_approx (fun k => (P.seq k).strong i)
    (fun k => P.protected_approx k i) n

/-- Every decision hereditary under refinement remains true at the
limit once it holds at a stage. Prefix-sensitive decisions will use
limit_approx together with the protected approximation hypothesis. -/
theorem limit_preserves (A : S.SafeStrong → Prop)
    (hA : ∀ {R Q : S.SafeStrong}, R.Refines Q → A Q → A R)
    (k : ℕ) (hk : A (P.seq k)) : A P.limit :=
  hA (P.limit_refines k) hk

end ProtectedSequence
end System
end
end AxiomatizedMilliken
