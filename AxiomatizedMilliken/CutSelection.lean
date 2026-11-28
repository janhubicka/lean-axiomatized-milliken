import AxiomatizedMilliken.Density
import Milliken.GeneralTree.CompressedSourceFrame

/-!
# Complete-level cuts

Failure at one demand level persists at all later levels. Since each
complete level product and the palette are finite, one can choose
a single next cut beyond the obstruction for every admissible root
and every colour. This part is independent of compression geometry.
-/

namespace AxiomatizedMilliken

open Milliken Milliken.GeneralTree

namespace System

variable {d : ℕ} (S : System d)

def OneStepProperty : Prop :=
  ∀ q : ℕ, ∀ colour : S.LevelTuple → Fin (q + 1),
    ∃ (r : ℕ) (eta : S.forest.Tuple r) (c : Fin (q + 1)),
      S.Admissible eta ∧ S.DenseSome colour eta c (r + 1)

theorem oneStep_of_dense (h : S.DenseMatrixProperty) :
    S.OneStepProperty := by
  intro q colour
  obtain ⟨r, eta, c, he, hd⟩ := (S.denseMatrixProperty_iff.mp h) q colour
  exact ⟨r, eta, c, he, hd (r + 1) (Nat.le_succ r)⟩

/-- All potential roots and colours on one complete level have a
common bound on their obstructions. No global degree bound is used. -/
theorem exists_next_cut {q : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (hfail : ∀ (r : ℕ) (eta : S.forest.Tuple r) (c : Fin (q + 1)),
      S.Admissible eta → ∃ N, r ≤ N ∧ ¬ S.DenseSome colour eta c N)
    (r : ℕ) :
    ∃ s, r < s ∧
      ∀ (eta : S.forest.Tuple r) (c : Fin (q + 1)),
        S.Admissible eta → ¬ S.DenseSome colour eta c s := by
  classical
  letI : ∀ i : Fin d, Finite (AtLevel (S.forest.tree i) r) :=
    fun i => AtLevel.finite (S.forest.tree i) r
  letI : Finite (S.forest.Tuple r) :=
    inferInstanceAs (Finite ((i : Fin d) → AtLevel (S.forest.tree i) r))
  letI : Fintype (S.forest.Tuple r × Fin (q + 1)) := Fintype.ofFinite _
  let N (p : S.forest.Tuple r × Fin (q + 1)) : ℕ :=
    if he : S.Admissible p.1 then Classical.choose (hfail r p.1 p.2 he) else r
  let s := max r (Finset.univ.sup N) + 1
  refine ⟨s, Nat.lt_succ_of_le (le_max_left _ _), ?_⟩
  intro eta c he
  have hbound : N (eta, c) ≤ Finset.univ.sup N :=
    Finset.le_sup (f := N) (Finset.mem_univ (eta, c))
  have hNs : N (eta, c) ≤ s :=
    hbound.trans ((le_max_right _ _).trans (Nat.le_succ _))
  have hbad : ¬ S.DenseSome colour eta c (N (eta, c)) := by
    simpa only [N, dif_pos he] using (Classical.choose_spec (hfail r eta c he)).2
  exact S.failure_persists colour eta c hNs hbad

/-- The sequence starts with zero and defeats every colour above
every admissible root at every selected next complete level. -/
theorem exists_obstructing_cuts {q : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (hno : ¬ ∃ (r : ℕ) (eta : S.forest.Tuple r) (c : Fin (q + 1)),
      S.Admissible eta ∧ ∀ n, r ≤ n → S.DenseSome colour eta c n) :
    ∃ a : CompressedSourceSelection,
      ∀ (j : ℕ) (eta : S.forest.Tuple (a.indices j)) (c : Fin (q + 1)),
        S.Admissible eta → ¬ S.DenseSome colour eta c (a.indices (j + 1)) := by
  classical
  have hf (r : ℕ) (eta : S.forest.Tuple r) (c : Fin (q + 1))
      (he : S.Admissible eta) :
      ∃ N, r ≤ N ∧ ¬ S.DenseSome colour eta c N := by
    by_contra hn
    apply hno
    refine ⟨r, eta, c, he, ?_⟩
    intro n hr
    by_contra hb
    exact hn ⟨n, hr, hb⟩
  let next (r : ℕ) := Classical.choose (S.exists_next_cut colour hf r)
  let a : ℕ → ℕ := Nat.rec 0 (fun _ r => next r)
  have ha (j : ℕ) : a j < a (j + 1) :=
    (Classical.choose_spec (S.exists_next_cut colour hf (a j))).1
  let cuts : CompressedSourceSelection :=
    { indices := a
      zero := rfl
      strictMono := strictMono_nat_of_lt_succ ha }
  refine ⟨cuts, ?_⟩
  intro j eta c he
  exact (Classical.choose_spec (S.exists_next_cut colour hf (a j))).2 eta c he

end System
end AxiomatizedMilliken
