import AxiomatizedMilliken.Applications.WordTree
import AxiomatizedMilliken.ZeroPath

/-!
# Joint safety is stronger than singleton safety

The alphabet is exactly {0,1,2}; the hereditary rule forbids the
simultaneous occurrence of the two nonzero letters in one column.
The actual witnesses are the words 01 and 12, above the distinct
words 0 and 1. Every singleton is admissible, while the pair is not
a boring one-step frontier. In particular this is a one-tree example,
not an obstruction requiring distinct product coordinates.
-/

namespace AxiomatizedMilliken.Applications.JointConstraints
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.SingleTree
open AxiomatizedMilliken.Applications.WordProfiles
noncomputable section

abbrev z : Fin 3 := 0

def letter {n : ℕ} (x : (forest z).Node (n+1)) : Fin 3 :=
  (tower z).decode x.2 (Fin.last n)

def rule (n : ℕ) : BoringFamily ((forest z).Node (n+1)) where
  allowed := {X | ¬ ((∃ x ∈ X, letter x = 1) ∧ (∃ x ∈ X, letter x = 2))}
  empty_mem := by simp
  downward := by
    intro X Y hXY hY hbad
    obtain ⟨⟨x,hx,hx1⟩,⟨y,hy,hy2⟩⟩ := hbad
    exact hY ⟨⟨x,hXY hx,hx1⟩,⟨y,hXY hy,hy2⟩⟩

abbrev system : System 1 where
  forest := forest z
  profiled := Finset.univ
  rule := JointConstraints.rule

theorem nonzero_not_ignored {n : ℕ} (x : (forest z).Node (n+1))
    (hx : letter x ≠ 0) : x ∉ system.ignored n := by
  intro hi
  exact hx (ignored_last_zero z x hi)

/-- Removing zero endpoints changes neither of the two tests. -/
theorem step_iff {n : ℕ} (X : Set ((forest z).Node (n+1))) :
    system.BoringStep n X ↔
      ¬ ((∃ x ∈ X, letter x = 1) ∧ (∃ x ∈ X, letter x = 2)) := by
  change (¬ ((∃ x ∈ X \ system.ignored n, letter x = 1) ∧
    (∃ x ∈ X \ system.ignored n, letter x = 2))) ↔ _
  constructor
  · intro hb hbad
    obtain ⟨⟨x,hx,h1⟩,⟨y,hy,h2⟩⟩ := hbad
    exact hb ⟨⟨x,⟨hx,nonzero_not_ignored x (by rw [h1]; decide)⟩,h1⟩,
      ⟨y,⟨hy,nonzero_not_ignored y (by rw [h2]; decide)⟩,h2⟩⟩
  · intro hb hbad
    obtain ⟨⟨x,hx,h1⟩,⟨y,hy,h2⟩⟩ := hbad
    exact hb ⟨⟨x,hx.1,h1⟩,⟨y,hy.1,h2⟩⟩

theorem singleton_step {n : ℕ} (x : (forest z).Node (n+1)) :
    system.BoringStep n {x} := by
  apply (step_iff {x}).mpr
  rintro ⟨⟨y,hy,h1⟩,⟨w,hw,h2⟩⟩
  have hy' : y = x := Set.mem_singleton_iff.mp hy
  have hw' : w = x := Set.mem_singleton_iff.mp hw
  subst y
  subst w
  exact (show (1 : Fin 3) ≠ 2 by decide) (h1.symm.trans h2)

theorem singleton_interval {n h : ℕ} (x : (forest z).Node h) :
    system.BoringInterval n {x} := by
  intro t ht hn
  rw [Set.image_singleton]
  exact singleton_step _

def parent0 : AtLevel (tree z) 1 := (tower z).encode (fun _ => 0)
def parent1 : AtLevel (tree z) 1 := (tower z).encode (fun _ => 1)
def child01 : (forest z).Node 2 := ⟨0,appendAt z parent0 1⟩
def child12 : (forest z).Node 2 := ⟨0,appendAt z parent1 2⟩

theorem parents_ne : parent0 ≠ parent1 := by
  intro he
  have hw := congrArg ((tower z).decode (n := 1)) he
  rw [parent0,parent1,(tower z).decode_encode,(tower z).decode_encode] at hw
  have hh := congrFun hw (0 : Fin 1)
  change (0 : Fin 3) = 1 at hh
  exact (show (0 : Fin 3) ≠ 1 by decide) hh

theorem children_distinct_parents :
    (forest z).ancestor (show 1 ≤ 2 by decide) child01 ≠
      (forest z).ancestor (show 1 ≤ 2 by decide) child12 := by
  intro h
  have h0 : (forest z).ancestor (show 1 ≤ 2 by decide) child01 =
      (⟨0,parent0⟩ : (forest z).Node 1) := by
    change (⟨0,AtLevel.ancestor (tree z) (show 1 ≤ 2 by decide)
      (appendAt z parent0 1)⟩ : (forest z).Node 1) = ⟨0,parent0⟩
    rw [appendAt_ancestor]
  have h1 : (forest z).ancestor (show 1 ≤ 2 by decide) child12 =
      (⟨0,parent1⟩ : (forest z).Node 1) := by
    change (⟨0,AtLevel.ancestor (tree z) (show 1 ≤ 2 by decide)
      (appendAt z parent1 2)⟩ : (forest z).Node 1) = ⟨0,parent1⟩
    rw [appendAt_ancestor]
  exact parents_ne (eq_of_heq (Sigma.mk.inj (h0.symm.trans (h.trans h1))).2)

theorem pair_not_boring :
    ¬ system.BoringStep 1 {child01,child12} := by
  intro hb
  apply (step_iff _).mp hb
  refine ⟨⟨child01,by simp,?_⟩,⟨child12,by simp,?_⟩⟩
  · exact appendAt_last z parent0 1
  · exact appendAt_last z parent1 2

/-- The exact finite witness on one tree: no singleton condition
can replace the full-frontier test. -/
theorem joint_not_transversal :
    (∀ x ∈ ({child01,child12} : Set ((forest z).Node 2)),
      system.BoringStep 1 {x}) ∧
    ¬ system.BoringStep 1 {child01,child12} ∧
    (forest z).ancestor (show 1 ≤ 2 by decide) child01 ≠
      (forest z).ancestor (show 1 ≤ 2 by decide) child12 :=
  ⟨fun x _ => singleton_step x,pair_not_boring,children_distinct_parents⟩

end
end AxiomatizedMilliken.Applications.JointConstraints
