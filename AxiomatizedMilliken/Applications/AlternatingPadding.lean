import AxiomatizedMilliken.Applications.WordTree
import AxiomatizedMilliken.ShapeMonoid
import AxiomatizedMilliken.FullSchedule

/-!
# Shape compatibility is not automatic

All even-position steps are boring; at odd positions only zero
children may be used in padding. The schedules starting at the
one-letter words 0 and 1 and retaining all subsequent levels are
safe. Their canonical parametrizations compose to a map sending
the empty word to 01. This is impossible for a safe parametrization:
its root padding would contain a nonzero letter at position 1.

We use the actual single-tree System, FullSchedule, safeMaps and
CompositionClosed definitions, not a surrogate notion of map.
-/

namespace AxiomatizedMilliken.Applications.AlternatingPadding
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.SingleTree
open AxiomatizedMilliken.Applications.WordProfiles
noncomputable section

abbrev z : Fin 2 := 0

def rule (n : ℕ) : BoringFamily ((forest z).Node (n+1)) := by
  exact if n % 2 = 0 then
    { allowed := Set.univ
      empty_mem := Set.mem_univ _
      downward := fun _ _ => Set.mem_univ _ }
  else
    { allowed := {∅}
      empty_mem := rfl
      downward := by
        intro X Y hXY hY
        have he : Y = ∅ := Set.mem_singleton_iff.mp hY
        apply Set.mem_singleton_iff.mpr
        apply Set.Subset.antisymm _ (Set.empty_subset _)
        rw [he] at hXY
        exact hXY }

abbrev system : System 1 where
  forest := forest z
  profiled := Finset.univ
  rule := AlternatingPadding.rule

abbrev L := labelling z

theorem even_step (n : ℕ) (hn : n % 2 = 0)
    (X : Set ((forest z).Node (n+1))) : system.BoringStep n X := by
  change X \ system.ignored n ∈ (rule n).allowed
  simp [rule,hn]

theorem odd_step_only_ignored (n : ℕ) (hn : n % 2 ≠ 0)
    (X : Set ((forest z).Node (n+1))) (hb : system.BoringStep n X) :
    X ⊆ system.ignored n := by
  change X \ system.ignored n ∈ (rule n).allowed at hb
  have he : X \ system.ignored n = ∅ := by
    simpa [rule,hn] using hb
  intro x hx
  by_contra hni
  have hm : x ∈ X \ system.ignored n := ⟨hx,hni⟩
  rw [he] at hm
  exact hm

def emptyWord : AtLevel (tree z) 0 :=
  ⟨⊥,(tree z).level_root⟩

def one (a : Fin 2) : AtLevel (tree z) 1 :=
  appendAt z emptyWord a

theorem one_val (a : Fin 2) :
    (one a).val = L.childValue (⊥ : tree z) a :=
  appendAt_val z emptyWord a

/-- No padding remains after the one-letter root. -/
def schedule (a : Fin 2) : system.FullSchedule where
  levels k := k+1
  strict := by
    intro i j h
    change i + 1 < j + 1
    exact Nat.add_lt_add_right h 1
  root := fun _ => one a
  root_boring := by
    intro t ht hn
    have he : t = 0 := by omega
    subst t
    exact even_step 0 rfl _
  lift k := system.zeroLift (show k+1+1 ≤ (k+1)+1 from le_rfl)
    (fun _ => Set.univ)

abbrev prefixSafe (a : Fin 2) : system.SafeStrong :=
  (schedule a).safeStrong

abbrev prefixMap (a : Fin 2) : tree z → tree z :=
  Shape.param (S := system) L (prefixSafe a)

theorem prefixMap_root (a : Fin 2) :
    prefixMap a (⊥ : tree z) = (one a).val := by
  let Q := (prefixSafe a).strong 0
  have hm := L.ambientParam_mem Q (⊥ : tree z)
  have hl := L.ambientParam_level Q (⊥ : tree z)
  rw [(tree z).level_root] at hl
  have h := (tree z).eq_of_le_of_level_eq (Q.root_below _ hm)
    (Q.root_level.trans hl.symm)
  exact h.symm

theorem prefixMap_one (a b : Fin 2) :
    prefixMap a (one b).val = (appendAt z (one a) b).val := by
  have h := L.ambientParam_child_above ((prefixSafe a).strong 0)
    (⊥ : tree z) b
  rw [← one_val b] at h
  change L.childValue (prefixMap a (⊥ : tree z)) b ≤
    prefixMap a (one b).val at h
  rw [prefixMap_root a,← appendAt_val z (one a) b] at h
  have hl := Shape.param_level (S := system) L (prefixSafe a) (one b).val
  rw [(one b).property] at hl
  have hl' : (tree z).level (prefixMap a (one b).val) = 2 := hl
  exact ((tree z).eq_of_le_of_level_eq h
    ((appendAt z (one a) b).property.trans hl'.symm)).symm

def badRoot : AtLevel (tree z) 2 := appendAt z (one 0) 1

theorem composite_root :
    (prefixMap 0 ∘ prefixMap 1) (⊥ : tree z) = badRoot.val := by
  change prefixMap 0 (prefixMap 1 (⊥ : tree z)) = _
  rw [prefixMap_root 1,prefixMap_one 0 1] <;> rfl

/-- The nonzero second letter prevents this word from being the
root of any boring strong subtree. -/
theorem no_safe_root :
    ∀ R : system.SafeStrong,
      Shape.param (S := system) L R (⊥ : tree z) ≠ badRoot.val := by
  intro R he
  have hl := Shape.param_level (S := system) L R (⊥ : tree z)
  rw [(tree z).level_root,he,badRoot.property] at hl
  let u : AtLevel (tree z) (R.levels 0) := ⟨badRoot.val,
    badRoot.property.trans hl⟩
  let x : (forest z).Node (R.levels 0) := ⟨0,u⟩
  have hx : x ∈ system.selectedNodes R.strong (R.levels 0) := by
    change badRoot.val ∈ (R.strong 0).carrier
    rw [← he]
    exact L.ambientParam_mem (R.strong 0) _
  have ht : 1 < R.levels 0 := by omega
  have hb := R.root_boring 1 ht (Nat.zero_le 1)
  have hsub := odd_step_only_ignored 1 (by decide) _ hb
  have ha : (forest z).ancestor (Nat.succ_le_of_lt ht) x =
      (⟨0,badRoot⟩ : (forest z).Node 2) := by
    change (⟨0,AtLevel.ancestor (tree z) (Nat.succ_le_of_lt ht) u⟩ :
      (forest z).Node 2) = ⟨0,badRoot⟩
    have hu : AtLevel.ancestor (tree z) (Nat.succ_le_of_lt ht) u =
        badRoot := AtLevel.ancestor_eq_of_le _ _ _ _ le_rfl
    rw [hu]
  have hi : (⟨0,badRoot⟩ : (forest z).Node 2) ∈ system.ignored 1 :=
    hsub ⟨x,hx,ha⟩
  have hz := ignored_last_zero z (⟨0,badRoot⟩ : (forest z).Node 2) hi
  change (tower z).decode badRoot (Fin.last 1) = 0 at hz
  have h1 : (tower z).decode badRoot (Fin.last 1) = 1 :=
    appendAt_last z (one 0) 1
  exact (show (1 : Fin 2) ≠ 0 by decide) (h1.symm.trans hz)

/-- The actual set of all safe canonical maps is not closed under
composition, even though the system satisfies all hereditary-rule
axioms. -/
theorem not_compositionClosed :
    ¬ Shape.CompositionClosed (S := system) L := by
  intro hc
  have hm := hc (prefixMap 0) (prefixMap 1)
    ⟨prefixSafe 0,rfl⟩ ⟨prefixSafe 1,rfl⟩
  obtain ⟨R,hR⟩ := hm
  exact no_safe_root R ((congrFun hR (⊥ : tree z)).trans composite_root)

theorem not_preservesBoring :
    ¬ Shape.PreservesBoring (S := system) L := by
  intro hp
  exact not_compositionClosed
    (Shape.compositionClosed_of_preserves (S := system) L hp)

end
end AxiomatizedMilliken.Applications.AlternatingPadding
