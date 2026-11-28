import AxiomatizedMilliken.FullSchedule

/-!
# Erasing one constrained coordinate and restoring its zero padding

For preliminary stabilization we need not change the dimension of
the forest or reindex a product of cones. Erase the spectator from
the constrained subset and keep its actual tree. A section colour
ignores that row. After applying the lower-dimensional dense theorem,
replace the spectator's strong subtree by the literal-zero thinning
at the very same selected levels.

This is equivalent to omitting the spectator in the manuscript;
the fixed-index formulation makes the counting and the graft easier.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace System
variable {d : ℕ} (S : System d) (star : Fin d)

def eraseConstraint : System d where
  forest := S.forest
  profiled := S.profiled.erase star
  rule := S.rule

def withoutRow {n : ℕ} (X : Set (S.forest.Node n)) : Set (S.forest.Node n) :=
  {x | x ∈ X ∧ x.1 ≠ star}

theorem erase_card (hs : star ∈ S.profiled) :
    (S.eraseConstraint star).profiled.card + 1 = S.profiled.card :=
  Finset.card_erase_add_one hs

theorem erase_ignored (n : ℕ) (x : S.forest.Node (n + 1)) :
    x ∈ (S.eraseConstraint star).ignored n ↔
      x.1 = star ∨ x ∈ S.ignored n := by
  change (x.1 ∉ S.profiled.erase star ∨
    (∃ y : AtLevel (S.forest.tree x.1) n,
      (S.forest.zeroStep x.1 y).val = x.2.val)) ↔
    x.1 = star ∨ (x.1 ∉ S.profiled ∨
    (∃ y : AtLevel (S.forest.tree x.1) n,
      (S.forest.zeroStep x.1 y).val = x.2.val))
  classical
  simp only [Finset.mem_erase, not_and_or, not_not, or_assoc]

theorem erase_step_iff (n : ℕ) (X : Set (S.forest.Node (n + 1))) :
    (S.eraseConstraint star).BoringStep n X ↔
      S.BoringStep n (S.withoutRow star X) := by
  change X \ (S.eraseConstraint star).ignored n ∈ (S.rule n).allowed ↔
    S.withoutRow star X \ S.ignored n ∈ (S.rule n).allowed
  have he : X \ (S.eraseConstraint star).ignored n =
      S.withoutRow star X \ S.ignored n := by
    ext x
    change (x ∈ X ∧ x ∉ (S.eraseConstraint star).ignored n) ↔
      (x ∈ X ∧ x.1 ≠ star) ∧ x ∉ S.ignored n
    rw [S.erase_ignored star n]
    tauto
  rw [he]

theorem ancestor_withoutRow {n h : ℕ} (hn : n ≤ h)
    (X : Set (S.forest.Node h)) :
    S.forest.ancestor hn '' S.withoutRow star X =
      S.withoutRow star (S.forest.ancestor hn '' X) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, hx.2⟩
  · rintro ⟨⟨x, hx, rfl⟩, hstar⟩
    exact ⟨x, ⟨hx, hstar⟩, rfl⟩

theorem erase_interval_iff {n h : ℕ} (X : Set (S.forest.Node h)) :
    (S.eraseConstraint star).BoringInterval n X ↔
      S.BoringInterval n (S.withoutRow star X) := by
  constructor
  · intro hb t ht hn
    rw [S.ancestor_withoutRow star (Nat.succ_le_of_lt ht) X]
    exact (S.erase_step_iff star t _).mp (hb t ht hn)
  · intro hb t ht hn
    apply (S.erase_step_iff star t _).mpr
    change S.BoringStep t (S.withoutRow star (S.forest.ancestor (Nat.succ_le_of_lt ht) '' X))
    exact (congrArg (S.BoringStep t)
      (S.ancestor_withoutRow star (Nat.succ_le_of_lt ht) X)).mp (hb t ht hn)

/-- If all spectator paths in the interval take ignored endpoints,
erasing the spectator does not weaken the interval condition. -/
theorem restore_interval {n h : ℕ} (X : Set (S.forest.Node h))
    (hb : (S.eraseConstraint star).BoringInterval n X)
    (hz : ∀ (t : ℕ) (ht : t < h), n ≤ t →
      ∀ x ∈ X, x.1 = star →
        S.forest.ancestor (Nat.succ_le_of_lt ht) x ∈ S.ignored t) :
    S.BoringInterval n X := by
  have he := (S.erase_interval_iff star X).mp hb
  intro t ht hn
  apply (S.rule t).downward _ (he t ht hn)
  rintro z ⟨⟨x, hx, rfl⟩, hzi⟩
  by_cases hstar : x.1 = star
  · exact (hzi (hz t ht hn x hx hstar)).elim
  · exact ⟨⟨x, ⟨hx, hstar⟩, rfl⟩, hzi⟩

def rootAt (i : Fin d) : AtLevel (S.forest.tree i) 0 :=
  ⟨⊥, (S.forest.tree i).level_root⟩

/-- Literal-zero padding between any prescribed selected levels. -/
def zeroSchedule (a : ℕ → ℕ) (ha : StrictMono a) : S.FullSchedule where
  levels := a
  strict := ha
  root := fun i => S.forest.zeroTo i (Nat.zero_le (a 0)) (S.rootAt i)
  root_boring := by
    intro t ht hn
    apply (S.rule t).boring_of_subset_ignored
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact S.zeroTo_ancestor_ignored i (Nat.zero_le (a 0)) hn ht (S.rootAt i)
  lift k := S.zeroLift (Nat.succ_le_of_lt (ha (Nat.lt_succ_self k))) (fun _ => Set.univ)

/-- Literal zero padding for a specified row, including the root
interval. This is stronger than merely being a safe strong subtree. -/
def ZeroPadded (R : S.SafeStrong) : Prop :=
  (∀ x : AtLevel (S.forest.tree star) (R.levels 0),
    x.val ∈ (R.strong star).carrier →
    x = S.forest.zeroTo star (Nat.zero_le _) (S.rootAt star)) ∧
  ∀ k (x : AtLevel (S.forest.tree star) (R.levels (k + 1))),
    x.val ∈ (R.strong star).carrier →
      x = S.forest.zeroTo star (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self k)))
        (AtLevel.ancestor (S.forest.tree star)
          (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self k))) x)

theorem zeroSchedule_padded (a : ℕ → ℕ) (ha : StrictMono a) :
    S.ZeroPadded star (S.zeroSchedule a ha).safeStrong := by
  let A := S.zeroSchedule a ha
  constructor
  · intro x hx
    have hm : (⟨star, x⟩ : S.forest.Node (a 0)) ∈
        S.selectedNodes A.strong (a 0) := hx
    have hh := A.root_frontier
    change S.selectedNodes A.strong (a 0) =
      S.forest.tupleSet A.root at hh
    rw [hh] at hm
    obtain ⟨i, hi⟩ := hm
    have he : i = star := congrArg Sigma.fst hi
    subst i
    exact (eq_of_heq (Sigma.mk.inj hi).2).symm
  · intro k x hx
    obtain ⟨u, hu⟩ := A.next_frontier_rep star k x hx
    let h : a k + 1 ≤ a (k + 1) := Nat.succ_le_of_lt (ha (Nat.lt_succ_self k))
    have hu' : S.forest.zeroTo star h u = x := hu
    have he : AtLevel.ancestor (S.forest.tree star) h x = u :=
      AtLevel.ancestor_eq_of_le _ h _ _ (by
        rw [← hu']
        exact S.forest.zeroTo_le star h u)
    change x = S.forest.zeroTo star h (AtLevel.ancestor (S.forest.tree star) h x)
    rw [he]
    exact hu'.symm

/-- The selected zero-padded endpoints are ignored at all skipped
steps, including the root interval. -/
theorem padded_root_ignored {R : S.SafeStrong} (hp : S.ZeroPadded star R)
    (t : ℕ) (ht : t < R.levels 0)
    (x : AtLevel (S.forest.tree star) (R.levels 0))
    (hx : x.val ∈ (R.strong star).carrier) :
    S.forest.ancestor (Nat.succ_le_of_lt ht) ⟨star, x⟩ ∈ S.ignored t := by
  rw [hp.1 x hx]
  exact S.zeroTo_ancestor_ignored star (Nat.zero_le _) (Nat.zero_le t) ht (S.rootAt star)

theorem padded_gap_ignored {R : S.SafeStrong} (hp : S.ZeroPadded star R)
    (k t : ℕ) (ht : t < R.levels (k + 1)) (hn : R.levels k + 1 ≤ t)
    (x : AtLevel (S.forest.tree star) (R.levels (k + 1)))
    (hx : x.val ∈ (R.strong star).carrier) :
    S.forest.ancestor (Nat.succ_le_of_lt ht) ⟨star, x⟩ ∈ S.ignored t := by
  have he := hp.2 k x hx
  have hz := S.zeroTo_ancestor_ignored star
    (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self k))) hn ht
    (AtLevel.ancestor (S.forest.tree star)
      (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self k))) x)
  exact (congrArg (fun y : AtLevel (S.forest.tree star) (R.levels (k + 1)) =>
    S.forest.ancestor (Nat.succ_le_of_lt ht) ⟨star, y⟩) he).symm ▸ hz

variable (R : (S.eraseConstraint star).SafeStrong)

def zeroFamily : S.SafeStrong := (S.zeroSchedule R.levels R.strict).safeStrong

def restoredRows (i : Fin d) : StrongSubtree (S.forest.tree i) :=
  if i = star then (S.zeroFamily star R).strong i else R.strong i

theorem restoredRows_star :
    S.restoredRows star R star = (S.zeroFamily star R).strong star := by
  simp [restoredRows]

theorem restoredRows_other (i : Fin d) (hi : i ≠ star) :
    S.restoredRows star R i = R.strong i := by
  unfold restoredRows
  exact if_neg hi

theorem restoredRows_levels (i : Fin d) :
    (S.restoredRows star R i).levels = R.levels := by
  by_cases hi : i = star
  · subst i
    rw [S.restoredRows_star star R]
    exact (S.zeroFamily star R).synchronized star
  · rw [S.restoredRows_other star R i hi]
    exact R.synchronized i

theorem restored_frontier_withoutRow (k : ℕ) :
    S.withoutRow star (S.selectedNodes (S.restoredRows star R) (R.levels k)) =
      S.withoutRow star ((S.eraseConstraint star).selectedNodes R.strong (R.levels k)) := by
  ext x
  rcases x with ⟨i, x⟩
  change (x.val ∈ (S.restoredRows star R i).carrier ∧ i ≠ star) ↔
    (x.val ∈ (R.strong i).carrier ∧ i ≠ star)
  by_cases hi : i = star
  · simp [hi]
  · rw [S.restoredRows_other star R i hi]
    rfl

/-- Restore the erased constraint without changing the selected
levels or any non-spectator component. -/
def restore : S.SafeStrong where
  levels := R.levels
  strict := R.strict
  strong := S.restoredRows star R
  synchronized := S.restoredRows_levels star R
  root_boring := by
    apply S.restore_interval star
    · apply (S.erase_interval_iff star _).mpr
      rw [S.restored_frontier_withoutRow star R 0]
      exact (S.erase_interval_iff star _).mp R.root_boring
    · rintro t ht hn ⟨i, x⟩ hx hi
      change i = star at hi
      subst i
      have hm : x.val ∈ ((S.zeroFamily star R).strong star).carrier := by
        change x.val ∈ (S.restoredRows star R star).carrier at hx
        rw [S.restoredRows_star star R] at hx
        exact hx
      exact S.padded_root_ignored star (S.zeroSchedule_padded star R.levels R.strict)
        t ht x hm
  gaps_boring k := by
    apply S.restore_interval star
    · apply (S.erase_interval_iff star _).mpr
      rw [S.restored_frontier_withoutRow star R (k + 1)]
      exact (S.erase_interval_iff star _).mp (R.gaps_boring k)
    · rintro t ht hn ⟨i, x⟩ hx hi
      change i = star at hi
      subst i
      have hm : x.val ∈ ((S.zeroFamily star R).strong star).carrier := by
        change x.val ∈ (S.restoredRows star R star).carrier at hx
        rw [S.restoredRows_star star R] at hx
        exact hx
      exact S.padded_gap_ignored star (S.zeroSchedule_padded star R.levels R.strict)
        k t ht hn x hm

theorem restore_padded : S.ZeroPadded star (S.restore star R) := by
  have h := S.zeroSchedule_padded star R.levels R.strict
  constructor
  · intro x hx
    apply h.1 x
    change x.val ∈ (S.restoredRows star R star).carrier at hx
    rw [S.restoredRows_star star R] at hx
    exact hx
  · intro k x hx
    apply h.2 k x
    change x.val ∈ (S.restoredRows star R star).carrier at hx
    rw [S.restoredRows_star star R] at hx
    exact hx

theorem restore_other (i : Fin d) (hi : i ≠ star) :
    (S.restore star R).strong i = R.strong i :=
  S.restoredRows_other star R i hi

end System
end
end AxiomatizedMilliken
