import AxiomatizedMilliken.Interval

/-!
# Zero paths and composition of safe lifts

Zero paths give a safe lift of the entire demand family to any later
complete level. Composition uses interval splitting and heredity.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree

namespace Forest
variable {d : ℕ} (F : Forest d)

def iterZero (i : Fin d) (x : F.tree i) : ℕ → F.tree i
  | 0 => x
  | k + 1 => F.zero i (iterZero i x k)

@[simp] theorem iterZero_zero (i : Fin d) (x : F.tree i) :
    F.iterZero i x 0 = x := rfl

@[simp] theorem iterZero_succ (i : Fin d) (x : F.tree i) (k : ℕ) :
    F.iterZero i x (k + 1) = F.zero i (F.iterZero i x k) := rfl

theorem iterZero_level (i : Fin d) (x : F.tree i) (k : ℕ) :
    (F.tree i).level (F.iterZero i x k) = (F.tree i).level x + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterZero_succ, (F.tree i).level_covBy (F.zero_child i _), ih]
    omega

theorem iterZero_le_iterZero (i : Fin d) (x : F.tree i)
    {a b : ℕ} (hab : a ≤ b) :
    F.iterZero i x a ≤ F.iterZero i x b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
    exact ih.trans (F.zero_child i (F.iterZero i x b)).le

def zeroTo (i : Fin d) {n h : ℕ} (hn : n ≤ h)
    (x : AtLevel (F.tree i) n) : AtLevel (F.tree i) h :=
  ⟨F.iterZero i x.val (h - n), by
    rw [F.iterZero_level, x.property]
    omega⟩

theorem zeroTo_le (i : Fin d) {n h : ℕ} (hn : n ≤ h)
    (x : AtLevel (F.tree i) n) : x.val ≤ (F.zeroTo i hn x).val := by
  change x.val ≤ F.iterZero i x.val (h - n)
  simpa only [iterZero_zero] using
    F.iterZero_le_iterZero i x.val (Nat.zero_le (h - n))

theorem zeroTo_ancestor (i : Fin d) {n m h : ℕ}
    (hnm : n ≤ m) (hmh : m ≤ h) (x : AtLevel (F.tree i) n) :
    AtLevel.ancestor (F.tree i) hmh (F.zeroTo i (hnm.trans hmh) x) =
      F.zeroTo i hnm x := by
  apply AtLevel.ancestor_eq_of_le
  change F.iterZero i x.val (m - n) ≤ F.iterZero i x.val (h - n)
  apply F.iterZero_le_iterZero
  omega

theorem zeroTo_succ (i : Fin d) {n t : ℕ} (hnt : n ≤ t)
    (x : AtLevel (F.tree i) n) :
    F.zeroTo i (Nat.le_succ_of_le hnt) x = F.zeroStep i (F.zeroTo i hnt x) := by
  apply Subtype.ext
  change F.iterZero i x.val (t + 1 - n) = F.zero i (F.iterZero i x.val (t - n))
  have heq : t + 1 - n = (t - n) + 1 := by omega
  rw [heq, iterZero_succ]

end Forest

namespace System
variable {d : ℕ} (S : System d)

theorem zeroTo_ancestor_ignored (i : Fin d) {n h t : ℕ}
    (hn : n ≤ h) (hnt : n ≤ t) (ht : t < h)
    (x : AtLevel (S.forest.tree i) n) :
    S.forest.ancestor (Nat.succ_le_of_lt ht) ⟨i, S.forest.zeroTo i hn x⟩
      ∈ S.ignored t := by
  change (⟨i, AtLevel.ancestor (S.forest.tree i) (Nat.succ_le_of_lt ht)
    (S.forest.zeroTo i hn x)⟩ : S.forest.Node (t + 1)) ∈ S.ignored t
  rw [S.forest.zeroTo_ancestor i (Nat.le_succ_of_le hnt) (Nat.succ_le_of_lt ht),
    S.forest.zeroTo_succ i hnt x]
  exact S.zeroStep_ignored i (S.forest.zeroTo i hnt x)

/-- Uniform zero extension is safe for the whole demand family. -/
noncomputable def zeroLift {n H : ℕ} (hn : n ≤ H) (X : S.Demands n) :
    S.Lift X H where
  map i x := S.forest.zeroTo i hn x.val
  extends_node i x := S.forest.zeroTo_le i hn x.val
  boring := by
    intro t ht hnt
    apply (S.rule t).boring_of_subset_ignored
    rintro z ⟨a, ha, rfl⟩
    rcases ha with ⟨p, rfl⟩
    rcases p with ⟨i, x⟩
    exact S.zeroTo_ancestor_ignored i hn hnt ht x.val

namespace Lift
variable {S : System d} {n m H : ℕ} {X : S.Demands n}

def restrict (L : S.Lift X H) (X' : S.Demands n)
    (hsub : ∀ i, X' i ⊆ X i) : S.Lift X' H where
  map i x := L.map i ⟨x.val, hsub i x.property⟩
  extends_node i x := L.extends_node i ⟨x.val, hsub i x.property⟩
  boring := by
    apply S.interval_mono _ L.boring
    rintro z ⟨⟨i, x⟩, rfl⟩
    exact ⟨⟨i, ⟨x.val, hsub i x.property⟩⟩, rfl⟩

/-- Compose safe lifts without dropping any joint-frontier constraints. -/
noncomputable def comp (L : S.Lift X m) {Y : S.Demands m}
    (M : S.Lift Y H) (hnm : n ≤ m) (hmH : m ≤ H)
    (hmem : ∀ i x, L.map i x ∈ Y i) : S.Lift X H where
  map i x := M.map i ⟨L.map i x, hmem i x⟩
  extends_node i x :=
    (L.extends_node i x).trans (M.extends_node i ⟨L.map i x, hmem i x⟩)
  boring := by
    apply (S.interval_split hnm hmH _).2
    constructor
    · apply S.interval_mono _ L.boring
      rintro z ⟨a, ha, rfl⟩
      rcases ha with ⟨p, rfl⟩
      rcases p with ⟨i, x⟩
      refine ⟨⟨i, x⟩, ?_⟩
      change (⟨i, L.map i x⟩ : S.forest.Node m) =
        ⟨i, AtLevel.ancestor (S.forest.tree i) hmH
          (M.map i ⟨L.map i x, hmem i x⟩)⟩
      rw [AtLevel.ancestor_eq_of_le _ hmH _ _ (M.extends_node i _)]
    · apply S.interval_mono _ M.boring
      rintro z ⟨⟨i, x⟩, rfl⟩
      exact ⟨⟨i, ⟨L.map i x, hmem i x⟩⟩, rfl⟩

end Lift
end System
end AxiomatizedMilliken
