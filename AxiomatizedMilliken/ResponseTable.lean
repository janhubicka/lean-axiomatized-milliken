import AxiomatizedMilliken.ZeroPath

/-!
# Finite response tables, without a uniform branching bound

At level n, a response table specifies a response at level n to every
controller node at level n, coherently on all earlier ancestors.
Prunedness makes this equivalent to a level- and order-preserving map
on the complete controller history through level n.

This finite-level presentation avoids storing the same response at
many levels. It is independent of the coloring and boringness rule.
The next step is to package the tower of tables as a genuine
Mathlib-rooted tree and apply the reduced hereditary rule to it.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree

noncomputable section

namespace Forest
variable {d : ℕ} (F : Forest d)

@[simp] theorem zeroTo_self (i : Fin d) {n : ℕ} (x : AtLevel (F.tree i) n) :
    F.zeroTo i (le_refl n) x = x := by
  apply Subtype.ext
  simp [zeroTo]

theorem ancestor_zeroTo (i : Fin d) {m n : ℕ} (hmn : m ≤ n)
    (x : AtLevel (F.tree i) m) :
    AtLevel.ancestor (F.tree i) hmn (F.zeroTo i hmn x) = x :=
  AtLevel.ancestor_eq_of_le _ hmn _ _ (F.zeroTo_le i hmn x)

theorem ancestor_zeroStep (i : Fin d) {n : ℕ}
    (x : AtLevel (F.tree i) n) :
    AtLevel.ancestor (F.tree i) (Nat.le_succ n) (F.zeroStep i x) = x :=
  AtLevel.ancestor_eq_of_le _ (Nat.le_succ n) _ _ (F.zero_child i x.val).le

end Forest

structure ResponseTable {d : ℕ} (F : Forest d) (controller row : Fin d)
    (n : ℕ) where
  value : AtLevel (F.tree controller) n → AtLevel (F.tree row) n
  consistent : ∀ (m : ℕ) (hm : m ≤ n)
    (v w : AtLevel (F.tree controller) n),
    AtLevel.ancestor (F.tree controller) hm v =
      AtLevel.ancestor (F.tree controller) hm w →
    AtLevel.ancestor (F.tree row) hm (value v) =
      AtLevel.ancestor (F.tree row) hm (value w)

namespace ResponseTable
variable {d : ℕ} {F : Forest d} {controller row : Fin d} {n : ℕ}

@[ext] theorem ext_value {f g : ResponseTable F controller row n}
    (h : f.value = g.value) : f = g := by
  cases f
  cases g
  cases h
  rfl

instance finite : Finite (ResponseTable F controller row n) :=
  Finite.of_injective (fun f : ResponseTable F controller row n => f.value)
    (fun _ _ h => ext_value h)

/-- All responses at level zero are the unique ambient root. -/
def root (F : Forest d) (controller row : Fin d) : ResponseTable F controller row 0 where
  value := fun _ => ⟨⊥, (F.tree row).level_root⟩
  consistent := by
    intro m hm v w h
    rfl

theorem root_unique (f : ResponseTable F controller row 0) :
    f = root F controller row := by
  apply ext_value
  funext v
  apply Subtype.ext
  exact ((F.tree row).eq_of_le_of_level_eq bot_le
    ((F.tree row).level_root.trans (f.value v).property.symm)).symm

variable (f : ResponseTable F controller row n)

/-- The response to an earlier controller node is independent of the
chosen continuation. We choose its distinguished zero continuation. -/
def evalAt {m : ℕ} (hm : m ≤ n) (v : AtLevel (F.tree controller) m) :
    AtLevel (F.tree row) m :=
  AtLevel.ancestor (F.tree row) hm (f.value (F.zeroTo controller hm v))

theorem evalAt_ancestor {m : ℕ} (hm : m ≤ n)
    (v : AtLevel (F.tree controller) n) :
    f.evalAt hm (AtLevel.ancestor (F.tree controller) hm v) =
      AtLevel.ancestor (F.tree row) hm (f.value v) := by
  unfold evalAt
  apply f.consistent
  exact F.ancestor_zeroTo controller hm
    (AtLevel.ancestor (F.tree controller) hm v)

@[simp] theorem evalAt_self (v : AtLevel (F.tree controller) n) :
    f.evalAt (le_refl n) v = f.value v := by
  simp [evalAt]

def truncate {m : ℕ} (hm : m ≤ n) : ResponseTable F controller row m where
  value := f.evalAt hm
  consistent := by
    intro l hl v w h
    unfold evalAt
    rw [AtLevel.ancestor_comp, AtLevel.ancestor_comp]
    apply f.consistent
    calc
      AtLevel.ancestor (F.tree controller) (hl.trans hm) (F.zeroTo controller hm v) =
          AtLevel.ancestor (F.tree controller) hl v := by
        rw [← AtLevel.ancestor_comp (F.tree controller) hl hm,
          F.ancestor_zeroTo controller hm v]
      _ = AtLevel.ancestor (F.tree controller) hl w := h
      _ = AtLevel.ancestor (F.tree controller) (hl.trans hm) (F.zeroTo controller hm w) := by
        rw [← AtLevel.ancestor_comp (F.tree controller) hl hm,
          F.ancestor_zeroTo controller hm w]

theorem truncate_value_ancestor {m : ℕ} (hm : m ≤ n)
    (v : AtLevel (F.tree controller) n) :
    (f.truncate hm).value (AtLevel.ancestor (F.tree controller) hm v) =
      AtLevel.ancestor (F.tree row) hm (f.value v) :=
  f.evalAt_ancestor hm v

@[simp] theorem truncate_self : f.truncate (le_refl n) = f := by
  apply ext_value
  funext v
  exact f.evalAt_self v

theorem truncate_comp {l m : ℕ} (hl : l ≤ m) (hm : m ≤ n) :
    (f.truncate hm).truncate hl = f.truncate (hl.trans hm) := by
  apply ext_value
  funext u
  let v := F.zeroTo controller (hl.trans hm) u
  have hv : AtLevel.ancestor (F.tree controller) (hl.trans hm) v = u :=
    F.ancestor_zeroTo controller (hl.trans hm) u
  have hu : AtLevel.ancestor (F.tree controller) hl
      (AtLevel.ancestor (F.tree controller) hm v) = u := by
    rw [AtLevel.ancestor_comp, hv]
  calc
    ((f.truncate hm).truncate hl).value u =
        ((f.truncate hm).truncate hl).value
          (AtLevel.ancestor (F.tree controller) hl
            (AtLevel.ancestor (F.tree controller) hm v)) := by rw [hu]
    _ = AtLevel.ancestor (F.tree row) hl
          ((f.truncate hm).value (AtLevel.ancestor (F.tree controller) hm v)) :=
      (f.truncate hm).truncate_value_ancestor hl _
    _ = AtLevel.ancestor (F.tree row) (hl.trans hm) (f.value v) := by
      rw [f.truncate_value_ancestor, AtLevel.ancestor_comp]
    _ = (f.truncate (hl.trans hm)).value u := by
      rw [← f.truncate_value_ancestor (hl.trans hm) v, hv]

/-- A next table amounts exactly to one child choice for each controller
node on the next complete level, above the old response to its parent. -/
def extendWith
    (next : AtLevel (F.tree controller) (n + 1) → AtLevel (F.tree row) (n + 1))
    (hn : ∀ v, AtLevel.ancestor (F.tree row) (Nat.le_succ n) (next v) =
      f.value (AtLevel.ancestor (F.tree controller) (Nat.le_succ n) v)) :
    ResponseTable F controller row (n + 1) where
  value := next
  consistent := by
    intro m hm v w hvw
    by_cases hmn : m ≤ n
    · have hp : AtLevel.ancestor (F.tree controller) hmn
          (AtLevel.ancestor (F.tree controller) (Nat.le_succ n) v) =
        AtLevel.ancestor (F.tree controller) hmn
          (AtLevel.ancestor (F.tree controller) (Nat.le_succ n) w) := by
        simpa only [AtLevel.ancestor_comp] using hvw
      have h := f.consistent m hmn _ _ hp
      calc
        AtLevel.ancestor (F.tree row) hm (next v) =
            AtLevel.ancestor (F.tree row) hmn
              (f.value (AtLevel.ancestor (F.tree controller) (Nat.le_succ n) v)) := by
          rw [← hn v, AtLevel.ancestor_comp]
        _ = AtLevel.ancestor (F.tree row) hmn
              (f.value (AtLevel.ancestor (F.tree controller) (Nat.le_succ n) w)) := h
        _ = AtLevel.ancestor (F.tree row) hm (next w) := by
          rw [← hn w, AtLevel.ancestor_comp]
    · have he : m = n + 1 := by omega
      subst m
      have he' : v = w := by simpa only [AtLevel.ancestor_self] using hvw
      subst w
      rfl

theorem truncate_extendWith
    (next : AtLevel (F.tree controller) (n + 1) → AtLevel (F.tree row) (n + 1))
    (hn : ∀ v, AtLevel.ancestor (F.tree row) (Nat.le_succ n) (next v) =
      f.value (AtLevel.ancestor (F.tree controller) (Nat.le_succ n) v)) :
    (f.extendWith next hn).truncate (Nat.le_succ n) = f := by
  apply ext_value
  funext v
  change AtLevel.ancestor (F.tree row) (Nat.le_succ n)
    (next (F.zeroTo controller (Nat.le_succ n) v)) = f.value v
  rw [hn, F.ancestor_zeroTo]

/-- Every controller branch receives the zero successor of its
previous response. This is the distinguished child of a table. -/
def zeroExtend : ResponseTable F controller row (n + 1) :=
  f.extendWith
    (fun v => F.zeroStep row
      (f.value (AtLevel.ancestor (F.tree controller) (Nat.le_succ n) v)))
    (fun v => F.ancestor_zeroStep row _)

@[simp] theorem truncate_zeroExtend :
    f.zeroExtend.truncate (Nat.le_succ n) = f := by
  unfold zeroExtend
  exact f.truncate_extendWith _ _

@[simp] theorem zeroExtend_value (v : AtLevel (F.tree controller) (n + 1)) :
    f.zeroExtend.value v =
      F.zeroStep row (f.value (AtLevel.ancestor (F.tree controller) (Nat.le_succ n) v)) :=
  rfl

/-- Realize one prescribed child response on the chosen controller path;
all other controller nodes receive zero extensions. -/
def extendAt (v : AtLevel (F.tree controller) (n + 1))
    (x : AtLevel (F.tree row) (n + 1))
    (hx : AtLevel.ancestor (F.tree row) (Nat.le_succ n) x =
      f.value (AtLevel.ancestor (F.tree controller) (Nat.le_succ n) v)) :
    ResponseTable F controller row (n + 1) := by
  classical
  let next := fun w : AtLevel (F.tree controller) (n + 1) =>
    if w = v then x else f.zeroExtend.value w
  refine f.extendWith next ?_
  intro w
  by_cases hw : w = v
  · subst w
    simpa only [next, if_pos rfl] using hx
  · simpa only [next, if_neg hw, zeroExtend_value, F.ancestor_zeroStep]

@[simp] theorem extendAt_value (v : AtLevel (F.tree controller) (n + 1))
    (x : AtLevel (F.tree row) (n + 1)) (hx) :
    (f.extendAt v x hx).value v = x := by
  classical
  simp [extendAt, extendWith]

theorem extendAt_off_path (v w : AtLevel (F.tree controller) (n + 1))
    (x : AtLevel (F.tree row) (n + 1)) (hx) (hw : w ≠ v) :
    (f.extendAt v x hx).value w = f.zeroExtend.value w := by
  classical
  simp [extendAt, extendWith, hw]

@[simp] theorem truncate_extendAt (v : AtLevel (F.tree controller) (n + 1))
    (x : AtLevel (F.tree row) (n + 1)) (hx) :
    (f.extendAt v x hx).truncate (Nat.le_succ n) = f := by
  unfold extendAt
  exact f.truncate_extendWith _ _

/-- A prescribed longer response path always extends a given table.
The construction at each new level is the preceding one-active-path
extension; all other child responses are zero. -/
theorem exists_extension_eval {h : ℕ} (hnh : n ≤ h)
    (v : AtLevel (F.tree controller) h) (x : AtLevel (F.tree row) h)
    (hx : AtLevel.ancestor (F.tree row) hnh x =
      f.value (AtLevel.ancestor (F.tree controller) hnh v)) :
    ∃ g : ResponseTable F controller row h, g.truncate hnh = f ∧ g.value v = x := by
  induction h, hnh using Nat.le_induction with
  | base =>
      refine ⟨f, f.truncate_self, ?_⟩
      simpa only [AtLevel.ancestor_self] using hx.symm
  | succ h hnh ih =>
      let vp := AtLevel.ancestor (F.tree controller) (Nat.le_succ h) v
      let xp := AtLevel.ancestor (F.tree row) (Nat.le_succ h) x
      have hp : AtLevel.ancestor (F.tree row) hnh xp =
          f.value (AtLevel.ancestor (F.tree controller) hnh vp) := by
        dsimp [xp, vp]
        simpa only [AtLevel.ancestor_comp] using hx
      obtain ⟨g, hg, hgx⟩ := ih vp xp hp
      let G := g.extendAt v x hgx.symm
      refine ⟨G, ?_, g.extendAt_value v x hgx.symm⟩
      calc
        G.truncate (Nat.le_succ_of_le hnh) =
            (G.truncate (Nat.le_succ h)).truncate hnh :=
          (G.truncate_comp hnh (Nat.le_succ h)).symm
        _ = g.truncate hnh := by rw [show G.truncate (Nat.le_succ h) = g from
          g.truncate_extendAt v x hgx.symm]
        _ = f := hg


/-- A prescribed-path table, with the crucial off-path zero rule at
EVERY intervening level. Merely obtaining the final evaluation is
not enough to verify legality at other controller histories. -/
theorem exists_prescribed_path {h : ℕ} (hnh : n ≤ h)
    (v : AtLevel (F.tree controller) h) (x : AtLevel (F.tree row) h)
    (hx : AtLevel.ancestor (F.tree row) hnh x =
      f.value (AtLevel.ancestor (F.tree controller) hnh v)) :
    ∃ g : ResponseTable F controller row h,
      g.truncate hnh = f ∧ g.value v = x ∧
      ∀ t (hnt : n ≤ t) (hth : t < h)
        (w : AtLevel (F.tree controller) (t + 1)),
        w ≠ AtLevel.ancestor (F.tree controller) (Nat.succ_le_of_lt hth) v →
          (g.truncate (Nat.succ_le_of_lt hth)).value w =
            F.zeroStep row ((g.truncate hth.le).value
              (AtLevel.ancestor (F.tree controller) (Nat.le_succ t) w)) := by
  induction h, hnh using Nat.le_induction with
  | base =>
      refine ⟨f, f.truncate_self, ?_, ?_⟩
      · simpa only [AtLevel.ancestor_self] using hx.symm
      · intro t hnt hth
        omega
  | succ h hnh ih =>
      let vp := AtLevel.ancestor (F.tree controller) (Nat.le_succ h) v
      let xp := AtLevel.ancestor (F.tree row) (Nat.le_succ h) x
      have hp : AtLevel.ancestor (F.tree row) hnh xp =
          f.value (AtLevel.ancestor (F.tree controller) hnh vp) := by
        dsimp [xp, vp]
        simpa only [AtLevel.ancestor_comp] using hx
      obtain ⟨g, hg, hgx, hoff⟩ := ih vp xp hp
      let G := g.extendAt v x hgx.symm
      have hG : G.truncate (Nat.le_succ h) = g :=
        g.truncate_extendAt v x hgx.symm
      have hprefix {k : ℕ} (hk : k ≤ h) :
          G.truncate (hk.trans (Nat.le_succ h)) = g.truncate hk := by
        calc
          G.truncate (hk.trans (Nat.le_succ h)) =
              (G.truncate (Nat.le_succ h)).truncate hk :=
            (G.truncate_comp hk (Nat.le_succ h)).symm
          _ = g.truncate hk := congrArg (fun b : ResponseTable F controller row h =>
            b.truncate hk) hG
      refine ⟨G, (hprefix hnh).trans hg, g.extendAt_value v x hgx.symm, ?_⟩
      intro t hnt hth w hw
      by_cases ht : t < h
      · have hw' : w ≠ AtLevel.ancestor (F.tree controller)
            (Nat.succ_le_of_lt ht) vp := by
          intro he
          apply hw
          dsimp [vp] at he
          simpa only [AtLevel.ancestor_comp] using he
        have ha := hprefix (Nat.succ_le_of_lt ht)
        have hb := hprefix ht.le
        rw [ha, hb]
        exact hoff t hnt ht w hw'
      · have he : t = h := by omega
        subst t
        have hw' : w ≠ v := by
          simpa only [AtLevel.ancestor_self] using hw
        rw [G.truncate_self, hG]
        exact (g.extendAt_off_path v w x hgx.symm hw').trans
          (g.zeroExtend_value w)

/-- A prescribed-path witness also gives the intended response at
every prefix of the chosen controller path, by table coherence. -/
theorem prescribed_prefix {h m : ℕ}
    (g : ResponseTable F controller row h) (hm : m ≤ h)
    (v : AtLevel (F.tree controller) h) (x : AtLevel (F.tree row) h)
    (hx : g.value v = x) :
    (g.truncate hm).value (AtLevel.ancestor (F.tree controller) hm v) =
      AtLevel.ancestor (F.tree row) hm x :=
  (g.truncate_value_ancestor hm v).trans (congrArg
    (AtLevel.ancestor (F.tree row) hm) hx)

end ResponseTable
end
end AxiomatizedMilliken
