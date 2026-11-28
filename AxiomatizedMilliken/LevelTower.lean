import AxiomatizedMilliken.Tree

/-!
# Finite-level rooted trees

A tower of finite levels with coherent truncations and a chosen next
child determines a Mathlib rooted tree. This is a common geometric
constructor for admissible spectator nodes, response tables, and
intrinsic strong refinements. No uniform branching bound is imposed.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree

noncomputable section

structure LevelTower where
  Level : ℕ → Type
  finite : ∀ n, Finite (Level n)
  root : Level 0
  root_unique : ∀ x : Level 0, x = root
  truncate : {m n : ℕ} → m ≤ n → Level n → Level m
  truncate_self : ∀ {n : ℕ} (x : Level n), truncate (le_refl n) x = x
  truncate_comp : ∀ {l m n : ℕ} (hl : l ≤ m) (hm : m ≤ n) (x : Level n),
    truncate hl (truncate hm x) = truncate (hl.trans hm) x
  zero : {n : ℕ} → Level n → Level (n + 1)
  truncate_zero : ∀ {n : ℕ} (x : Level n), truncate (Nat.le_succ n) (zero x) = x

namespace LevelTower

variable (L : LevelTower)

/-- A separate structure avoids the disjoint-fibre order on Sigma. -/
structure Node where
  rank : ℕ
  data : L.Level rank

def ancestor (x : L.Node) {m : ℕ} (h : m ≤ x.rank) : L.Node :=
  ⟨m, L.truncate h x.data⟩

def AncestorRel (x y : L.Node) : Prop :=
  ∃ h : x.rank ≤ y.rank, L.truncate h y.data = x.data

instance : PartialOrder L.Node where
  le := L.AncestorRel
  le_refl x := ⟨le_rfl, L.truncate_self x.data⟩
  le_trans x y z hxy hyz := by
    obtain ⟨hxy, hexy⟩ := hxy
    obtain ⟨hyz, heyz⟩ := hyz
    refine ⟨hxy.trans hyz, ?_⟩
    rw [← L.truncate_comp hxy hyz, heyz, hexy]
  le_antisymm x y hxy hyx := by
    obtain ⟨hxy, hexy⟩ := hxy
    obtain ⟨hyx, _⟩ := hyx
    rcases x with ⟨m, x⟩
    rcases y with ⟨n, y⟩
    have he : m = n := le_antisymm hxy hyx
    subst n
    have hdata : y = x := (L.truncate_self y).symm.trans hexy
    subst y
    rfl

theorem le_def (x y : L.Node) :
    x ≤ y ↔ ∃ h : x.rank ≤ y.rank, L.truncate h y.data = x.data := Iff.rfl

theorem rank_mono {x y : L.Node} (h : x ≤ y) : x.rank ≤ y.rank :=
  ((L.le_def x y).mp h).choose

theorem eq_of_le_rank_eq {x y : L.Node} (h : x ≤ y)
    (hr : x.rank = y.rank) : x = y := by
  obtain ⟨hle, he⟩ := (L.le_def x y).mp h
  rcases x with ⟨m, x⟩
  rcases y with ⟨n, y⟩
  change m = n at hr
  subst n
  have hdata : y = x := (L.truncate_self y).symm.trans he
  subst y
  rfl

theorem rank_lt {x y : L.Node} (h : x < y) : x.rank < y.rank := by
  rcases lt_or_eq_of_le (L.rank_mono h.le) with hl | he
  · exact hl
  · exact (h.ne (L.eq_of_le_rank_eq h.le he)).elim

@[simp] theorem ancestor_rank (x : L.Node) {m : ℕ} (h : m ≤ x.rank) :
    (L.ancestor x h).rank = m := rfl

theorem ancestor_le (x : L.Node) {m : ℕ} (h : m ≤ x.rank) :
    L.ancestor x h ≤ x :=
  (L.le_def _ _).mpr ⟨h, rfl⟩

theorem ancestor_unique {x y : L.Node} (h : x ≤ y)
    {m : ℕ} (hm : m ≤ y.rank) (hr : x.rank = m) :
    x = L.ancestor y hm := by
  obtain ⟨hle, he⟩ := (L.le_def x y).mp h
  rcases x with ⟨k, x⟩
  change k = m at hr
  subst k
  change (Node.mk m x : L.Node) = Node.mk m (L.truncate hm y.data)
  rw [he]

theorem le_ancestor_of_rank_le {x y : L.Node} (h : x ≤ y)
    {m : ℕ} (hm : m ≤ y.rank) (hr : x.rank ≤ m) :
    x ≤ L.ancestor y hm := by
  obtain ⟨hle, he⟩ := (L.le_def x y).mp h
  apply (L.le_def _ _).mpr
  refine ⟨hr, ?_⟩
  change L.truncate hr (L.truncate hm y.data) = x.data
  rw [L.truncate_comp]
  exact he

instance : OrderBot L.Node where
  bot := ⟨0, L.root⟩
  bot_le x := (L.le_def _ _).mpr ⟨Nat.zero_le _, L.root_unique _⟩

@[simp] theorem bot_rank : (⊥ : L.Node).rank = 0 := rfl

theorem eq_bot_of_rank_zero (x : L.Node) (h : x.rank = 0) :
    x = ⊥ :=
  (L.eq_of_le_rank_eq bot_le h.symm).symm

/-- The largest shared ancestor rank is finite, even in an unbounded
degree tower. -/
def CommonRank (x y : L.Node) (k : ℕ) : Prop :=
  ∃ (hx : k ≤ x.rank) (hy : k ≤ y.rank),
    L.ancestor x hx = L.ancestor y hy

theorem commonRank_zero (x y : L.Node) : L.CommonRank x y 0 := by
  refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
  exact (L.eq_bot_of_rank_zero _ rfl).trans (L.eq_bot_of_rank_zero _ rfl).symm

def commonIndex (x y : L.Node) : ℕ := by
  classical
  exact Nat.findGreatest (L.CommonRank x y) (min x.rank y.rank)

theorem commonIndex_le_left (x y : L.Node) : L.commonIndex x y ≤ x.rank := by
  classical
  exact (Nat.findGreatest_le (P := L.CommonRank x y) _).trans (min_le_left _ _)

theorem commonIndex_le_right (x y : L.Node) : L.commonIndex x y ≤ y.rank := by
  classical
  exact (Nat.findGreatest_le (P := L.CommonRank x y) _).trans (min_le_right _ _)

theorem commonIndex_spec (x y : L.Node) : L.CommonRank x y (L.commonIndex x y) := by
  classical
  exact Nat.findGreatest_spec (P := L.CommonRank x y) (Nat.zero_le _)
    (L.commonRank_zero x y)

def meet (x y : L.Node) : L.Node :=
  L.ancestor x (L.commonIndex_le_left x y)

theorem meet_le_left (x y : L.Node) : L.meet x y ≤ x :=
  L.ancestor_le _ _

theorem meet_le_right (x y : L.Node) : L.meet x y ≤ y := by
  obtain ⟨hx, hy, h⟩ := L.commonIndex_spec x y
  change L.ancestor x hx ≤ y
  rw [h]
  exact L.ancestor_le _ _

theorem le_meet (x y z : L.Node) (hzx : z ≤ x) (hzy : z ≤ y) :
    z ≤ L.meet x y := by
  have hx := L.rank_mono hzx
  have hy := L.rank_mono hzy
  have hc : L.CommonRank x y z.rank :=
    ⟨hx, hy, (L.ancestor_unique hzx hx rfl).symm.trans
      (L.ancestor_unique hzy hy rfl)⟩
  have hm : z.rank ≤ L.commonIndex x y := by
    classical
    exact Nat.le_findGreatest (P := L.CommonRank x y) (le_min hx hy) hc
  exact L.le_ancestor_of_rank_le hzx (L.commonIndex_le_left x y) hm

instance : SemilatticeInf L.Node where
  inf := L.meet
  inf_le_left := L.meet_le_left
  inf_le_right := L.meet_le_right
  le_inf := fun _ _ _ => L.le_meet _ _ _

def parent : L.Node → L.Node
  | ⟨0, _⟩ => ⊥
  | ⟨n + 1, x⟩ => ⟨n, L.truncate (Nat.le_succ n) x⟩

theorem parent_rank (x : L.Node) : (L.parent x).rank = x.rank - 1 := by
  rcases x with ⟨n, x⟩
  cases n <;> rfl

theorem parent_le (x : L.Node) : L.parent x ≤ x := by
  rcases x with ⟨n, x⟩
  cases n with
  | zero => exact bot_le
  | succ n => exact L.ancestor_le ⟨n + 1, x⟩ (Nat.le_succ n)

theorem le_parent_of_lt {x y : L.Node} (h : x < y) : x ≤ L.parent y := by
  rcases y with ⟨n, y⟩
  cases n with
  | zero =>
      have hr := L.rank_lt h
      change x.rank < 0 at hr
      omega
  | succ n =>
      have hr := L.rank_lt h
      change x.rank < n + 1 at hr
      exact L.le_ancestor_of_rank_le h.le (Nat.le_succ n) (by omega)

instance : PredOrder L.Node where
  pred := L.parent
  pred_le := L.parent_le
  min_of_le_pred := by
    intro x hx
    have hr := L.rank_mono hx
    change x.rank ≤ (L.parent x).rank at hr
    rw [L.parent_rank] at hr
    have h0 : x.rank = 0 := by omega
    rw [L.eq_bot_of_rank_zero x h0]
    exact isMin_bot
  le_pred_of_lt := by
    intro x y h
    exact L.le_parent_of_lt h

theorem exists_parent_iterate {x y : L.Node} (h : x ≤ y) :
    ∃ k : ℕ, L.parent^[k] y = x := by
  have aux : ∀ n (y : L.Node), y.rank = n →
      ∀ x : L.Node, x ≤ y → ∃ k : ℕ, L.parent^[k] y = x := by
    intro n
    induction n with
    | zero =>
        intro y hy x hxy
        have hr := L.rank_mono hxy
        have he := L.eq_of_le_rank_eq hxy (by omega)
        exact ⟨0, by simpa using he.symm⟩
    | succ n ih =>
        intro y hy x hxy
        by_cases he : x = y
        · subst x
          exact ⟨0, rfl⟩
        · have hx := L.le_parent_of_lt (lt_of_le_of_ne hxy he)
          have hr : (L.parent y).rank = n := by rw [L.parent_rank, hy]; omega
          obtain ⟨k, hk⟩ := ih (L.parent y) hr x hx
          exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  exact aux y.rank y rfl x h

instance : IsPredArchimedean L.Node where
  exists_pred_iterate_of_le := by
    intro x y h
    exact L.exists_parent_iterate h

theorem covBy_iff (x y : L.Node) :
    x ⋖ y ↔ x ≤ y ∧ y.rank = x.rank + 1 := by
  constructor
  · intro h
    have hr := L.rank_lt h.lt
    have hle := L.rank_mono (L.le_parent_of_lt h.lt)
    rw [L.parent_rank] at hle
    refine ⟨h.le, ?_⟩
    by_contra hn
    have hy : y.rank ≠ 0 := by omega
    have hpy : L.parent y < y := by
      apply lt_of_le_of_ne (L.parent_le y)
      intro he
      have hh := congrArg (fun z : L.Node => z.rank) he
      rw [L.parent_rank] at hh
      omega
    have hxp : x < L.parent y := by
      apply lt_of_le_of_ne (L.le_parent_of_lt h.lt)
      intro he
      have hh := congrArg (fun z : L.Node => z.rank) he
      rw [L.parent_rank] at hh
      omega
    exact h.2 hxp hpy
  · rintro ⟨h, hr⟩
    have hlt : x < y := by
      apply lt_of_le_of_ne h
      intro he
      rw [he] at hr
      omega
    refine ⟨hlt, ?_⟩
    intro z hxz hzy
    have ha := L.rank_lt hxz
    have hb := L.rank_lt hzy
    omega

def zeroNode (x : L.Node) : L.Node := ⟨x.rank + 1, L.zero x.data⟩

theorem zeroNode_child (x : L.Node) : x ⋖ L.zeroNode x := by
  apply (L.covBy_iff _ _).mpr
  exact ⟨(L.le_def _ _).mpr ⟨Nat.le_succ _, L.truncate_zero _⟩, rfl⟩

theorem rank_finite (n : ℕ) : ({x : L.Node | x.rank = n} : Set L.Node).Finite := by
  letI : Finite (L.Level n) := L.finite n
  apply (Set.finite_range (fun x : L.Level n => (⟨n, x⟩ : L.Node))).subset
  rintro ⟨m, x⟩ hx
  change m = n at hx
  subst m
  exact ⟨x, rfl⟩

def rootedTree : RootedTree where
  α := L.Node

def ambient : AmbientTree where
  toRootedTree := L.rootedTree
  finite_children := by
    intro x
    apply (L.rank_finite (x.rank + 1)).subset
    intro y hy
    exact (L.covBy_iff x y).mp hy |>.2
  has_child := fun x => ⟨L.zeroNode x, L.zeroNode_child x⟩

/-- The derived Mathlib height is precisely the given tower rank. -/
theorem level_eq_rank (x : L.Node) : L.ambient.level x = x.rank := by
  have aux : ∀ n (x : L.Node), x.rank = n → L.ambient.level x = n := by
    intro n
    induction n with
    | zero =>
        intro x hx
        rw [L.eq_bot_of_rank_zero x hx]
        exact L.ambient.level_root
    | succ n ih =>
        intro x hx
        have hp : (L.parent x).rank = n := by rw [L.parent_rank, hx]; omega
        have hc : L.parent x ⋖ x :=
          (L.covBy_iff _ _).mpr ⟨L.parent_le x, by omega⟩
        have hs := L.ambient.level_covBy hc
        rw [ih _ hp] at hs
        exact hs
  exact aux x.rank x rfl

def encode {n : ℕ} (x : L.Level n) : AtLevel L.ambient n :=
  ⟨⟨n, x⟩, L.level_eq_rank _⟩

def decode {n : ℕ} (x : AtLevel L.ambient n) : L.Level n :=
  ((L.level_eq_rank x.val).symm.trans x.property) ▸ x.val.data

@[simp] theorem decode_encode {n : ℕ} (x : L.Level n) :
    L.decode (L.encode x) = x := rfl

@[simp] theorem encode_decode {n : ℕ} (x : AtLevel L.ambient n) :
    L.encode (L.decode x) = x := by
  obtain ⟨⟨m, x⟩, hx⟩ := x
  have he : m = n := (L.level_eq_rank ⟨m, x⟩).symm.trans hx
  subst m
  rfl

def levelEquiv (n : ℕ) : AtLevel L.ambient n ≃ L.Level n where
  toFun := L.decode
  invFun := L.encode
  left_inv := L.encode_decode
  right_inv := L.decode_encode

theorem encode_le_iff {m n : ℕ} (x : L.Level m) (y : L.Level n) :
    (L.encode x).val ≤ (L.encode y).val ↔
      ∃ h : m ≤ n, L.truncate h y = x :=
  L.le_def _ _

theorem encode_truncate {m n : ℕ} (h : m ≤ n) (x : L.Level n) :
    AtLevel.ancestor L.ambient h (L.encode x) = L.encode (L.truncate h x) := by
  apply AtLevel.ancestor_eq_of_le
  exact (L.encode_le_iff _ _).mpr ⟨h, rfl⟩

theorem decode_ancestor {m n : ℕ} (h : m ≤ n) (x : AtLevel L.ambient n) :
    L.decode (AtLevel.ancestor L.ambient h x) = L.truncate h (L.decode x) := by
  have he := congrArg
    (fun u : AtLevel L.ambient n => L.decode (AtLevel.ancestor L.ambient h u))
    (L.encode_decode x).symm
  rw [L.encode_truncate, L.decode_encode] at he
  exact he

end LevelTower
end
end AxiomatizedMilliken
