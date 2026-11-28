import AxiomatizedMilliken.GraftPadding
import AxiomatizedMilliken.Synchronization
import AxiomatizedMilliken.RefinementDensity

/-!
# Ambient-coordinate stabilization decisions

Index a decision by the actual mandatory child tuple in the
original tree, not by the moving selected representatives.
A decision is a statement about all selected continuations of
that tuple along the spectator's literal zero path. Consequently
it is hereditary under ordinary containment, and does not need
to be transported through each subsequent coordinate change.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Forest
variable {d : ℕ} (F : Forest d)

theorem tuple_cast_sigma {H K : ℕ} (h : H = K) (x : F.Tuple H) :
    (⟨K, fun i => AtLevel.castHeight h (x i)⟩ : Σ n : ℕ, F.Tuple n) = ⟨H, x⟩ := by
  subst K
  rfl

end Forest

namespace System
variable {d : ℕ} (S : System d) (star : Fin d)

/-- Every admissible selected continuation of the indicated old
boundary tuple along its spectator zero ray has a common colour.
The boundary tuple itself need not be a selected level. -/
def Decides {q m : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (R : S.SafeStrong) (b : S.forest.Tuple m) : Prop :=
  ∃ c : Fin (q + 1), ∀ (H : ℕ) (hm : m ≤ H)
    (x : S.forest.Tuple H),
    (∀ i, (x i).val ∈ (R.strong i).carrier) →
    (∀ i, (b i).val ≤ (x i).val) →
    x star = S.forest.zeroTo star hm (b star) →
    S.Admissible x → colour ⟨H, x⟩ = c

theorem decides_refines {q m : ℕ} {colour : S.LevelTuple → Fin (q + 1)}
    {R Q : S.SafeStrong} {b : S.forest.Tuple m}
    (hQR : Q.Refines R) (h : S.Decides star colour R b) :
    S.Decides star colour Q b := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  intro H hm x hx habove hz ha
  exact hc H hm x (fun i => hQR.2 i (hx i)) habove hz ha

/-- An inadmissible boundary never has an admissible continuation.
This does not require the padding above the boundary to be boring. -/
theorem decides_illegal {q m : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (R : S.SafeStrong) (b : S.forest.Tuple m) (hb : ¬ S.Admissible b) :
    S.Decides star colour R b := by
  refine ⟨0, ?_⟩
  intro H hm x hx habove hz ha
  apply False.elim
  apply hb
  have he : S.forest.ancestor hm '' S.forest.tupleSet x = S.forest.tupleSet b := by
    ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, (S.forest.tagged_ancestor_eq_of_le i hm (b i) (x i) (habove i)).symm⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i, x i⟩, ⟨i, rfl⟩,
        S.forest.tagged_ancestor_eq_of_le i hm (b i) (x i) (habove i)⟩
  have hh := ((S.interval_split (Nat.zero_le m) hm _).mp ha).1
  exact (congrArg (S.BoringInterval 0) he).mp hh

/-- Protecting a prefix fixes both the levels and actual finite
strong-tree approximations. The explicit levels also handle the
empty product. -/
def ProtectsThrough (n : ℕ) (Q R : S.SafeStrong) : Prop :=
  Q.Refines R ∧
    (∀ j, j ≤ n → Q.levels j = R.levels j) ∧
    ∀ i, r (n + 1) (Q.strong i) = r (n + 1) (R.strong i)

theorem protects_refl (n : ℕ) (R : S.SafeStrong) :
    S.ProtectsThrough n R R :=
  ⟨⟨Set.Subset.rfl, fun _ => Set.Subset.rfl⟩, fun _ _ => rfl, fun _ => rfl⟩

theorem protects_trans {n : ℕ} {A B C : S.SafeStrong}
    (hab : S.ProtectsThrough n A B) (hbc : S.ProtectsThrough n B C) :
    S.ProtectsThrough n A C :=
  ⟨⟨hab.1.1.trans hbc.1.1, fun i => (hab.1.2 i).trans (hbc.1.2 i)⟩,
    fun j hj => (hab.2.1 j hj).trans (hbc.2.1 j hj),
    fun i => (hab.2.2 i).trans (hbc.2.2 i)⟩

/-- The mandatory child frontier depends only on the fixed prefix. -/
def Boundary {m : ℕ} (R : S.SafeStrong) (n : ℕ) (hm : m = R.levels n + 1)
    (b : S.forest.Tuple m) : Prop :=
  ∀ i, (AtLevel.ancestor (S.forest.tree i)
      (show R.levels n ≤ m by omega) (b i)).val ∈ (R.strong i).carrier

theorem boundary_cast {m m' : ℕ} (R : S.SafeStrong) (n : ℕ)
    (hm : m = R.levels n + 1) (he : m = m') (b : S.forest.Tuple m) :
    S.Boundary R n (he.symm.trans hm) (fun i => AtLevel.castHeight he (b i)) ↔
      S.Boundary R n hm b := by
  subst m'
  rfl

theorem protects_sourceLevel {n j : ℕ} {Q R : S.SafeStrong}
    (h : S.ProtectsThrough n Q R) (hj : j ≤ n) (i : Fin d) :
    (Q.strong i).sourceLevel j = (R.strong i).sourceLevel j := by
  have he := r_coherent_le (Q.strong i) (R.strong i) (n + 1)
    (h.2.2 i) (j + 1) (Nat.succ_le_succ hj)
  calc
    (Q.strong i).sourceLevel j = maxLevel (r (j + 1) (Q.strong i)) :=
      (maxLevel_r_succ (Q.strong i) j).symm
    _ = maxLevel (r (j + 1) (R.strong i)) := congrArg maxLevel he
    _ = (R.strong i).sourceLevel j := maxLevel_r_succ (R.strong i) j

theorem boundary_protected {n m : ℕ} {Q R : S.SafeStrong}
    (h : S.ProtectsThrough n Q R) (hm : m = R.levels n + 1)
    (b : S.forest.Tuple m) (hb : S.Boundary R n hm b) :
    S.Boundary Q n (hm.trans (congrArg (fun t : ℕ => t + 1) (h.2.1 n le_rfl)).symm) b := by
  intro i
  have he := h.2.1 n le_rfl
  let p := AtLevel.ancestor (S.forest.tree i)
    (show R.levels n ≤ m by omega) (b i)
  let p' := AtLevel.ancestor (S.forest.tree i)
    (show Q.levels n ≤ m by omega) (b i)
  have hep : p.val = p'.val :=
    AtLevel.ancestor_val_eq he.symm rfl _ _ (b i) (b i) rfl
  have hp : p.val ∈ (R.strong i).sourceLevel n :=
    ⟨hb i, p.property.trans (congrFun (R.synchronized i) n).symm⟩
  have hpQ : p.val ∈ (Q.strong i).sourceLevel n :=
    (congrArg (fun X : Set (S.forest.tree i) => p.val ∈ X)
      (S.protects_sourceLevel h le_rfl i)).mpr hp
  exact hep ▸ hpQ.1

end System

namespace LocalSection
variable {d m : ℕ} (S : System d) (star : Fin d) (u : S.forest.Tuple m)

/-- A locally homogeneous restored cone family decides the whole
section in the graft. Every selected continuation in the active
sectors decodes uniquely into the prescribed cone family.
-/
theorem graft_decides {q : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (hm : 0 < m) (R : (coneSystem S u).SafeStrong) (c : Fin (q + 1))
    (hc : ∀ k (x : (coneSystem S u).forest.Tuple (R.levels k)),
      (∀ i, (x i).val ∈ (R.strong i).carrier) →
      S.Admissible (sectionTuple S star u x) →
      colour ⟨m + R.levels k, sectionTuple S star u x⟩ = c) :
    S.Decides star colour (Cone.graft S (roots S u) R hm) u := by
  let Q := Cone.graft S (roots S u) R hm
  refine ⟨c, ?_⟩
  intro H hH x hx habove hz ha
  obtain ⟨j, hj⟩ := (Q.strong star).carrier_levels (x star).val (hx star)
  have hlev : H = Cone.graftLevels S (roots S u) R j :=
    (x star).property.symm.trans (hj.trans (congrFun (Q.synchronized star) j))
  have hjm : m ≤ j := by
    by_contra hn
    have hj' : j < m := Nat.lt_of_not_ge hn
    have he := Cone.graftLevels_before S (roots S u) R hj'
    omega
  let k := j - m
  have hshift : j = m + k := by dsimp [k]; omega
  have hheight : H = m + R.levels k :=
    hlev.trans ((congrArg (Cone.graftLevels S (roots S u) R) hshift).trans
      (Cone.graftLevels_after S (roots S u) R k))
  let y (i : Fin d) : AtLevel (S.forest.tree i) (m + R.levels k) :=
    AtLevel.castHeight hheight (x i)
  let z : (coneSystem S u).forest.Tuple (R.levels k) :=
    fun i => Cone.encode S.forest (roots S u i) ⟨y i, habove i⟩
  have hdecode (i : Fin d) :
      (Cone.decode S.forest (roots S u i) (z i)).val = y i :=
    congrArg (fun w : Cone.Level S.forest (roots S u i) (R.levels k) => w.val)
      (Cone.decode_encode S.forest (roots S u i) ⟨y i, habove i⟩)
  have hmem (i : Fin d) : (z i).val ∈ (R.strong i).carrier := by
    apply (Cone.graft_agrees S (roots S u) R hm (roots_injective S u) i k (z i)).mp
    have he := congrArg (fun w : AtLevel (S.forest.tree i) (m + R.levels k) => w.val)
      (hdecode i)
    exact he.symm ▸ hx i
  have htuple : sectionTuple S star u z = y := by
    funext i
    by_cases hi : i = star
    · subst i
      rw [sectionTuple_star S star u z]
      apply Subtype.ext
      have he := congrArg (fun w : AtLevel (S.forest.tree star) H => w.val) hz
      change S.forest.iterZero star (u star).val (m + R.levels k - m) = (x star).val
      rw [← hheight]
      exact he.symm
    · rw [sectionTuple_other S star u z i hi]
      exact hdecode i
  have hcast : (⟨m + R.levels k, y⟩ : S.LevelTuple) = ⟨H, x⟩ :=
    S.forest.tuple_cast_sigma hheight x
  have hay : S.Admissible y := by
    have he : (fun a : S.LevelTuple => S.Admissible a.2) ⟨m + R.levels k, y⟩ =
        (fun a : S.LevelTuple => S.Admissible a.2) ⟨H, x⟩ :=
      congrArg (fun a : S.LevelTuple => S.Admissible a.2) hcast
    exact he.mpr ha
  have hcolor := hc k z hmem (htuple.symm ▸ hay)
  have he := congrArg colour ((congrArg (fun w : S.forest.Tuple (m + R.levels k) =>
    (⟨m + R.levels k, w⟩ : S.LevelTuple)) htuple).trans hcast)
  exact he ▸ hcolor

/-- The actual local refinement step. It uses only the erased
cone theorem, fixes all levels before m, and retains literal
spectator padding. -/
theorem local_decision {q : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (hm : 0 < m) (hu : S.Admissible u)
    (hd : (erased S star u).DenseMatrixProperty) :
    ∃ Q : S.SafeStrong,
      S.ZeroPadded star Q ∧
      (∀ j, j < m → Q.levels j = j) ∧
      (∀ j, j < m → ∀ i (x : AtLevel (S.forest.tree i) j),
        x.val ∈ (Q.strong i).carrier) ∧ S.Decides star colour Q u := by
  obtain ⟨R, c, hp, hc⟩ := homogeneous_local S star u colour hu hd
  let Q := Cone.graft S (roots S u) R hm
  exact ⟨Q, graft_padded S star u R hm hp,
    fun j hj => Cone.graftLevels_before S (roots S u) R hj,
    fun j hj i x => Cone.graft_protected S (roots S u) R hm j hj i x.val x.property,
    graft_decides S star u colour hm R c hc⟩

end LocalSection
end
end AxiomatizedMilliken
