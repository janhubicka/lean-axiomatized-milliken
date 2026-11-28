import AxiomatizedMilliken.ConeGraft
import AxiomatizedMilliken.ConeChildCoverage

/-!
# Exact agreement of the protected graft with its cone sectors

The full schedule fixes the prefix and uses the completed endpoint
lifts. The proof of agreement is an induction on selected cone levels.
All comparisons of nodes at equal but differently written heights
are made using their raw ambient values.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace AtLevel

def castHeight {T : AmbientTree} {n h : ℕ} (he : n = h)
    (x : AtLevel T n) : AtLevel T h :=
  ⟨x.val, x.property.trans he⟩

theorem ancestor_castHeight {T : AmbientTree} {n h n' h' : ℕ}
    (en : n = n') (eh : h = h') (hle : n ≤ h) (hle' : n' ≤ h')
    (x : AtLevel T h) :
    ancestor T hle' (castHeight eh x) = castHeight en (ancestor T hle x) := by
  subst n'
  subst h'
  rfl

end AtLevel

namespace Cone

variable {d e m : ℕ} (S : System d) (roots : Fin e → S.forest.Node m)
    (R : (system S roots).SafeStrong)

theorem castFullLift_map_val {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (L : S.Lift (n := a) (fun _ => Set.univ) b)
    (i : Fin d) (x : AtLevel (S.forest.tree i) a') :
    ((castFullLift S ha hb L).map i ⟨x, Set.mem_univ _⟩).val =
      (L.map i ⟨AtLevel.castHeight ha.symm x, Set.mem_univ _⟩).val := by
  subst a'
  subst b'
  rfl

theorem graftLift_base_val (k : ℕ) (hk : k < m) (he : k + 1 = m)
    (i : Fin d) (x : AtLevel (S.forest.tree i) (graftLevels S roots R k + 1)) :
    ((graftLift S roots R k).map i ⟨x, Set.mem_univ _⟩).val =
      ((rootLift S roots R).map i
        ⟨AtLevel.castHeight ((congrArg (fun n : ℕ => n + 1)
          (graftLevels_before S roots R hk)).trans he) x, Set.mem_univ _⟩).val := by
  have hn : ¬ k + 1 < m := by omega
  unfold graftLift
  simp only [dif_neg hn, dif_pos hk]
  apply castFullLift_map_val

theorem graftLift_tail_val (k : ℕ) (i : Fin d)
    (x : AtLevel (S.forest.tree i) (graftLevels S roots R (m + k) + 1)) :
    ((graftLift S roots R (m + k)).map i ⟨x, Set.mem_univ _⟩).val =
      ((gapLift S roots R k).map i
        ⟨AtLevel.castHeight (congrArg (fun n : ℕ => n + 1)
          (graftLevels_after S roots R k)) x, Set.mem_univ _⟩).val := by
  have hn : ¬ m + k + 1 < m := by omega
  have hn' : ¬ m + k < m := by omega
  have he : m + k - m = k := by omega
  have hcast : graftLevels S roots R (m + k) + 1 =
      m + R.levels (m+k-m) + 1 := by
    rw [graftLevels_after S roots R k, he]
  have hcompare : ∀ (j : ℕ) (hj : j = k)
      (e : graftLevels S roots R (m+k)+1 = m+R.levels j+1),
      ((gapLift S roots R j).map i
        ⟨AtLevel.castHeight e x, Set.mem_univ _⟩).val =
      ((gapLift S roots R k).map i
        ⟨AtLevel.castHeight (congrArg (fun n : ℕ => n+1)
          (graftLevels_after S roots R k)) x, Set.mem_univ _⟩).val := by
    intro j hj e
    subst j
    rfl
  calc
    _ = ((gapLift S roots R (m+k-m)).map i
          ⟨AtLevel.castHeight hcast x, Set.mem_univ _⟩).val := by
      unfold graftLift
      simp only [dif_neg hn, dif_neg hn']
      apply castFullLift_map_val
    _ = _ := hcompare _ he hcast

/-- At the first cone height membership in the graft is precisely
the value chosen by the root lift at the old base ancestor.
All potential preceding parents lie in the protected prefix. -/
theorem graft_base_mem_iff (hm : 0 < m) (i : Fin d)
    (z : AtLevel (S.forest.tree i) (m + R.levels 0)) :
    z.val ∈ ((graft S roots R hm).strong i).carrier ↔
      (rootLift S roots R).map i ⟨AtLevel.ancestor (S.forest.tree i)
        (show m ≤ m + R.levels 0 by omega) z, Set.mem_univ _⟩ = z := by
  let A := graftSchedule S roots R hm
  let k := m - 1
  have hk : k < m := by dsimp [k]; omega
  have he : k + 1 = m := by dsimp [k]; omega
  have hlev : A.levels k = k := graftLevels_before S roots R hk
  have hnext : A.levels (k + 1) = m + R.levels 0 := by
    change graftLevels S roots R (k + 1) = _
    rw [he]
    simpa only [Nat.add_zero] using graftLevels_after S roots R 0
  have hbase : A.levels k + 1 = m :=
    (congrArg (fun n : ℕ => n + 1) hlev).trans he
  let z' := AtLevel.castHeight hnext.symm z
  let p := AtLevel.ancestor (S.forest.tree i) (A.strict.monotone (Nat.le_succ k)) z'
  let u := AtLevel.ancestor (S.forest.tree i)
    (Nat.succ_le_of_lt (A.strict (Nat.lt_succ_self k))) z'
  have hp : p.val ∈ (A.strong i).carrier :=
    A.full_prefix m (fun j hj => graftLevels_before S roots R hj)
      k hk i p.val (p.property.trans hlev)
  have hu : AtLevel.castHeight hbase u =
      AtLevel.ancestor (S.forest.tree i) (show m ≤ m + R.levels 0 by omega) z := by
    symm
    apply AtLevel.ancestor_eq_of_le
    exact AtLevel.ancestor_le (S.forest.tree i)
      (Nat.succ_le_of_lt (A.strict (Nat.lt_succ_self k))) z'
  have hmap : ((A.lift k).map i ⟨u, Set.mem_univ _⟩).val =
      ((rootLift S roots R).map i ⟨AtLevel.ancestor (S.forest.tree i)
        (show m ≤ m + R.levels 0 by omega) z, Set.mem_univ _⟩).val := by
    calc
      _ = ((rootLift S roots R).map i ⟨AtLevel.castHeight hbase u, Set.mem_univ _⟩).val :=
        graftLift_base_val S roots R k hk he i u
      _ = _ := by rw [hu]
  have hh := A.next_mem_iff i k z'
  change z.val ∈ (A.strong i).carrier ↔ _
  constructor
  · intro hz
    have h := (hh.mp hz).2
    apply Subtype.ext
    exact hmap.symm.trans (congrArg Subtype.val h)
  · intro hz
    apply hh.mpr
    exact ⟨hp, Subtype.ext (hmap.trans (congrArg Subtype.val hz))⟩

/-- The recurrence in the tail, at the original shifted cone heights. -/
theorem graft_tail_mem_iff (hm : 0 < m) (i : Fin d) (k : ℕ)
    (z : AtLevel (S.forest.tree i) (m + R.levels (k + 1))) :
    z.val ∈ ((graft S roots R hm).strong i).carrier ↔
      (AtLevel.ancestor (S.forest.tree i)
        (Nat.add_le_add_left (R.strict.monotone (Nat.le_succ k)) m) z).val ∈
          ((graft S roots R hm).strong i).carrier ∧
      (gapLift S roots R k).map i
        ⟨AtLevel.ancestor (S.forest.tree i)
          (Nat.add_le_add_left (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self k))) m) z,
          Set.mem_univ _⟩ = z := by
  let A := graftSchedule S roots R hm
  let j := m + k
  have hp : A.levels j = m + R.levels k := graftLevels_after S roots R k
  have hz : A.levels (j + 1) = m + R.levels (k + 1) :=
    graftLevels_after S roots R (k + 1)
  let z' := AtLevel.castHeight hz.symm z
  let p := AtLevel.ancestor (S.forest.tree i) (A.strict.monotone (Nat.le_succ j)) z'
  let u := AtLevel.ancestor (S.forest.tree i)
    (Nat.succ_le_of_lt (A.strict (Nat.lt_succ_self j))) z'
  let p' := AtLevel.ancestor (S.forest.tree i)
    (Nat.add_le_add_left (R.strict.monotone (Nat.le_succ k)) m) z
  let u' := AtLevel.ancestor (S.forest.tree i)
    (Nat.add_le_add_left (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self k))) m) z
  have heP : AtLevel.castHeight hp p = p' := by
    symm
    apply AtLevel.ancestor_eq_of_le
    exact AtLevel.ancestor_le (S.forest.tree i) (A.strict.monotone (Nat.le_succ j)) z'
  have heU : AtLevel.castHeight (congrArg (fun n : ℕ => n + 1) hp) u = u' := by
    symm
    apply AtLevel.ancestor_eq_of_le
    exact AtLevel.ancestor_le (S.forest.tree i)
      (Nat.succ_le_of_lt (A.strict (Nat.lt_succ_self j))) z'
  have hmap : ((A.lift j).map i ⟨u, Set.mem_univ _⟩).val =
      ((gapLift S roots R k).map i ⟨u', Set.mem_univ _⟩).val := by
    calc
      _ = ((gapLift S roots R k).map i
        ⟨AtLevel.castHeight (congrArg (fun n : ℕ => n + 1) hp) u, Set.mem_univ _⟩).val :=
        graftLift_tail_val S roots R k i u
      _ = _ := by rw [heU]
  have hh := A.next_mem_iff i j z'
  have hpval : p.val = p'.val := congrArg Subtype.val heP
  change z.val ∈ (A.strong i).carrier ↔
    p'.val ∈ (A.strong i).carrier ∧ (gapLift S roots R k).map i ⟨u', Set.mem_univ _⟩ = z
  constructor
  · intro h
    obtain ⟨ha, hb⟩ := hh.mp h
    exact ⟨hpval ▸ ha, Subtype.ext (hmap.symm.trans (congrArg Subtype.val hb))⟩
  · rintro ⟨ha, hb⟩
    apply hh.mpr
    exact ⟨hpval.symm ▸ ha, Subtype.ext (hmap.trans (congrArg Subtype.val hb))⟩

/-- The cone root is exactly the mandatory original demand. -/
theorem cone_base_ancestor (j : Fin e) {h : ℕ}
    (x : AtLevel ((forest S.forest roots).tree j) h) :
    AtLevel.ancestor (S.forest.tree (roots j).1) (show m ≤ m + h by omega)
      (decode S.forest (roots j) x).val = (roots j).2 :=
  AtLevel.ancestor_eq_of_le _ _ _ _ (decode S.forest (roots j) x).property

/-- Exact global agreement with each prescribed active cone. -/
theorem graft_agrees (hm : 0 < m) (hr : Function.Injective roots)
    (j : Fin e) (k : ℕ)
    (x : AtLevel ((forest S.forest roots).tree j) (R.levels k)) :
    (decode S.forest (roots j) x).val.val ∈
      ((graft S roots R hm).strong (roots j).1).carrier ↔
        x.val ∈ (R.strong j).carrier := by
  induction k with
  | zero =>
      let U := (forest S.forest roots).tree j
      let i := (roots j).1
      let z := (decode S.forest (roots j) x).val
      have hbase := graft_base_mem_iff S roots R hm i z
      have hanc := cone_base_ancestor S roots j x
      have hh := (R.strong j).root_level.trans (congrFun (R.synchronized j) 0)
      let y : AtLevel U (R.levels 0) := ⟨(R.strong j).root, hh⟩
      let w := (decode S.forest (roots j) y).val
      have hw : (⟨i, w⟩ : S.forest.Node (m + R.levels 0)) ∈ frontier S roots R 0 :=
        ⟨⟨j, y⟩, (R.strong j).root_mem, rfl⟩
      have he := rootLift_exact S roots R hr i w hw
      rw [cone_base_ancestor S roots j y] at he
      constructor
      · intro hx
        have hmz := hbase.mp hx
        rw [hanc] at hmz
        have hwz : w = z := he.symm.trans hmz
        have hyx : y = x := (levelEquiv S.forest (roots j) _).injective (Subtype.ext hwz)
        exact (congrArg Subtype.val hyx) ▸ (R.strong j).root_mem
      · intro hx
        have hz : (⟨i, z⟩ : S.forest.Node (m + R.levels 0)) ∈ frontier S roots R 0 :=
          ⟨⟨j, x⟩, hx, rfl⟩
        exact hbase.mpr (rootLift_exact S roots R hr i z hz)
  | succ k ih =>
      let U := (forest S.forest roots).tree j
      let i := (roots j).1
      let z := (decode S.forest (roots j) x).val
      let h := R.strict.monotone (Nat.le_succ k)
      let h' := Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self k))
      let p := AtLevel.ancestor U h x
      let u := AtLevel.ancestor (S.forest.tree i) (Nat.add_le_add_left h' m) z
      have hp : (decode S.forest (roots j) p).val =
          AtLevel.ancestor (S.forest.tree i) (Nat.add_le_add_left h m) z :=
        decode_ancestor S.forest (roots j) h x
      have hrec := graft_tail_mem_iff S roots R hm i k z
      have hpx : p.val ≤ x.val := AtLevel.ancestor_le _ _ _
      have hpold : (decode S.forest (roots j) p).val.val ≤ u.val := by
        have he := AtLevel.ancestor_comp (S.forest.tree i)
          (Nat.le_succ (m + R.levels k)) (Nat.add_le_add_left h' m) z
        have hh := AtLevel.ancestor_le (S.forest.tree i) (Nat.le_succ (m + R.levels k)) u
        rw [he, ← hp] at hh
        exact hh
      constructor
      · intro hx
        obtain ⟨hpar, hmap⟩ := hrec.mp hx
        have hpR : p.val ∈ (R.strong j).carrier :=
          (ih p).mp ((congrArg Subtype.val hp).symm ▸ hpar)
        obtain ⟨y, hy, hyu⟩ := gapLift_on_child S roots R hr j k p hpR u hpold
        have he : (decode S.forest (roots j) y).val = z := hyu.symm.trans hmap
        have hyx : y = x := (levelEquiv S.forest (roots j) _).injective (Subtype.ext he)
        exact (congrArg Subtype.val hyx) ▸ hy
      · intro hx
        have hxl : U.level x.val = (R.strong j).levels (k + 1) :=
          x.property.trans (congrFun (R.synchronized j) (k + 1)).symm
        obtain ⟨w, hw, hwl, hwx⟩ := (R.strong j).predecessor_exists k x.val hx hxl
        have he : p = (⟨w, hwl.trans (congrFun (R.synchronized j) k)⟩ : AtLevel U (R.levels k)) :=
          AtLevel.ancestor_eq_of_le _ h _ x hwx
        have hpR : p.val ∈ (R.strong j).carrier := (congrArg Subtype.val he).symm ▸ hw
        have hpar := (ih p).mpr hpR
        have hz : (⟨i, z⟩ : S.forest.Node (m + R.levels (k + 1))) ∈ frontier S roots R (k + 1) :=
          ⟨⟨j, x⟩, hx, rfl⟩
        exact hrec.mpr ⟨(congrArg Subtype.val hp) ▸ hpar,
          gapLift_exact S roots R hr k i z hz⟩

/-- An unused old sector receives literal zero padding in every
tail gap; in particular all spectator sectors do so when none of
the chosen cone roots belongs to the spectator row. -/
theorem gapLift_unused_zero (k : ℕ) (i : Fin d)
    (x : AtLevel (S.forest.tree i) (m + R.levels k + 1))
    (hx : S.forest.ancestor (show m ≤ m + R.levels k + 1 by omega) ⟨i, x⟩ ∉ Set.range roots) :
    (gapLift S roots R k).map i ⟨x, Set.mem_univ _⟩ =
      S.forest.zeroTo i
        (Nat.add_le_add_left (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self k))) m) x := by
  exact S.fullEndpointLift_zero _ _ _ i x
    (outside_cones_not_demand S roots
      (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self k))) _ i x hx)

theorem rootLift_unused_zero (i : Fin d) (x : AtLevel (S.forest.tree i) m)
    (hx : (⟨i, x⟩ : S.forest.Node m) ∉ Set.range roots) :
    (rootLift S roots R).map i ⟨x, Set.mem_univ _⟩ =
      S.forest.zeroTo i (show m ≤ m + R.levels 0 by omega) x := by
  apply S.fullEndpointLift_zero
  intro he
  obtain ⟨z, ⟨y, hy, rfl⟩, h⟩ := he
  apply hx
  exact ⟨y.1, (root_of_decode S.forest roots y).symm.trans h⟩

end Cone
end
end AxiomatizedMilliken
