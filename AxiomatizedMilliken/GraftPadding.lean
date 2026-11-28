import AxiomatizedMilliken.PaddingTransport
import AxiomatizedMilliken.LocalSection

/-!
# Literal padding of completed schedules and local section grafts

If the prescribed endpoints in one row follow zeros after their
mandatory first edges, the completed lift in that row is exactly
the zero lift. This remains true when the row is inactive.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace System
variable {d : ℕ} (S : System d) (star : Fin d)

theorem fullEndpointLift_padded {n H : ℕ} (h : n ≤ H)
    (Y : Set (S.forest.Node H)) (hb : S.BoringInterval n Y)
    (hp : ∀ y : AtLevel (S.forest.tree star) H, ⟨star, y⟩ ∈ Y →
      y = S.forest.zeroTo star h (AtLevel.ancestor (S.forest.tree star) h y))
    (x : AtLevel (S.forest.tree star) n) :
    (S.fullEndpointLift h Y hb).map star ⟨x, Set.mem_univ _⟩ =
      S.forest.zeroTo star h x := by
  classical
  by_cases hx : x ∈ S.ancestorDemands h Y star
  · let L := S.liftOfEndpoints h Y hb
    let u : {a // a ∈ S.ancestorDemands h Y star} := ⟨x, hx⟩
    let y := L.map star u
    have hy : (⟨star, y⟩ : S.forest.Node H) ∈ Y :=
      S.liftOfEndpoints_mem h Y hb star u
    have he : AtLevel.ancestor (S.forest.tree star) h y = x :=
      AtLevel.ancestor_eq_of_le _ h x y (L.extends_node star u)
    calc
      _ = y := L.complete_agrees h _ star _ hx
      _ = _ := (hp y hy).trans (congrArg (S.forest.zeroTo star h) he)
  · exact S.fullEndpointLift_zero h Y hb star x hx

theorem fullSchedule_padded (A : S.FullSchedule)
    (hr : A.root star = S.forest.zeroTo star (Nat.zero_le (A.levels 0)) (S.rootAt star))
    (hl : ∀ k (x : AtLevel (S.forest.tree star) (A.levels k + 1)),
      (A.lift k).map star ⟨x, Set.mem_univ _⟩ =
        S.forest.zeroTo star (Nat.succ_le_of_lt (A.strict (Nat.lt_succ_self k))) x) :
    S.ZeroPadded star A.safeStrong := by
  constructor
  · intro x hx
    have hm : (⟨star, x⟩ : S.forest.Node (A.levels 0)) ∈
        S.selectedNodes A.strong (A.levels 0) := hx
    rw [A.root_frontier] at hm
    obtain ⟨i, hi⟩ := hm
    have he : i = star := congrArg Sigma.fst hi
    subst i
    exact (eq_of_heq (Sigma.mk.inj hi).2).symm.trans hr
  · intro k x hx
    obtain ⟨u, hu⟩ := A.next_frontier_rep star k x hx
    let h := Nat.succ_le_of_lt (A.strict (Nat.lt_succ_self k))
    have he : AtLevel.ancestor (S.forest.tree star) h x = u :=
      AtLevel.ancestor_eq_of_le _ h u x (by
        have hh := (A.lift k).extends_node star ⟨u, Set.mem_univ _⟩
        rw [hu] at hh
        exact hh)
    exact hu.symm.trans ((hl k u).trans (congrArg (S.forest.zeroTo star h) he.symm))

end System

namespace Cone
variable {d e m : ℕ} (S : System d) (roots : Fin e → S.forest.Node m)
    (R : (system S roots).SafeStrong) (star : Fin d)

/-- All padding maps in a graft may be checked before the strong
tree is assembled, including the empty prefix padding intervals. -/
theorem graft_padded_of_lifts (hm : 0 < m)
    (hr : ∀ x : AtLevel (S.forest.tree star) m,
      (rootLift S roots R).map star ⟨x, Set.mem_univ _⟩ =
        S.forest.zeroTo star (show m ≤ m + R.levels 0 by omega) x)
    (hg : ∀ k (x : AtLevel (S.forest.tree star) (m + R.levels k + 1)),
      (gapLift S roots R k).map star ⟨x, Set.mem_univ _⟩ =
        S.forest.zeroTo star
          (Nat.add_le_add_left (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self k))) m) x) :
    S.ZeroPadded star (graft S roots R hm) := by
  let A := graftSchedule S roots R hm
  apply S.fullSchedule_padded star A
  · apply Subtype.ext
    change (⊥ : S.forest.tree star) = S.forest.iterZero star ⊥ (A.levels 0 - 0)
    have he : A.levels 0 = 0 := graftLevels_before S roots R hm
    rw [he]
    rfl
  · intro k x
    let h := Nat.succ_le_of_lt (A.strict (Nat.lt_succ_self k))
    by_cases hk : k + 1 < m
    · have h1 : A.levels k = k := graftLevels_before S roots R (by omega)
      have h2 : A.levels (k + 1) = k + 1 := graftLevels_before S roots R hk
      have he : A.levels k + 1 = A.levels (k + 1) := by omega
      apply Subtype.ext
      have hmap := (A.lift k).extends_node star ⟨x, Set.mem_univ _⟩
      have hzero := S.forest.zeroTo_le star h x
      have hm' := ((S.forest.tree star).eq_of_le_of_level_eq hmap
        (x.property.trans (he.trans ((A.lift k).map star ⟨x, Set.mem_univ _⟩).property.symm)))
      have hz' := ((S.forest.tree star).eq_of_le_of_level_eq hzero
        (x.property.trans (he.trans (S.forest.zeroTo star h x).property.symm)))
      exact hm'.symm.trans hz'
    · by_cases hkm : k < m
      · have he : k + 1 = m := by omega
        let hbase := (congrArg (fun n : ℕ => n + 1)
          (graftLevels_before S roots R hkm)).trans he
        have hnext : A.levels (k + 1) = m + R.levels 0 := by
          change graftLevels S roots R (k + 1) = _
          rw [he]
          simpa only [Nat.add_zero] using graftLevels_after S roots R 0
        let y := AtLevel.castHeight hbase x
        have hmap := graftLift_base_val S roots R k hkm he star x
        have hz := congrArg (fun z : AtLevel (S.forest.tree star) (m + R.levels 0) => z.val) (hr y)
        apply Subtype.ext
        change ((A.lift k).map star ⟨x, Set.mem_univ _⟩).val =
          S.forest.iterZero star x.val (A.levels (k + 1) - (A.levels k + 1))
        have he' : A.levels k + 1 = m := hbase
        have hlen : (m + R.levels 0 - m) =
            A.levels (k + 1) - (A.levels k + 1) := by omega
        exact hmap.trans (hz.trans (congrArg (S.forest.iterZero star x.val) hlen))
      · let j := k - m
        have he : k = m + j := by dsimp [j]; omega
        have aux : ∀ (l : ℕ) (hl : l = m + j)
            (z : AtLevel (S.forest.tree star) (A.levels l + 1)),
            (A.lift l).map star ⟨z, Set.mem_univ _⟩ =
              S.forest.zeroTo star (Nat.succ_le_of_lt (A.strict (Nat.lt_succ_self l))) z := by
          intro l hl z
          subst l
          let hbase := congrArg (fun n : ℕ => n + 1) (graftLevels_after S roots R j)
          let y := AtLevel.castHeight hbase z
          have hmap := graftLift_tail_val S roots R j star z
          have hz := congrArg (fun w : AtLevel (S.forest.tree star) (m + R.levels (j + 1)) =>
            w.val) (hg j y)
          apply Subtype.ext
          change ((A.lift (m + j)).map star ⟨z, Set.mem_univ _⟩).val =
            S.forest.iterZero star z.val
              (graftLevels S roots R (m + (j + 1)) -
                (graftLevels S roots R (m + j) + 1))
          have hlen : m + R.levels (j+1) - (m+R.levels j+1) =
              graftLevels S roots R (m + (j+1)) -
                (graftLevels S roots R (m+j)+1) := by
            rw [graftLevels_after S roots R j, graftLevels_after S roots R (j+1)]
          exact hmap.trans (hz.trans (congrArg (S.forest.iterZero star z.val) hlen))
        exact aux k he x

end Cone

namespace LocalSection
variable {d m : ℕ} (S : System d) (star : Fin d) (u : S.forest.Tuple m)
    (R : (coneSystem S u).SafeStrong)

theorem rootLift_padded (hp : (coneSystem S u).ZeroPadded star R)
    (x : AtLevel (S.forest.tree star) m) :
    (Cone.rootLift S (roots S u) R).map star ⟨x, Set.mem_univ _⟩ =
      S.forest.zeroTo star (show m ≤ m + R.levels 0 by omega) x := by
  apply S.fullEndpointLift_padded star
  intro y hy
  obtain ⟨⟨j, z⟩, hz, he⟩ := hy
  have hj : j = star := congrArg Sigma.fst he
  subst j
  have hey : (Cone.decode S.forest (roots S u star) z).val = y :=
    eq_of_heq (Sigma.mk.inj he).2
  let w := (coneSystem S u).rootAt star
  have hpz : z = (coneSystem S u).forest.zeroTo star (Nat.zero_le _) w := hp.1 z hz
  have hdecode : (Cone.decode S.forest (roots S u star) w).val = u star := by
    apply Subtype.ext
    exact congrArg (fun q : Cone.Level S.forest (roots S u star) 0 => q.val.val)
      (Cone.root_unique S.forest (roots S u star) (Cone.decode S.forest (roots S u star) w))
  have hanc := Cone.cone_base_ancestor S (roots S u) star z
  let h := Nat.zero_le (R.levels 0)
  let h' : m ≤ m + R.levels 0 := by omega
  have h1 : (Cone.decode S.forest (roots S u star) z).val =
      (Cone.decode S.forest (roots S u star)
        ((coneSystem S u).forest.zeroTo star h w)).val :=
    congrArg (fun a : AtLevel ((coneSystem S u).forest.tree star) (R.levels 0) =>
      (Cone.decode S.forest (roots S u star) a).val) hpz
  have h2 : (Cone.decode S.forest (roots S u star)
      ((coneSystem S u).forest.zeroTo star h w)).val =
        S.forest.zeroTo star h' (Cone.decode S.forest (roots S u star) w).val :=
    Cone.decode_zeroTo S.forest (roots S u) star h w
  have h3 := congrArg (S.forest.zeroTo star h') hdecode
  have h4 : u star = AtLevel.ancestor (S.forest.tree star) h' y :=
    hanc.symm.trans (congrArg (AtLevel.ancestor (S.forest.tree star) h') hey)
  exact hey.symm.trans (h1.trans (h2.trans (h3.trans
    (congrArg (S.forest.zeroTo star h') h4))))

theorem gapLift_padded (hp : (coneSystem S u).ZeroPadded star R)
    (k : ℕ) (x : AtLevel (S.forest.tree star) (m + R.levels k + 1)) :
    (Cone.gapLift S (roots S u) R k).map star ⟨x, Set.mem_univ _⟩ =
      S.forest.zeroTo star
        (Nat.add_le_add_left (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self k))) m) x := by
  apply S.fullEndpointLift_padded star
  intro y hy
  obtain ⟨⟨j, z⟩, hz, he⟩ := hy
  have hj : j = star := congrArg Sigma.fst he
  subst j
  have hey : (Cone.decode S.forest (roots S u star) z).val = y :=
    eq_of_heq (Sigma.mk.inj he).2
  let h := Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self k))
  let w := AtLevel.ancestor ((coneSystem S u).forest.tree star) h z
  have hpz : z = (coneSystem S u).forest.zeroTo star h w := hp.2 k z hz
  have hanc := Cone.decode_ancestor S.forest (roots S u star) h z
  let h' := Nat.add_le_add_left h m
  have h1 : (Cone.decode S.forest (roots S u star) z).val =
      (Cone.decode S.forest (roots S u star)
        ((coneSystem S u).forest.zeroTo star h w)).val :=
    congrArg (fun a : AtLevel ((coneSystem S u).forest.tree star) (R.levels (k+1)) =>
      (Cone.decode S.forest (roots S u star) a).val) hpz
  have h2 : (Cone.decode S.forest (roots S u star)
      ((coneSystem S u).forest.zeroTo star h w)).val =
        S.forest.zeroTo star h' (Cone.decode S.forest (roots S u star) w).val :=
    Cone.decode_zeroTo S.forest (roots S u) star h w
  have h3 := congrArg (S.forest.zeroTo star h')
    (hanc.trans (congrArg (AtLevel.ancestor (S.forest.tree star) h') hey))
  exact hey.symm.trans (h1.trans (h2.trans h3))

theorem graft_padded (hm : 0 < m) (hp : (coneSystem S u).ZeroPadded star R) :
    S.ZeroPadded star (Cone.graft S (roots S u) R hm) :=
  Cone.graft_padded_of_lifts S (roots S u) R star hm
    (rootLift_padded S star u R hp) (gapLift_padded S star u R hp)

end LocalSection
end
end AxiomatizedMilliken
