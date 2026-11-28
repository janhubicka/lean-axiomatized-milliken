import AxiomatizedMilliken.ConeFrontier

/-!
# Mandatory-child coverage in decoded cone sectors

In a chosen cone every actual old child of a prescribed selected
parent has a prescribed representative at the next cone level.
The endpoint lift sends that child to this representative. This is
the local agreement statement needed in the induction for ConeGraft.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Cone

variable {d e m : ℕ} (S : System d) (roots : Fin e → S.forest.Node m)
    (R : (system S roots).SafeStrong)

theorem child_coverage (j : Fin e) (k : ℕ)
    (x : AtLevel ((forest S.forest roots).tree j) (R.levels k))
    (hx : x.val ∈ (R.strong j).carrier)
    (u : AtLevel (S.forest.tree (roots j).1) (m + R.levels k + 1))
    (hxu : (decode S.forest (roots j) x).val.val ≤ u.val) :
    ∃ y : AtLevel ((forest S.forest roots).tree j) (R.levels (k + 1)),
      y.val ∈ (R.strong j).carrier ∧
        u.val ≤ (decode S.forest (roots j) y).val.val := by
  let U := (forest S.forest roots).tree j
  let z := (encode S.forest (roots j)
    ⟨u, (decode S.forest (roots j) x).property.trans hxu⟩ :
      AtLevel U (R.levels k + 1))
  have hz : (decode S.forest (roots j) z).val = u :=
    congrArg Subtype.val (decode_encode S.forest (roots j) _)
  have hle : x.val ≤ z.val := by
    apply (decode_le_iff S.forest (roots j) x z).mpr
    rw [hz]
    exact hxu
  have hlt : x.val < z.val := by
    apply lt_of_le_of_ne hle
    intro he
    have hh : U.level x.val = R.levels k := x.property
    have hzlev : U.level z.val = R.levels k + 1 := z.property
    rw [he] at hh
    omega
  have hcov : x.val ⋖ z.val := by
    refine ⟨hlt, ?_⟩
    intro a hxa haz
    have h1 : U.level x.val < U.level a := U.level_lt hxa
    have h2 : U.level a < U.level z.val := U.level_lt haz
    have hxl : U.level x.val = R.levels k := x.property
    have hzl : U.level z.val = R.levels k + 1 := z.property
    omega
  have hlev : U.level x.val = (R.strong j).levels k :=
    x.property.trans (congrFun (R.synchronized j) k).symm
  obtain ⟨w, hw, _⟩ := (R.strong j).successor_unique k x.val hx hlev z.val hcov
  let y : AtLevel U (R.levels (k + 1)) :=
    ⟨w, hw.2.1.trans (congrFun (R.synchronized j) (k + 1))⟩
  refine ⟨y, hw.1, ?_⟩
  have h := (decode_le_iff S.forest (roots j) z y).mp hw.2.2
  rw [hz] at h
  exact h

theorem gapLift_on_child (hr : Function.Injective roots) (j : Fin e) (k : ℕ)
    (x : AtLevel ((forest S.forest roots).tree j) (R.levels k))
    (hx : x.val ∈ (R.strong j).carrier)
    (u : AtLevel (S.forest.tree (roots j).1) (m + R.levels k + 1))
    (hxu : (decode S.forest (roots j) x).val.val ≤ u.val) :
    ∃ y : AtLevel ((forest S.forest roots).tree j) (R.levels (k + 1)),
      y.val ∈ (R.strong j).carrier ∧
      (gapLift S roots R k).map (roots j).1 ⟨u, Set.mem_univ _⟩ =
        (decode S.forest (roots j) y).val := by
  obtain ⟨y, hy, huy⟩ := child_coverage S roots R j k x hx u hxu
  let z := (decode S.forest (roots j) y).val
  have hz : (⟨(roots j).1, z⟩ : S.forest.Node (m + R.levels (k + 1))) ∈
      frontier S roots R (k + 1) := ⟨⟨j, y⟩, hy, rfl⟩
  let h : m + R.levels k + 1 ≤ m + R.levels (k + 1) := by
    have h : R.levels k < R.levels (k + 1) := R.strict (Nat.lt_succ_self k)
    omega
  have ha := AtLevel.ancestor_eq_of_le (S.forest.tree (roots j).1) h u z huy
  refine ⟨y, hy, ?_⟩
  have he := gapLift_exact S roots R hr k (roots j).1 z hz
  rw [ha] at he
  exact he

/-- No endpoint in the chosen cone frontiers projects to a demand
whose original cone root is unused. Such demands must be zero-padded. -/
theorem outside_cones_not_demand {n H : ℕ} (hn : n ≤ H)
    (X : Set ((forest S.forest roots).Node H))
    (i : Fin d) (x : AtLevel (S.forest.tree i) (m + n))
    (hx : S.forest.ancestor (show m ≤ m + n by omega) ⟨i, x⟩ ∉ Set.range roots) :
    x ∉ S.ancestorDemands (Nat.add_le_add_left hn m)
      (decodeNode S.forest roots '' X) i := by
  intro h
  obtain ⟨z, ⟨y, hy, rfl⟩, he⟩ := h
  apply hx
  refine ⟨y.1, ?_⟩
  calc
    roots y.1 = S.forest.ancestor (show m ≤ m + H by omega)
        (decodeNode S.forest roots y) := (root_of_decode S.forest roots y).symm
    _ = S.forest.ancestor (show m ≤ m + n by omega)
        (S.forest.ancestor (Nat.add_le_add_left hn m) (decodeNode S.forest roots y)) :=
      (S.forest.ancestor_comp _ _ _).symm
    _ = S.forest.ancestor (show m ≤ m + n by omega) ⟨i, x⟩ :=
      congrArg (S.forest.ancestor (show m ≤ m + n by omega)) he

end Cone
end
end AxiomatizedMilliken
