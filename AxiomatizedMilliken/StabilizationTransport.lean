import AxiomatizedMilliken.StabilizationDecisions

/-!
# Transport of boundary decisions to an earlier ambient tree

A boundary consists of one actual mandatory child above each selected
parent. Use the already constructed mandatory lift to obtain its
intrinsic representatives. Decisions in their cones transport back:
the ancestor at the next intrinsic level is the unique representative
of that same actual child. Literal spectator zero paths decode exactly.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Refinement
variable {d : ℕ} {S : System d} (R : S.SafeStrong) (star : Fin d)

theorem compose_protects (n : ℕ) (Q : (system R).SafeStrong)
    (hl : ∀ j, j ≤ n → Q.levels j = j)
    (hm : ∀ j, j ≤ n → ∀ i (x : AtLevel ((forest R).tree i) j),
      x.val ∈ (Q.strong i).carrier) :
    S.ProtectsThrough n (compose R Q) R := by
  refine ⟨compose_refines R Q, ?_, ?_⟩
  · intro j hj
    exact congrArg R.levels (hl j hj)
  · intro i
    apply FiniteApprox.ext_carrier
    change ((compose R Q).strong i).initialPart (n + 1) =
      (R.strong i).initialPart (n + 1)
    ext z
    constructor
    · rintro ⟨hz, j, hj, hlev⟩
      refine ⟨(compose_refines R Q).2 i hz, j, hj, ?_⟩
      calc
        (S.forest.tree i).level z = R.levels ((Q.strong i).levels j) := hlev
        _ = (R.strong i).levels j := by
          rw [congrFun (Q.synchronized i) j, hl j (by omega),
            congrFun (R.synchronized i) j]
    · rintro ⟨hz, j, hj, hlev⟩
      have hlev' : (S.forest.tree i).level z = R.levels j :=
        hlev.trans (congrFun (R.synchronized i) j)
      let x : AtLevel (S.forest.tree i) (R.levels j) := ⟨z, hlev'⟩
      let y := encode R i x hz
      have hy : y.val ∈ (Q.strong i).carrier := hm j (by omega) i y
      have he : nodeValue R i y.val = z :=
        (nodeValue_decode R i y).trans
          (congrArg (fun w : AtLevel (S.forest.tree i) (R.levels j) => w.val)
            (decode_encode R i x hz))
      refine ⟨⟨y.val, hy, he⟩, j, hj, ?_⟩
      change (S.forest.tree i).level z = R.levels ((Q.strong i).levels j)
      rw [congrFun (Q.synchronized i) j, hl j (by omega)]
      exact hlev'

/-- The complete mandatory lift supplies the intrinsic representative
of a boundary tuple. Its admissibility is reflected exactly. -/
theorem exists_boundary_rep (n : ℕ)
    (b : S.forest.Tuple (R.levels n + 1))
    (hb : S.Boundary R n rfl b) :
    ∃ u : (forest R).Tuple (n + 1),
      (∀ i, (b i).val ≤ (decode R i (u i)).val) ∧
      ((system R).Admissible u ↔ S.Admissible b) := by
  let p (i : Fin d) := AtLevel.ancestor (S.forest.tree i) (Nat.le_succ (R.levels n)) (b i)
  let eta : (forest R).Tuple n := fun i => encode R i (p i) (hb i)
  have he (i : Fin d) : decode R i (eta i) = p i := decode_encode R i (p i) (hb i)
  let x : (i : Fin d) →
      {z // z ∈ S.coneDemands (decodeTuple R eta) (R.levels n + 1) i} :=
    fun i => ⟨b i, by
      change (decode R i (eta i)).val ≤ (b i).val
      rw [he i]
      exact AtLevel.ancestor_le _ _ _⟩
  let u : (forest R).Tuple (n + 1) := fun i => (childRep R eta i (x i)).val
  have hfirst := Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n))
  refine ⟨u, fun i => childRep_above R eta i (x i), ?_⟩
  calc
    (system R).Admissible u ↔ S.Admissible (decodeTuple R u) :=
      admissible_iff R u
    _ ↔ S.Admissible b := (mandatoryLift R eta).admissible_iff hfirst x

/-- At any later selected level, the ancestor at the first intrinsic
level after the boundary is the SAME representative of its old
mandatory child. This is the key invariance of the boundary index. -/
theorem boundary_rep_ancestor (n H : ℕ) (h : n + 1 ≤ H)
    (b : S.forest.Tuple (R.levels n + 1))
    (u : (forest R).Tuple (n + 1))
    (hu : ∀ i, (b i).val ≤ (decode R i (u i)).val)
    (y : (forest R).Tuple H)
    (hy : ∀ i, (b i).val ≤ (decode R i (y i)).val) :
    ∀ i, AtLevel.ancestor ((forest R).tree i) h (y i) = u i := by
  intro i
  let z := AtLevel.ancestor ((forest R).tree i) h (y i)
  let hchild := Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n))
  have h1 : AtLevel.ancestor (S.forest.tree i) hchild (decode R i (u i)) = b i :=
    AtLevel.ancestor_eq_of_le _ hchild _ _ (hu i)
  have h2 : AtLevel.ancestor (S.forest.tree i) hchild (decode R i z) = b i := by
    have hd := decode_ancestor R i h (y i)
    change decode R i z = AtLevel.ancestor (S.forest.tree i) (R.strict.monotone h) (decode R i (y i)) at hd
    calc
      _ = AtLevel.ancestor (S.forest.tree i) (hchild.trans (R.strict.monotone h))
          (decode R i (y i)) :=
        (congrArg (AtLevel.ancestor (S.forest.tree i) hchild) hd).trans
          (AtLevel.ancestor_comp _ hchild (R.strict.monotone h) _)
      _ = b i := AtLevel.ancestor_eq_of_le _ _ _ _ (hy i)
  apply decode_injective R i (n + 1)
  let a : S.forest.Node (R.levels (n + 1)) := ⟨i, decode R i z⟩
  let a' : S.forest.Node (R.levels (n + 1)) := ⟨i, decode R i (u i)⟩
  have he : S.forest.ancestor hchild a = S.forest.ancestor hchild a' :=
    congrArg (fun w : AtLevel (S.forest.tree i) (R.levels n + 1) =>
      (⟨i, w⟩ : S.forest.Node (R.levels n + 1))) (h2.trans h1.symm)
  have ha := S.strongFrontier_ancestor_injective R n
    (show a ∈ S.selectedNodes R.strong (R.levels (n + 1)) from decode_mem R i z)
    (show a' ∈ S.selectedNodes R.strong (R.levels (n + 1)) from decode_mem R i (u i)) he
  exact eq_of_heq (Sigma.mk.inj ha).2

theorem decision_transport {q : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (hp : S.ZeroPadded star R) (n : ℕ)
    (b : S.forest.Tuple (R.levels n + 1))
    (u : (forest R).Tuple (n + 1))
    (hu : ∀ i, (b i).val ≤ (decode R i (u i)).val)
    (Q : (system R).SafeStrong)
    (hd : (system R).Decides star (pullColour R colour) Q u) :
    S.Decides star colour (compose R Q) b := by
  classical
  obtain ⟨c, hc⟩ := hd
  refine ⟨c, ?_⟩
  intro H hH x hx habove hz ha
  obtain ⟨k, hk⟩ := ((compose R Q).strong star).carrier_levels (x star).val (hx star)
  have hheight : H = R.levels (Q.levels k) :=
    (x star).property.symm.trans (hk.trans (congrFun ((compose R Q).synchronized star) k))
  let x' (i : Fin d) : AtLevel (S.forest.tree i) (R.levels (Q.levels k)) :=
    AtLevel.castHeight hheight (x i)
  have hy (i : Fin d) := composed_node_exists R Q i k (x' i) (hx i)
  let y : (forest R).Tuple (Q.levels k) := fun i => Classical.choose (hy i)
  have hym (i : Fin d) : (y i).val ∈ (Q.strong i).carrier :=
    (Classical.choose_spec (hy i)).1
  have hdecode (i : Fin d) : decode R i (y i) = x' i :=
    (Classical.choose_spec (hy i)).2
  have hlev : n + 1 ≤ Q.levels k := by
    by_contra hnot
    have hh : Q.levels k ≤ n := by omega
    have hle := R.strict.monotone hh
    omega
  have hanc (i : Fin d) : AtLevel.ancestor ((forest R).tree i) hlev (y i) = u i :=
    boundary_rep_ancestor R n (Q.levels k) hlev b u hu y (by
      intro i
      rw [hdecode i]
      exact habove i) i
  have hab (i : Fin d) : (u i).val ≤ (y i).val := by
    have hh := AtLevel.ancestor_le ((forest R).tree i) hlev (y i)
    rw [hanc i] at hh
    exact hh
  let hchild := Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n))
  have hstart : decode R star (u star) = S.forest.zeroTo star hchild (b star) := by
    have he := AtLevel.ancestor_eq_of_le (S.forest.tree star) hchild
      (b star) (decode R star (u star)) (hu star)
    exact (hp.2 n (decode R star (u star)) (decode_mem R star (u star))).trans
      (congrArg (S.forest.zeroTo star hchild) he)
  have hzero : y star = (forest R).zeroTo star hlev (u star) := by
    apply decode_injective R star (Q.levels k)
    calc
      decode R star (y star) = x' star := hdecode star
      _ = S.forest.zeroTo star (hchild.trans (R.strict.monotone hlev)) (b star) := by
        apply Subtype.ext
        have he := congrArg (fun z : AtLevel (S.forest.tree star) H => z.val) hz
        change (x star).val = S.forest.iterZero star (b star).val
          (R.levels (Q.levels k) - (R.levels n + 1))
        rw [← hheight]
        exact he
      _ = S.forest.zeroTo star (R.strict.monotone hlev)
          (S.forest.zeroTo star hchild (b star)) :=
        (S.forest.zeroTo_comp star hchild (R.strict.monotone hlev) _).symm
      _ = S.forest.zeroTo star (R.strict.monotone hlev) (decode R star (u star)) :=
        congrArg (S.forest.zeroTo star (R.strict.monotone hlev)) hstart.symm
      _ = decode R star ((forest R).zeroTo star hlev (u star)) :=
        (decode_zeroTo_padded R star hp hlev _).symm
  have htuple : decodeTuple R y = x' := funext hdecode
  have hcast : (⟨R.levels (Q.levels k), x'⟩ : S.LevelTuple) = ⟨H, x⟩ :=
    S.forest.tuple_cast_sigma hheight x
  have ha' : S.Admissible x' :=
    (congrArg (fun z : S.LevelTuple => S.Admissible z.2) hcast).mpr ha
  have hay : (system R).Admissible y :=
    (admissible_iff R y).mpr (htuple.symm ▸ ha')
  have hcol := hc (Q.levels k) hlev y hym hab hzero hay
  change colour ⟨R.levels (Q.levels k), decodeTuple R y⟩ = c at hcol
  have he := congrArg colour ((congrArg (fun z : S.forest.Tuple (R.levels (Q.levels k)) =>
    (⟨R.levels (Q.levels k), z⟩ : S.LevelTuple)) htuple).trans hcast)
  exact he ▸ hcol

/-- Actual one-boundary refinement, with the lower-dimensional theorem
as its only Ramsey hypothesis. It leaves every previous boundary
decision intact by containment. -/
theorem decide_boundary {q k : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (hp : S.ZeroPadded star R)
    (hs : star ∈ S.profiled) (hcard : S.profiled.card = k + 1)
    (ih : ∀ e : ℕ, ∀ T : System e, T.profiled.card = k → T.DenseMatrixProperty)
    (n : ℕ) (b : S.forest.Tuple (R.levels n + 1))
    (hb : S.Boundary R n rfl b) :
    ∃ A : S.SafeStrong, S.ZeroPadded star A ∧ S.ProtectsThrough n A R ∧
      S.Decides star colour A b := by
  classical
  by_cases hlegal : S.Admissible b
  · obtain ⟨u, hu, hiff⟩ := exists_boundary_rep R n b hb
    have hmem : star ∈ (system R).profiled := hs
    have hcount := LocalSection.erased_card (system R) star u hmem
    change (LocalSection.erased (system R) star u).profiled.card + 1 =
      S.profiled.card at hcount
    have hd : (LocalSection.erased (system R) star u).DenseMatrixProperty :=
      ih d _ (by omega)
    obtain ⟨Q, hpQ, hl, hm, hdec⟩ :=
      LocalSection.local_decision (system R) star u (pullColour R colour)
        (Nat.succ_pos n) (hiff.mpr hlegal) hd
    exact ⟨compose R Q, compose_padded R star Q hp hpQ,
      compose_protects R n Q (fun j hj => hl j (Nat.lt_succ_of_le hj))
        (fun j hj => hm j (Nat.lt_succ_of_le hj)),
      decision_transport R star colour hp n b u hu Q hdec⟩
  · exact ⟨R, hp, S.protects_refl n R, S.decides_illegal star colour R b hlegal⟩

end Refinement
end
end AxiomatizedMilliken
