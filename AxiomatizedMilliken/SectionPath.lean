import AxiomatizedMilliken.SectionLift

/-!
# Prescribed-path representation in the actual reduced tree system

A response can be prescribed at the chosen controller on any later
level, provided it agrees with the earlier table. All other new
controller nodes have ignored old endpoints. For independent rows
this property is automatic. We prove the statement uniformly at
the Row interface, then assemble a legal reduced cell.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Section
variable {d : ℕ} (S : System d) (star : Fin d)

namespace Row

variable {S star}
variable {i : Fin d} (Q : Row S star i)

def Prescribed {r n : ℕ} (hr : r ≤ n) (a : AtLevel Q.tree r)
    (v : Controller S star n) (x : AtLevel (S.forest.tree i) n)
    (y : AtLevel Q.tree n) : Prop :=
  AtLevel.ancestor Q.tree hr y = a ∧ Q.eval v y = x ∧
    ∀ t (hrt : r ≤ t) (ht : t < n) (w : Controller S star (t + 1)),
      w ≠ AtLevel.ancestor (S.spectatorTree star) (Nat.succ_le_of_lt ht) v →
      (⟨i, Q.eval w (AtLevel.ancestor Q.tree (Nat.succ_le_of_lt ht) y)⟩ :
        S.forest.Node (t + 1)) ∈ S.ignored t

def HasPaths : Prop :=
  ∀ {r n : ℕ} (hr : r ≤ n) (a : AtLevel Q.tree r)
    (v : Controller S star n) (x : AtLevel (S.forest.tree i) n),
    AtLevel.ancestor (S.forest.tree i) hr x =
      Q.eval (AtLevel.ancestor (S.spectatorTree star) hr v) a →
    ∃ y : AtLevel Q.tree n, Q.Prescribed hr a v x y

end Row

theorem independent_hasPaths (i : Fin d) (hi : i ≠ star) (hp : i ∉ S.profiled) :
    (independentRow S star i hi).HasPaths := by
  intro r n hr a v x hx
  refine ⟨x, hx, rfl, ?_⟩
  intro t hrt ht w hw
  exact Or.inl hp

theorem response_hasPaths (i : Fin d) (hi : i ≠ star) :
    (responseRow S star i hi).HasPaths := by
  intro r n hr a v x hx
  let L := responseTower S star i
  let f := L.decode a
  have hmatch : AtLevel.ancestor ((pair S star i).tree 1) hr x =
      f.value (AtLevel.ancestor ((pair S star i).tree 0) hr v) := hx
  obtain ⟨g, hg, hgv, hoff⟩ := f.exists_prescribed_path hr v x hmatch
  let y := L.encode g
  have hdecode : L.decode y = g := L.decode_encode g
  refine ⟨y, ?_, ?_, ?_⟩
  · apply (L.levelEquiv r).injective
    change L.decode (AtLevel.ancestor L.ambient hr y) = L.decode a
    calc
      L.decode (AtLevel.ancestor L.ambient hr y) = (L.decode y).truncate hr :=
        L.decode_ancestor hr y
      _ = g.truncate hr := congrArg (fun b : ResponseTable (pair S star i) 0 1 n =>
        b.truncate hr) hdecode
      _ = f := hg
  · change (L.decode y).value v = x
    exact (congrArg (fun b : ResponseTable (pair S star i) 0 1 n =>
      b.value v) hdecode).trans hgv
  · intro t hrt ht w hw
    have htable : L.decode (AtLevel.ancestor L.ambient (Nat.succ_le_of_lt ht) y) =
        g.truncate (Nat.succ_le_of_lt ht) :=
      (L.decode_ancestor (Nat.succ_le_of_lt ht) y).trans
        (congrArg (fun b : ResponseTable (pair S star i) 0 1 n =>
          b.truncate (Nat.succ_le_of_lt ht)) hdecode)
    have he : (L.decode (AtLevel.ancestor L.ambient (Nat.succ_le_of_lt ht) y)).value w =
        S.forest.zeroStep i ((g.truncate ht.le).value
          (AtLevel.ancestor (S.spectatorTree star) (Nat.le_succ t) w)) :=
      (congrArg (fun b : ResponseTable (pair S star i) 0 1 (t + 1) =>
        b.value w) htable).trans (hoff t hrt ht w hw)
    change (⟨i, (L.decode (AtLevel.ancestor L.ambient
      (Nat.succ_le_of_lt ht) y)).value w⟩ : S.forest.Node (t + 1)) ∈ S.ignored t
    rw [he]
    exact S.zeroStep_ignored i _

theorem row_hasPaths (i : Fin d) (hi : i ≠ star) :
    (row S star i).HasPaths := by
  by_cases hp : i ∈ S.profiled
  · rw [row_response S star i hi hp]
    exact response_hasPaths S star i hi
  · rw [row_independent S star i hi hp]
    exact independent_hasPaths S star i hi hp

/-- A single representation works for every cell that uses this
demand. The choice is independent of the colouring and legality. -/
def representRow {r n : ℕ} (hr : r ≤ n) (i : Fin d) (hi : i ≠ star)
    (a : AtLevel ((forest S star).tree i) r)
    (v : Controller S star n) (x : AtLevel (S.forest.tree i) n)
    (hx : AtLevel.ancestor (S.forest.tree i) hr x =
      (row S star i).eval (AtLevel.ancestor (S.spectatorTree star) hr v) a) :
    AtLevel ((forest S star).tree i) n :=
  Classical.choose (row_hasPaths S star i hi hr a v x hx)

theorem representRow_spec {r n : ℕ} (hr : r ≤ n) (i : Fin d) (hi : i ≠ star)
    (a : AtLevel ((forest S star).tree i) r)
    (v : Controller S star n) (x : AtLevel (S.forest.tree i) n)
    (hx : AtLevel.ancestor (S.forest.tree i) hr x =
      (row S star i).eval (AtLevel.ancestor (S.spectatorTree star) hr v) a) :
    (row S star i).Prescribed hr a v x (representRow S star hr i hi a v x hx) :=
  Classical.choose_spec (row_hasPaths S star i hi hr a v x hx)

/-- For each legal original cell extending the evaluated localized
roots, construct a legal reduced cell with the chosen spectator.
The non-spectator representatives are the same row-wise choices
above, so this construction is compatible with a full demand family.
-/
theorem exists_admissible_representation {r n : ℕ} (hr : r ≤ n)
    (a : (forest S star).Tuple r)
    (ha : (system S star).Admissible a)
    (v : Controller S star n)
    (hv : AtLevel.ancestor (S.spectatorTree star) hr v =
      chosenController S star a)
    (x : S.forest.Tuple n) (hx : S.Admissible x)
    (hstar : x star = S.spectatorValue star v)
    (habove : ∀ i, (evalTuple S star (chosenController S star a) a i).val ≤ (x i).val) :
    ∃ y : (forest S star).Tuple n,
      (forest S star).ancestorTuple hr y = a ∧
      chosenController S star y = v ∧
      evalTuple S star v y = x ∧
      (system S star).Admissible y := by
  classical
  have hmatch (i : Fin d) : AtLevel.ancestor (S.forest.tree i) hr (x i) =
      (row S star i).eval (AtLevel.ancestor (S.spectatorTree star) hr v) (a i) := by
    rw [hv]
    exact AtLevel.ancestor_eq_of_le _ hr _ _ (habove i)
  have hrow (i : Fin d) (hi : i ≠ star) :=
    representRow_spec S star hr i hi (a i) v (x i) (hmatch i)
  let ys := (controllerEquiv S star n).symm v
  have hs : controllerEquiv S star n ys = v := (controllerEquiv S star n).apply_symm_apply v
  let y : (forest S star).Tuple n := fun i =>
    if hi : i = star then
      (show AtLevel ((forest S star).tree i) n from hi.symm ▸ ys)
    else representRow S star hr i hi (a i) v (x i) (hmatch i)
  have ystar : y star = ys := by
    dsimp [y]
    simp only [dif_pos rfl]
  have yother (i : Fin d) (hi : i ≠ star) :
      y i = representRow S star hr i hi (a i) v (x i) (hmatch i) := by
    dsimp [y]
    exact dif_neg hi
  have hanc : (forest S star).ancestorTuple hr y = a := by
    funext i
    change AtLevel.ancestor ((forest S star).tree i) hr (y i) = a i
    by_cases hi : i = star
    · subst i
      rw [ystar]
      apply (controllerEquiv S star r).injective
      rw [controllerEquiv_ancestor S star hr ys, hs]
      exact hv
    · rw [yother i hi]
      exact (hrow i hi).1
  have hchosen : chosenController S star y = v :=
    (congrArg (controllerEquiv S star n) ystar).trans hs
  have heval : evalTuple S star v y = x := by
    funext i
    change (row S star i).eval v (y i) = x i
    by_cases hi : i = star
    · subst i
      exact (eq_of_heq (Sigma.mk.inj (evalNode_star S star v (y star))).2).trans hstar.symm
    · rw [yother i hi]
      exact (hrow i hi).2.1
  refine ⟨y, hanc, hchosen, heval, ?_⟩
  apply prescribed_admissible S star hr y v
  · rw [hanc]
    exact ha
  · rw [heval]
    exact hx
  · intro t hrt ht w hw i hi
    change (⟨i, (row S star i).eval w
      (AtLevel.ancestor ((forest S star).tree i) (Nat.succ_le_of_lt ht) (y i))⟩ :
        S.forest.Node (t + 1)) ∈ S.ignored t
    rw [yother i hi]
    exact (hrow i hi).2.2 t hrt ht w hw

end Section
end
end AxiomatizedMilliken
