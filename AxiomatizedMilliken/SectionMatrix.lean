import AxiomatizedMilliken.SectionRepresentations

/-!
# Monochromatic one-section lifting

Use a dense lift of the reduced system, evaluate every active
demand at the image of the selected controller, complete the
unused spectators by zeros, and take one additional zero step.
Preliminary stabilization then protects all colours in the section.

This gives the dense theorem in a stabilized system from the
lower-dimensional theorem, independently of the construction
of the stabilized refinement.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Section
variable {d : ℕ} (S : System d) (star : Fin d)

theorem protectedSections_of_reducedDense {q r : ℕ}
    (colour : S.LevelTuple → Fin (q + 1))
    (hs : S.Stabilized star colour)
    (a : (forest S star).Tuple r) (ha : (system S star).Admissible a)
    (c : Fin (q + 1))
    (hd : ∀ n, r ≤ n →
      (system S star).DenseSome (evaluationColour S star colour) a c n) :
    S.ProtectedSections star colour (oldRoot S star a) c := by
  classical
  intro n hr X hX s hsneutral
  let v := neutralController S star s.val hsneutral
  have hvval : S.spectatorValue star v = s.val :=
    neutralController_value S star s.val hsneutral
  have hv : AtLevel.ancestor (S.spectatorTree star) hr v =
      chosenController S star a := by
    apply controller_above S star hr a v
    rw [hvval]
    exact hX star s.property
  let A := activeDemands S star X s
  have hA : ∀ i, A i ⊆ S.coneDemands (oldRoot S star a) n i :=
    fun i _ hx => hX i hx.1
  have hstar : ∀ x ∈ A star, x = S.spectatorValue star v := by
    intro x hx
    rw [hvval]
    exact eq_of_heq (Sigma.mk.inj (hx.2 rfl)).2
  let D := makeRepresentation S star hr a v hv A hA hstar
  obtain ⟨H, hnH, L, hL⟩ := hd n hr
  let sA := activeSpectator S star X s
  let v' := controllerEquiv S star H (L.map star (D.rep star sA))
  have hv' : AtLevel.ancestor (S.spectatorTree star) hnH.le v' = v := by
    have he := AtLevel.ancestor_eq_of_le ((forest S star).tree star) hnH.le
      (D.rep star sA).val (L.map star (D.rep star sA)) (L.extends_node star _)
    calc
      AtLevel.ancestor (S.spectatorTree star) hnH.le v' =
          controllerEquiv S star n
            (AtLevel.ancestor ((forest S star).tree star) hnH.le
              (L.map star (D.rep star sA))) :=
        (controllerEquiv_ancestor S star hnH.le _).symm
      _ = controllerEquiv S star n (D.rep star sA).val :=
        congrArg (controllerEquiv S star n) he
      _ = v := D.star_rep sA
  have hrep : ∀ i x,
      (row S star i).eval (AtLevel.ancestor (S.spectatorTree star) hnH.le v')
        (D.rep i x).val = x.val := by
    intro i x
    rw [hv']
    exact D.eval_rep i x
  let E := evaluatedLift S star hnH.le L v' D.rep hrep
  let P := E.complete hnH.le X
  let Z := S.zeroLift (Nat.le_succ H) P.imageDemands
  let N := P.follow hnH.le (Nat.le_succ H) Z
  have hnN : n < H + 1 := hnH.trans (Nat.lt_succ_self H)
  refine ⟨H + 1, hnN, N, ?_, ?_⟩
  · intro w hw
    have hp : P.map star w = S.forest.zeroTo star hnH.le w.val :=
      E.complete_zero hnH.le X star w (not_active_star S star X s w hw)
    change S.forest.zeroTo star (Nat.le_succ H) (P.map star w) =
      S.forest.zeroTo star hnN.le w.val
    exact (congrArg (S.forest.zeroTo star (Nat.le_succ H)) hp).trans
      (S.forest.zeroTo_comp star hnH.le (Nat.le_succ H) w.val)
  · intro x hx hlegal
    let xA := activeCell S star X s x hx
    have hxA : S.Admissible (System.Lift.oldTuple (S := S) (X := A) xA) := hlegal
    let y := D.cell xA
    have hy := D.cell_admissible ha xA hxA
    have hc := hL y hy
    have hstarA : xA star = sA := active_star_eq S star X s (xA star)
    have hctrl : chosenController S star (L.newTuple y) = v' := by
      change controllerEquiv S star H (L.map star (D.rep star (xA star))) =
        controllerEquiv S star H (L.map star (D.rep star sA))
      rw [hstarA]
    have heval : P.newTuple x = evalTuple S star v' (L.newTuple y) := by
      funext i
      change P.map i (x i) = (row S star i).eval v' (L.map i (D.rep i (xA i)))
      exact E.complete_agrees hnH.le X i (x i) (xA i).property
    have hN : N.newTuple x = fun i => S.forest.zeroStep i (P.newTuple x i) := by
      funext i
      change S.forest.zeroTo i (Nat.le_succ H) (P.map i (x i)) =
        S.forest.zeroStep i (P.map i (x i))
      rw [S.forest.zeroTo_succ i (le_refl H), Forest.zeroTo_self]
    have hc' : colour ⟨H + 1, fun i => S.forest.zeroStep i (P.newTuple x i)⟩ = c := by
      change colour ⟨H + 1, protectedEvaluation S star (L.newTuple y)⟩ = c at hc
      have he : protectedEvaluation S star (L.newTuple y) =
          fun i => S.forest.zeroStep i (P.newTuple x i) := by
        funext i
        change S.forest.zeroStep i
          (evalTuple S star (chosenController S star (L.newTuple y)) (L.newTuple y) i) =
          S.forest.zeroStep i (P.newTuple x i)
        rw [hctrl, heval]
      rwa [he] at hc
    rw [hN]
    exact S.protected_zeroStep star hs (P.newTuple x) c hc'

/-- The full high-density conclusion for a stabilized colouring.
The lower-dimensional theorem is the only partition input.
No stabilization is assumed for the reduced system.
-/
theorem dense_of_stabilized {q : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (hs : S.Stabilized star colour)
    (hred : (system S star).DenseMatrixProperty) :
    ∃ (r : ℕ) (eta : S.forest.Tuple r) (c : Fin (q + 1)),
      S.Admissible eta ∧ ∀ n, r ≤ n → S.DenseSome colour eta c n := by
  obtain ⟨r, a, c, ha, hd⟩ :=
    ((system S star).denseMatrixProperty_iff.mp hred) q (evaluationColour S star colour)
  have heta : S.Admissible (oldRoot S star a) :=
    (admissible_iff S star a).mp ha (chosenController S star a)
  have hp := protectedSections_of_reducedDense S star colour hs a ha c hd
  exact ⟨r, oldRoot S star a, c, heta,
    fun n hn => S.denseSome_of_protectedSections star hp n hn⟩

end Section
end
end AxiomatizedMilliken
