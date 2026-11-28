import AxiomatizedMilliken.SectionPath
import AxiomatizedMilliken.Synchronization

/-!
# Uniform representation of every active demand

The row path lemma is used before any cell is chosen. This ensures
the same representative is used in the full safety proof and all
colour decisions. In the spectator row only the selected neutral
node is active.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Section
variable {d : ℕ} (S : System d) (star : Fin d)

def activeDemands {n : ℕ} (X : S.Demands n)
    (v : {a // a ∈ X star}) : S.Demands n :=
  fun i => {x | x ∈ X i ∧
    (i = star → (⟨i, x⟩ : S.forest.Node n) = ⟨star, v.val⟩)}

theorem active_subset {n : ℕ} (X : S.Demands n)
    (v : {a // a ∈ X star}) (i : Fin d) :
    activeDemands S star X v i ⊆ X i :=
  fun _ hx => hx.1

def activeSpectator {n : ℕ} (X : S.Demands n)
    (v : {a // a ∈ X star}) : {a // a ∈ activeDemands S star X v star} :=
  ⟨v.val, v.property, fun _ => rfl⟩

theorem active_star_eq {n : ℕ} (X : S.Demands n)
    (v : {a // a ∈ X star}) (x : {a // a ∈ activeDemands S star X v star}) :
    x = activeSpectator S star X v := by
  apply Subtype.ext
  exact eq_of_heq (Sigma.mk.inj (x.property.2 rfl)).2

theorem not_active_star {n : ℕ} (X : S.Demands n)
    (v w : {a // a ∈ X star}) (hne : w ≠ v) :
    w.val ∉ activeDemands S star X v star := by
  intro h
  apply hne
  exact Subtype.ext (eq_of_heq (Sigma.mk.inj (h.2 rfl)).2)

def activeCell {n : ℕ} (X : S.Demands n)
    (v : {a // a ∈ X star}) (x : (i : Fin d) → {a // a ∈ X i})
    (hx : x star = v) :
    (i : Fin d) → {a // a ∈ activeDemands S star X v i} :=
  fun i => ⟨(x i).val, (x i).property, by
    intro he
    subst i
    exact congrArg (fun a : {a // a ∈ X star} =>
      (⟨star, a.val⟩ : S.forest.Node n)) hx⟩

theorem activeCell_oldTuple {n : ℕ} (X : S.Demands n)
    (v : {a // a ∈ X star}) (x : (i : Fin d) → {a // a ∈ X i})
    (hx : x star = v) :
    System.Lift.oldTuple (S := S) (X := activeDemands S star X v)
      (activeCell S star X v x hx) = System.Lift.oldTuple (S := S) (X := X) x := rfl

theorem spectatorValue_injective (n : ℕ) :
    Function.Injective (S.spectatorValue star (n := n)) := by
  intro x y he
  apply (S.spectatorLevelEquiv star n).injective
  exact Subtype.ext he

def neutralController {n : ℕ} (x : AtLevel (S.forest.tree star) n)
    (hx : S.Neutral star x) : Controller S star n :=
  (S.spectatorLevelEquiv star n).symm ⟨x, hx⟩

theorem neutralController_value {n : ℕ} (x : AtLevel (S.forest.tree star) n)
    (hx : S.Neutral star x) :
    S.spectatorValue star (neutralController S star x hx) = x :=
  congrArg Subtype.val ((S.spectatorLevelEquiv star n).apply_symm_apply ⟨x, hx⟩)

/-- The localized original root is the evaluation of the reduced
root at its actual controller. -/
def oldRoot {r : ℕ} (a : (forest S star).Tuple r) : S.forest.Tuple r :=
  evalTuple S star (chosenController S star a) a

theorem oldRoot_star {r : ℕ} (a : (forest S star).Tuple r) :
    oldRoot S star a star = S.spectatorValue star (chosenController S star a) :=
  eq_of_heq (Sigma.mk.inj (evalNode_star S star (chosenController S star a) (a star))).2

theorem controller_above {r n : ℕ} (hr : r ≤ n)
    (a : (forest S star).Tuple r) (v : Controller S star n)
    (hv : (oldRoot S star a star).val ≤ (S.spectatorValue star v).val) :
    AtLevel.ancestor (S.spectatorTree star) hr v = chosenController S star a := by
  apply spectatorValue_injective S star r
  calc
    S.spectatorValue star (AtLevel.ancestor (S.spectatorTree star) hr v) =
        AtLevel.ancestor (S.forest.tree star) hr (S.spectatorValue star v) :=
      S.spectatorValue_ancestor star hr v
    _ = oldRoot S star a star := AtLevel.ancestor_eq_of_le _ hr _ _ hv
    _ = S.spectatorValue star (chosenController S star a) := oldRoot_star S star a

structure DemandRepresentation {r n : ℕ} (hr : r ≤ n)
    (a : (forest S star).Tuple r) (v : Controller S star n)
    (X : S.Demands n) where
  rep : (i : Fin d) → {x // x ∈ X i} →
    {y // y ∈ (system S star).coneDemands a n i}
  eval_rep : ∀ i x, (row S star i).eval v (rep i x).val = x.val
  star_rep : ∀ x, controllerEquiv S star n (rep star x).val = v
  offPath : ∀ i (hi : i ≠ star) x t (hrt : r ≤ t) (ht : t < n)
      (w : Controller S star (t + 1)),
    w ≠ AtLevel.ancestor (S.spectatorTree star) (Nat.succ_le_of_lt ht) v →
    evalNode S star w ⟨i, AtLevel.ancestor ((forest S star).tree i)
      (Nat.succ_le_of_lt ht) (rep i x).val⟩ ∈ S.ignored t

/-- Construct the representation without imposing any admissibility
condition on individual demand nodes. -/
def makeRepresentation {r n : ℕ} (hr : r ≤ n)
    (a : (forest S star).Tuple r) (v : Controller S star n)
    (hv : AtLevel.ancestor (S.spectatorTree star) hr v = chosenController S star a)
    (X : S.Demands n)
    (hX : ∀ i, X i ⊆ S.coneDemands (oldRoot S star a) n i)
    (hstar : ∀ x ∈ X star, x = S.spectatorValue star v) :
    DemandRepresentation S star hr a v X := by
  classical
  have hmatch (i : Fin d) (x : {x // x ∈ X i}) :
      AtLevel.ancestor (S.forest.tree i) hr x.val =
        (row S star i).eval (AtLevel.ancestor (S.spectatorTree star) hr v) (a i) := by
    rw [hv]
    exact AtLevel.ancestor_eq_of_le _ hr _ _ (hX i x.property)
  let ys := (controllerEquiv S star n).symm v
  have hys : controllerEquiv S star n ys = v :=
    (controllerEquiv S star n).apply_symm_apply v
  have hysanc : AtLevel.ancestor ((forest S star).tree star) hr ys = a star := by
    apply (controllerEquiv S star r).injective
    rw [controllerEquiv_ancestor S star hr ys, hys]
    exact hv
  let repNode (i : Fin d) (x : {x // x ∈ X i}) : AtLevel ((forest S star).tree i) n :=
    if hi : i = star then hi.symm ▸ ys
    else representRow S star hr i hi (a i) v x.val (hmatch i x)
  have hrepStar (x : {x // x ∈ X star}) : repNode star x = ys := by
    dsimp [repNode]
    simp only [dif_pos rfl]
    rfl
  have hrepOther (i : Fin d) (hi : i ≠ star) (x : {x // x ∈ X i}) :
      repNode i x = representRow S star hr i hi (a i) v x.val (hmatch i x) := by
    dsimp [repNode]
    exact dif_neg hi
  have hanc (i : Fin d) (x : {x // x ∈ X i}) :
      AtLevel.ancestor ((forest S star).tree i) hr (repNode i x) = a i := by
    by_cases hi : i = star
    · subst i
      rw [hrepStar]
      exact hysanc
    · rw [hrepOther i hi]
      exact (representRow_spec S star hr i hi (a i) v x.val (hmatch i x)).1
  have hmem (i : Fin d) (x : {x // x ∈ X i}) :
      repNode i x ∈ (system S star).coneDemands a n i := by
    have he := AtLevel.ancestor_le ((forest S star).tree i) hr (repNode i x)
    rw [hanc i x] at he
    exact he
  refine { rep := fun i x => ⟨repNode i x, hmem i x⟩
           eval_rep := ?_
           star_rep := ?_
           offPath := ?_ }
  · intro i x
    change (row S star i).eval v (repNode i x) = x.val
    by_cases hi : i = star
    · subst i
      exact (eq_of_heq (Sigma.mk.inj (evalNode_star S star v (repNode star x))).2).trans
        (hstar x.val x.property).symm
    · rw [hrepOther i hi]
      exact (representRow_spec S star hr i hi (a i) v x.val (hmatch i x)).2.1
  · intro x
    change controllerEquiv S star n (repNode star x) = v
    rw [hrepStar]
    exact hys
  · intro i hi x t hrt ht w hw
    change (⟨i, (row S star i).eval w
      (AtLevel.ancestor ((forest S star).tree i) (Nat.succ_le_of_lt ht) (repNode i x))⟩ :
        S.forest.Node (t + 1)) ∈ S.ignored t
    rw [hrepOther i hi]
    exact (representRow_spec S star hr i hi (a i) v x.val (hmatch i x)).2.2 t hrt ht w hw

namespace DemandRepresentation
variable {S star}
variable {r n : ℕ} {hr : r ≤ n}
    {a : (forest S star).Tuple r} {v : Controller S star n}
    {X : S.Demands n} (D : DemandRepresentation S star hr a v X)

def cell (x : (i : Fin d) → {u // u ∈ X i}) :
    (i : Fin d) → {y // y ∈ (system S star).coneDemands a n i} :=
  fun i => D.rep i (x i)

theorem cell_eval (x : (i : Fin d) → {u // u ∈ X i}) :
    evalTuple S star v (System.Lift.oldTuple (S := system S star)
      (X := (system S star).coneDemands a n) (D.cell x)) =
        System.Lift.oldTuple (S := S) (X := X) x := by
  funext i
  exact D.eval_rep i (x i)

theorem cell_admissible (ha : (system S star).Admissible a)
    (x : (i : Fin d) → {u // u ∈ X i})
    (hx : S.Admissible (System.Lift.oldTuple (S := S) (X := X) x)) :
    (system S star).Admissible (System.Lift.oldTuple (S := system S star)
      (X := (system S star).coneDemands a n) (D.cell x)) := by
  let y := System.Lift.oldTuple (S := system S star)
    (X := (system S star).coneDemands a n) (D.cell x)
  apply prescribed_admissible S star hr y v
  · have he : (forest S star).ancestorTuple hr y = a := by
      funext i
      exact AtLevel.ancestor_eq_of_le _ hr _ _ (D.rep i (x i)).property
    rw [he]
    exact ha
  · exact (D.cell_eval x).symm ▸ hx
  · intro t hrt ht w hw i hi
    exact D.offPath i hi (x i) t hrt ht w hw

end DemandRepresentation
end Section
end
end AxiomatizedMilliken
