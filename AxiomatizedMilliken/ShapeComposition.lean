import AxiomatizedMilliken.ShapeGeometry
import Milliken.GeneralTree.Coherence

/-!
# Canonical labelled strong embeddings: composition and finite rigidity

The geometry here has no boringness hypothesis. A canonical map
preserves each immediate-child direction, is an order embedding,
and sends ordinary strong subtrees to ordinary strong subtrees.
Canonical parametrizations compose even when the two selected
level sequences are different. Finite restrictions are uniquely
determined by their finite carriers.
-/

namespace AxiomatizedMilliken.Shape.Labelling
open Milliken Milliken.GeneralTree
noncomputable section

variable {U : AmbientTree} {α : Type} (L : Labelling U α)

theorem ambientParam_child_above (R : StrongSubtree U) (x : U) (a : α) :
    L.childValue (L.ambientParam R x) a ≤ L.ambientParam R (L.childValue x a) := by
  let I := identityStrongSubtree U
  let n := U.level x
  let u : Frontier I n := ⟨x,Set.mem_univ _,rfl⟩
  let v := L.next I n u a
  have hv : L.childValue x a = v.val := U.eq_of_le_of_level_eq
    (L.next_above I n u a) ((U.level_covBy (L.child_covBy x a)).trans v.property.2.symm)
  have hx := L.ambientParam_at R n u
  have hy := L.ambientParam_at R (n+1) v
  have he := L.levelEquiv_next I R n u a
  change L.levelEquiv I R (n+1) v =
    L.next R n (L.levelEquiv I R n u) a at he
  change L.childValue (L.ambientParam R u.val) a ≤ L.ambientParam R (L.childValue x a)
  rw [hv,hy,he,hx]
  exact L.next_above R n (L.levelEquiv I R n u) a

/-- The map is monotone by induction down the finite ancestor chain. -/
theorem ambientParam_mono (R : StrongSubtree U) : Monotone (L.ambientParam R) := by
  have aux : ∀ n : ℕ, ∀ x y : U, U.level y = n → x ≤ y →
      L.ambientParam R x ≤ L.ambientParam R y := by
    intro n
    induction n with
    | zero =>
        intro x y hy hxy
        have he := U.eq_of_le_of_level_eq hxy (by
          have h := U.level_mono hxy
          omega)
        rw [he]
    | succ n ih =>
        intro x y hy hxy
        rcases hxy.eq_or_lt with he | hlt
        · rw [he]
        · have hyne : y ≠ (⊥ : U) := by
            intro he
            rw [he,U.level_root] at hy
            omega
          have hp : Order.pred y ⋖ y :=
            Order.pred_covBy_of_not_isMin ((not_isMin_iff_ne_bot).mpr hyne)
          have hpl : U.level (Order.pred y) = n := by
            have hh := U.level_covBy hp
            omega
          have hxp : x ≤ Order.pred y := Order.le_pred_of_lt hlt
          let a := (L.child (Order.pred y)).symm ⟨y,hp⟩
          have ha : L.childValue (Order.pred y) a = y :=
            congrArg Subtype.val ((L.child (Order.pred y)).apply_symm_apply ⟨y,hp⟩)
          have hstep := L.ambientParam_child_above R (Order.pred y) a
          rw [ha] at hstep
          exact (ih x (Order.pred y) hpl hxp).trans
            ((L.child_covBy (L.ambientParam R (Order.pred y)) a).le.trans hstep)
  intro x y hxy
  exact aux (U.level y) x y rfl hxy

theorem ambientParam_le_iff (R : StrongSubtree U) (x y : U) :
    L.ambientParam R x ≤ L.ambientParam R y ↔ x ≤ y := by
  constructor
  · intro h
    have hlev := U.level_mono h
    rw [L.ambientParam_level R x,L.ambientParam_level R y] at hlev
    have hxy : U.level x ≤ U.level y := R.levels_strictMono.le_iff_le.mp hlev
    let z := AtLevel.ancestor U hxy ⟨y,rfl⟩
    have hz : z.val ≤ y := AtLevel.ancestor_le U hxy ⟨y,rfl⟩
    have he := U.eq_of_common_descendant_of_level_eq h
      (L.ambientParam_mono R hz) (by
        rw [L.ambientParam_level R x,L.ambientParam_level R z.val,z.property])
    have hxz := L.ambientParam_injective R he
    rw [hxz]
    exact hz
  · intro h
    exact L.ambientParam_mono R h

/-- An ambient letter direction is reflected on all descendants,
not just on the immediately following selected level. -/
theorem ambientParam_direction_iff (R : StrongSubtree U) (x y : U) (a : α) :
    L.childValue (L.ambientParam R x) a ≤ L.ambientParam R y ↔
      L.childValue x a ≤ y := by
  constructor
  · intro h
    have hx : x ≤ y := (L.ambientParam_le_iff R x y).mp
      ((L.child_covBy (L.ambientParam R x) a).le.trans h)
    have hxy : x < y := by
      apply lt_of_le_of_ne hx
      intro he
      subst y
      exact (not_le_of_gt (L.child_covBy (L.ambientParam R x) a).lt) h
    obtain ⟨z,hz,hzy⟩ := U.exists_child_le_of_lt hxy
    let b := (L.child x).symm ⟨z,hz⟩
    have hb : L.childValue x b = z := congrArg Subtype.val
      ((L.child x).apply_symm_apply ⟨z,hz⟩)
    have hbb : L.childValue (L.ambientParam R x) b ≤ L.ambientParam R y := by
      apply (L.ambientParam_child_above R x b).trans
      apply L.ambientParam_mono R
      rw [hb]
      exact hzy
    have hab := L.childValue_injective (L.ambientParam R x)
      (U.children_eq_of_common_descendant (L.child_covBy _ a)
        (L.child_covBy _ b) h hbb)
    rw [hab,hb]
    exact hzy
  · intro h
    exact (L.ambientParam_child_above R x a).trans (L.ambientParam_mono R h)

/-- Image of an ordinary strong tree under a canonical labelled map. -/
def imageStrong (R Q : StrongSubtree U) : StrongSubtree U where
  carrier := L.ambientParam R '' Q.carrier
  levels := R.levels ∘ Q.levels
  levels_strictMono := R.levels_strictMono.comp Q.levels_strictMono
  root := L.ambientParam R Q.root
  root_mem := ⟨Q.root,Q.root_mem,rfl⟩
  root_level := (L.ambientParam_level R Q.root).trans (congrArg R.levels Q.root_level)
  root_below := by
    rintro _ ⟨x,hx,rfl⟩
    exact L.ambientParam_mono R (Q.root_below x hx)
  carrier_levels := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨k,hk⟩ := Q.carrier_levels x hx
    exact ⟨k,(L.ambientParam_level R x).trans (congrArg R.levels hk)⟩
  predecessor_exists := by
    rintro k _ ⟨x,hx,rfl⟩ hlev
    have hxl := R.levels_strictMono.injective ((L.ambientParam_level R x).symm.trans hlev)
    obtain ⟨p,hp,hpl,hpx⟩ := Q.predecessor_exists k x hx hxl
    exact ⟨L.ambientParam R p,⟨p,hp,rfl⟩,
      (L.ambientParam_level R p).trans (congrArg R.levels hpl),
      L.ambientParam_mono R hpx⟩
  successor_unique := by
    rintro k _ ⟨x,hx,rfl⟩ hlev u hu
    have hxl := R.levels_strictMono.injective ((L.ambientParam_level R x).symm.trans hlev)
    let a := (L.child (L.ambientParam R x)).symm ⟨u,hu⟩
    have ha : L.childValue (L.ambientParam R x) a = u :=
      congrArg Subtype.val ((L.child (L.ambientParam R x)).apply_symm_apply ⟨u,hu⟩)
    obtain ⟨z,hz,huniq⟩ := Q.successor_unique k x hx hxl
      (L.childValue x a) (L.child_covBy x a)
    have hzu : u ≤ L.ambientParam R z := by
      rw [← ha]
      exact (L.ambientParam_direction_iff R x z a).mpr hz.2.2
    refine ⟨L.ambientParam R z,⟨⟨z,hz.1,rfl⟩,
      (L.ambientParam_level R z).trans (congrArg R.levels hz.2.1),hzu⟩,?_⟩
    rintro _ ⟨⟨w,hw,rfl⟩,hwl,hwu⟩
    have hwl' := R.levels_strictMono.injective ((L.ambientParam_level R w).symm.trans hwl)
    have hwa : L.childValue x a ≤ w := by
      apply (L.ambientParam_direction_iff R x w a).mp
      rw [ha]
      exact hwu
    exact congrArg (L.ambientParam R) (huniq w ⟨hw,hwl',hwa⟩)

/-- A map into a strong tree with the prescribed source ranks and
child directions is its canonical parametrization. -/
theorem ambientParam_unique (R : StrongSubtree U) (f : U → U)
    (hm : ∀ x, f x ∈ R.carrier)
    (hl : ∀ x, U.level (f x) = R.levels (U.level x))
    (hc : ∀ x a, L.childValue (f x) a ≤ f (L.childValue x a)) :
    f = L.ambientParam R := by
  funext x
  have aux : ∀ n : ℕ, ∀ x : U, U.level x = n → f x = L.ambientParam R x := by
    intro n
    induction n with
    | zero =>
        intro x hx
        have h₁ := U.eq_of_le_of_level_eq (R.root_below (f x) (hm x))
          (R.root_level.trans (by simpa only [hx] using (hl x).symm))
        have h₂ := U.eq_of_le_of_level_eq
          (R.root_below (L.ambientParam R x) (L.ambientParam_mem R x))
          (R.root_level.trans (by simpa only [hx] using (L.ambientParam_level R x).symm))
        exact h₁.symm.trans h₂
    | succ n ih =>
        intro x hx
        have hxne : x ≠ (⊥ : U) := by
          intro he
          rw [he,U.level_root] at hx
          omega
        have hp : Order.pred x ⋖ x :=
          Order.pred_covBy_of_not_isMin ((not_isMin_iff_ne_bot).mpr hxne)
        have hpl : U.level (Order.pred x) = n := by
          have h := U.level_covBy hp
          omega
        let a := (L.child (Order.pred x)).symm ⟨x,hp⟩
        have ha : L.childValue (Order.pred x) a = x :=
          congrArg Subtype.val ((L.child (Order.pred x)).apply_symm_apply ⟨x,hp⟩)
        have he := ih (Order.pred x) hpl
        have hparent : U.level (f (Order.pred x)) = R.levels n := by
          rw [hl,hpl]
        have hf : L.childValue (f (Order.pred x)) a ≤ f x := by
          have hh := hc (Order.pred x) a
          rwa [ha] at hh
        have hg : L.childValue (f (Order.pred x)) a ≤ L.ambientParam R x := by
          rw [he]
          have hh := L.ambientParam_child_above R (Order.pred x) a
          rwa [ha] at hh
        obtain ⟨z,hz,hu⟩ := R.successor_unique n _ (hm _) hparent
          (L.childValue (f (Order.pred x)) a) (L.child_covBy _ a)
        exact (hu _ ⟨hm x,by rw [hl,hx],hf⟩).trans
          (hu _ ⟨L.ambientParam_mem R x,by rw [L.ambientParam_level,hx],hg⟩).symm
  exact aux (U.level x) x rfl

/-- Composition at different selected levels, not just the
equal-source-height coherence of the level equivalences. -/
theorem ambientParam_imageStrong (R Q : StrongSubtree U) :
    L.ambientParam (L.imageStrong R Q) =
      L.ambientParam R ∘ L.ambientParam Q := by
  symm
  apply L.ambientParam_unique
  · intro x
    exact ⟨L.ambientParam Q x,L.ambientParam_mem Q x,rfl⟩
  · intro x
    change U.level (L.ambientParam R (L.ambientParam Q x)) =
      R.levels (Q.levels (U.level x))
    rw [L.ambientParam_level,L.ambientParam_level]
  · intro x a
    change L.childValue (L.ambientParam R (L.ambientParam Q x)) a ≤
      L.ambientParam R (L.ambientParam Q (L.childValue x a))
    exact (L.ambientParam_direction_iff R _ _ a).mpr
      (L.ambientParam_child_above Q x a)

/-- Finite rigidity of canonical restrictions. -/
theorem ambientParam_prefix_congr (R Q : StrongSubtree U) (k : ℕ)
    (h : r k R = r k Q) :
    ∀ x : U, U.level x < k → L.ambientParam R x = L.ambientParam Q x := by
  have hfront (j : ℕ) (hj : j < k) : R.sourceLevel j = Q.sourceLevel j := by
    exact (maxLevel_r_succ R j).symm.trans
      ((congrArg maxLevel (r_coherent_le R Q k h (j+1) (Nat.succ_le_of_lt hj))).trans
        (maxLevel_r_succ Q j))
  have aux : ∀ n : ℕ, n < k → ∀ x : U, U.level x = n →
      L.ambientParam R x = L.ambientParam Q x := by
    intro n
    induction n with
    | zero =>
        intro hn x hx
        have hR : L.ambientParam R x ∈ R.sourceLevel 0 :=
          ⟨L.ambientParam_mem R x,by rw [L.ambientParam_level,hx]⟩
        have hQ : L.ambientParam Q x ∈ R.sourceLevel 0 := by
          rw [hfront 0 hn]
          exact ⟨L.ambientParam_mem Q x,by rw [L.ambientParam_level,hx]⟩
        rw [R.sourceLevel_zero_eq_singleton] at hR hQ
        exact (show L.ambientParam R x = R.root from hR).trans
          (show L.ambientParam Q x = R.root from hQ).symm
    | succ n ih =>
        intro hn x hx
        have hxne : x ≠ (⊥ : U) := by
          intro he
          rw [he,U.level_root] at hx
          omega
        have hp : Order.pred x ⋖ x :=
          Order.pred_covBy_of_not_isMin ((not_isMin_iff_ne_bot).mpr hxne)
        have hpl : U.level (Order.pred x) = n := by
          have h' := U.level_covBy hp
          omega
        let a := (L.child (Order.pred x)).symm ⟨x,hp⟩
        have ha : L.childValue (Order.pred x) a = x :=
          congrArg Subtype.val ((L.child (Order.pred x)).apply_symm_apply ⟨x,hp⟩)
        have he := ih (by omega) (Order.pred x) hpl
        have hpR : U.level (L.ambientParam R (Order.pred x)) = R.levels n := by
          rw [L.ambientParam_level,hpl]
        have hR : L.ambientParam R x ∈ R.sourceLevel (n+1) :=
          ⟨L.ambientParam_mem R x,by rw [L.ambientParam_level,hx]⟩
        have hQ : L.ambientParam Q x ∈ R.sourceLevel (n+1) := by
          rw [hfront (n+1) hn]
          exact ⟨L.ambientParam_mem Q x,by rw [L.ambientParam_level,hx]⟩
        have hRa := L.ambientParam_child_above R (Order.pred x) a
        have hQa := L.ambientParam_child_above Q (Order.pred x) a
        rw [ha] at hRa hQa
        rw [← he] at hQa
        obtain ⟨z,hz,hu⟩ := R.successor_unique n _
          (L.ambientParam_mem R _) hpR _ (L.child_covBy _ a)
        exact (hu _ ⟨hR.1,hR.2,hRa⟩).trans
          (hu _ ⟨hQ.1,hQ.2,hQa⟩).symm
  intro x hx
  exact aux (U.level x) hx x rfl

theorem ambientParam_prefix_eq_iff (R Q : StrongSubtree U) (k : ℕ) :
    r k R = r k Q ↔
      ∀ x : U, U.level x < k → L.ambientParam R x = L.ambientParam Q x := by
  constructor
  · exact L.ambientParam_prefix_congr R Q k
  · intro h
    apply FiniteApprox.ext_carrier
    change R.initialPart k = Q.initialPart k
    rw [← L.ambientParam_prefix R k,← L.ambientParam_prefix Q k]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,(h x hx).symm⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x,hx,h x hx⟩

end
end AxiomatizedMilliken.Shape.Labelling
