import RamseySpace.Closed

/-!
# Restriction of approximation systems, finitization and closedness

Restricting an approximation space to nonempty permitted points gives A.1
and inherits A.2. Closedness is inherited when the predicate on points is
determined by finite prefixes. Amalgamation and pigeonhole need separate
proofs; neither is inherited by an arbitrary closed restriction.
-/

namespace AxiomatizedMilliken

universe u v

namespace Ellentuck

variable (A : RamseySpace.ApproximationSystem.{u,v})
    (P : A.Point → Prop)

abbrev Realized (n : ℕ) :=
  {a : A.Approx n // ∃ X : A.Point, P X ∧ A.approx n X = a}

/-- The restriction to permitted infinite objects, with no phantom finite
approximations. -/
def restrict (w : {X : A.Point // P X}) :
    RamseySpace.ApproximationSystem.{u,v} where
  Point := {X : A.Point // P X}
  Approx := Realized A P
  le X Y := A.le X.val Y.val
  le_refl X := A.le_refl X.val
  le_trans hXY hYZ := A.le_trans hXY hYZ
  approx n X := ⟨A.approx n X.val, ⟨X.val, X.property, rfl⟩⟩
  approx_surjective n := by
    rintro ⟨a, X, hX, ha⟩
    refine ⟨⟨X, hX⟩, ?_⟩
    exact Subtype.ext ha
  empty := ⟨A.empty, ⟨w.val, w.property, A.approx_zero w.val⟩⟩
  approx_zero X := Subtype.ext (A.approx_zero X.val)
  separated := by
    intro X Y h
    apply Subtype.ext
    apply A.separated
    intro n
    exact congrArg Subtype.val (h n)
  coherent := by
    intro X Y n h m hmn
    apply Subtype.ext
    exact A.coherent (congrArg Subtype.val h) m hmn


variable (w : {X : A.Point // P X})

/-- Forget the proof of realization, retaining the level. -/
def forgetFinite (a : (restrict A P w).FiniteApprox) : A.FiniteApprox :=
  ⟨a.1, a.2.val⟩

theorem forgetFinite_injective : Function.Injective (forgetFinite A P w) := by
  rintro ⟨n,a⟩ ⟨m,b⟩ he
  change (⟨n,a.val⟩ : A.FiniteApprox) = ⟨m,b.val⟩ at he
  have hnm : n = m := congrArg Sigma.fst he
  subst m
  have hab : a.val = b.val := eq_of_heq (Sigma.mk.inj he).2
  exact congrArg (fun x : Realized A P n =>
    (⟨n,x⟩ : (restrict A P w).FiniteApprox)) (Subtype.ext hab)

/-- A.2 is inherited by restricting the existing finite order.
For the initial-segment clause take the shorter prefix of a permitted
realizer of the rightmost finite approximation. -/
def restrictFinitization (F : RamseySpace.Finitization A) :
    RamseySpace.Finitization (restrict A P w) where
  leFin a b := F.leFin (forgetFinite A P w a) (forgetFinite A P w b)
  leFin_refl a := F.leFin_refl _
  leFin_trans hab hbc := F.leFin_trans hab hbc
  lowerFinite b := by
    change Set.Finite (forgetFinite A P w ⁻¹'
      {a | F.leFin a (forgetFinite A P w b)})
    exact (F.lowerFinite (forgetFinite A P w b)).preimage
      (forgetFinite_injective A P w).injOn
  realizesOrder X Y := F.realizesOrder X.val Y.val
  prefix_leFin := by
    intro n m k a b c hab hbc
    obtain ⟨hnm,X,hXa,hXb⟩ := hab
    have hinit : A.IsInitial a.val b.val :=
      ⟨hnm,X.val,congrArg Subtype.val hXa,congrArg Subtype.val hXb⟩
    change F.leFin ⟨m,b.val⟩ ⟨k,c.val⟩ at hbc
    obtain ⟨j,d,hdc,had⟩ := F.prefix_leFin hinit hbc
    obtain ⟨Y,hYP,hYc⟩ := c.property
    have hdc' : A.IsInitial d (A.approx k Y) := by
      rw [hYc]
      exact hdc
    have hd : d = A.approx j Y := A.isInitial_left_eq_of_right_point hdc'
    refine ⟨j,(restrict A P w).approx j ⟨Y,hYP⟩,?_,?_⟩
    · exact ⟨hdc.1,⟨Y,hYP⟩,rfl,Subtype.ext hYc⟩
    · change F.leFin ⟨n,a.val⟩ ⟨j,A.approx j Y⟩
      rw [← hd]
      exact had

/-- A closed predicate on the ordinary point space gives closedness
of the restricted approximation-code image. The hypothesis is the
finite-prefix formulation of relative closedness. -/
theorem restrictClosed (hA : A.IsMetricallyClosed)
    (hP : ∀ X : A.Point, (∀ n, ∃ Y : A.Point,
      P Y ∧ A.approx n Y = A.approx n X) → P X) :
    (restrict A P w).IsMetricallyClosed := by
  intro c hc
  let c₀ : A.ApproximationCode := fun n => (c n).val
  have hprefix : ∀ N, A.PrefixRealizable c₀ N := by
    intro N
    obtain ⟨Y,hY⟩ := hc N
    exact ⟨Y.val,fun n hn => congrArg Subtype.val (hY n hn)⟩
  obtain ⟨X,hX⟩ := hA c₀ hprefix
  have hPX : P X := by
    apply hP X
    intro n
    obtain ⟨Y,hY⟩ := hc n
    exact ⟨Y.val,Y.property,(congrArg Subtype.val (hY n le_rfl)).trans
      (hX n).symm⟩
  exact ⟨⟨X,hPX⟩,fun n => Subtype.ext (hX n)⟩

end Ellentuck
end AxiomatizedMilliken
