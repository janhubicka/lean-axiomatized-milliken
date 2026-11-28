import RamseySpace.Basic

/-!
# Future Ellentuck interface: the A.1 restriction construction

No abstract Ramsey-space axiom is assumed for boring trees. Restricting an
existing approximation space to nonempty permitted points gives A.1, with
exactly the realized permitted approximations. A.2, A.3, A.4 and closedness
are separate obligations. This generic construction will be instantiated
with the boring strong-subtree space after the finite theorem is proved.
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

end Ellentuck
end AxiomatizedMilliken
