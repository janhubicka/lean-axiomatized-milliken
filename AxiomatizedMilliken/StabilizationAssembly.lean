import AxiomatizedMilliken.RefinementDensity
import AxiomatizedMilliken.SectionMatrix
import AxiomatizedMilliken.InductionAssembly

/-!
# Remaining stabilization interface

The whole dimension induction reduces to the preliminary stabilization
theorem (track D06). This file makes that dependency explicit: it is
a conditional proof, not a new axiom or an unconditional validation
claim. The lower-dimensional induction hypothesis is passed into
the stabilization construction, not assumed as an independent result.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree

def StabilizationStep : Prop :=
  ∀ k : ℕ,
    (∀ d : ℕ, ∀ S : System d, S.profiled.card = k → S.DenseMatrixProperty) →
    ∀ d : ℕ, ∀ S : System d, S.profiled.card = k + 1 →
      ∀ star : Fin d, star ∈ S.profiled →
        ∀ q : ℕ, ∀ colour : S.LevelTuple → Fin (q + 1),
          ∃ R : S.SafeStrong,
            (Refinement.system R).Stabilized star (Refinement.pullColour R colour)

theorem dimensionStep_of_stabilization (hstab : StabilizationStep) :
    DimensionStep := by
  intro k ih d S hk q colour
  have hpos : 0 < S.profiled.card := by omega
  obtain ⟨star, hstar⟩ := Finset.card_pos.mp hpos
  obtain ⟨R, hR⟩ := hstab k ih d S hk star hstar q colour
  have hs : star ∈ (Refinement.system R).profiled := hstar
  have hcard := Section.profiled_card (Refinement.system R) star hs
  change (Section.system (Refinement.system R) star).profiled.card + 1 =
    S.profiled.card at hcard
  have hred : (Section.system (Refinement.system R) star).DenseMatrixProperty :=
    ih d (Section.system (Refinement.system R) star) (by omega)
  obtain ⟨r, eta, c, ha, hd⟩ :=
    Section.dense_of_stabilized (Refinement.system R) star
      (Refinement.pullColour R colour) hR hred
  exact ⟨R.levels r, Refinement.decodeTuple R eta, c,
    (Refinement.admissible_iff R eta).mp ha,
    Refinement.denseSome_transport R colour eta c (hd (r + 1) (Nat.le_succ r))⟩

/-- Once the remaining stabilization step is proved, this theorem
gives the unrestricted-dimension main dense-matrix statement. -/
theorem denseMatrix_of_stabilization (hstab : StabilizationStep) :
    ∀ d : ℕ, ∀ S : System d, S.DenseMatrixProperty :=
  denseMatrix_of_dimensionStep (dimensionStep_of_stabilization hstab)

end AxiomatizedMilliken
