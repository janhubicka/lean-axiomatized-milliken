import AxiomatizedMilliken.Density
import AxiomatizedMilliken.LiftCompletion
import AxiomatizedMilliken.Spectator

/-!
# Finite synchronization of protected sections

Once a section has been protected, arbitrary extensions in the other
rows and literal zero extensions in its spectator row preserve its
colour on admissible cells. Process the ORIGINAL finite set of
spectator demands, retaining their indices under every lift.

This proof does not use response tables or the stabilization
construction. Its only remaining input is the protected one-section
property proved by those constructions.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree

namespace System

variable {d : ℕ} (S : System d) (star : Fin d)

def ProtectedColour {q n : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (c : Fin (q + 1)) (x : S.forest.Tuple n) : Prop :=
  ∀ (H : ℕ) (hn : n ≤ H) (y : S.forest.Tuple H),
    (∀ i, (x i).val ≤ (y i).val) →
    y star = S.forest.zeroTo star hn (x star) →
    S.Admissible y → colour ⟨H, y⟩ = c

theorem protected_now {q n : ℕ} {colour : S.LevelTuple → Fin (q + 1)}
    {c : Fin (q + 1)} {x : S.forest.Tuple n}
    (hp : S.ProtectedColour star colour c x) (hx : S.Admissible x) :
    colour ⟨n, x⟩ = c :=
  hp n le_rfl x (fun _ => le_rfl) (S.forest.zeroTo_self star (x star)).symm hx

theorem protected_extension {q n H : ℕ} {colour : S.LevelTuple → Fin (q + 1)}
    {c : Fin (q + 1)} {x : S.forest.Tuple n} {y : S.forest.Tuple H}
    (hp : S.ProtectedColour star colour c x) (hn : n ≤ H)
    (he : ∀ i, (x i).val ≤ (y i).val)
    (hz : y star = S.forest.zeroTo star hn (x star)) :
    S.ProtectedColour star colour c y := by
  intro K hK z hyz hzK ha
  apply hp K (hn.trans hK) z (fun i => (he i).trans (hyz i)) _ ha
  exact hzK.trans ((congrArg (S.forest.zeroTo star hK) hz).trans
    (S.forest.zeroTo_comp star hn hK (x star)))

/-- Stabilization in the intrinsic system, in a form that does not
require a separate type for the front tuple. -/
def Stabilized {q : ℕ} (colour : S.LevelTuple → Fin (q + 1)) : Prop :=
  ∀ (n H : ℕ) (hn : n < H)
    (v : AtLevel (S.forest.tree star) n) (x : S.forest.Tuple H),
    x star = S.forest.zeroTo star hn.le v →
    S.Admissible x →
    colour ⟨H, x⟩ =
      colour ⟨n + 1, fun i => AtLevel.ancestor (S.forest.tree i)
        (Nat.succ_le_of_lt hn) (x i)⟩

/-- The extra all-zero step protects the colour for arbitrary later
front continuations. This is the only use of preliminary stabilization
in the finite synchronization proof. -/
theorem protected_zeroStep {q n : ℕ}
    {colour : S.LevelTuple → Fin (q + 1)} (hs : S.Stabilized star colour)
    (x : S.forest.Tuple n) (c : Fin (q + 1))
    (hc : colour ⟨n + 1, fun i => S.forest.zeroStep i (x i)⟩ = c) :
    S.ProtectedColour star colour c (fun i => S.forest.zeroStep i (x i)) := by
  intro H hH y hy hz ha
  have hn : n < H := (Nat.lt_succ_self n).trans_le hH
  have hzero : y star = S.forest.zeroTo star hn.le (x star) := by
    calc
      y star = S.forest.zeroTo star hH (S.forest.zeroStep star (x star)) := hz
      _ = S.forest.zeroTo star hH (S.forest.zeroTo star (Nat.le_succ n) (x star)) :=
        congrArg (S.forest.zeroTo star hH) (by
          rw [S.forest.zeroTo_succ star (le_refl n), Forest.zeroTo_self])
      _ = S.forest.zeroTo star hn.le (x star) :=
        S.forest.zeroTo_comp star (Nat.le_succ n) hH _
  have hprefix : (fun i => AtLevel.ancestor (S.forest.tree i)
      (Nat.succ_le_of_lt hn) (y i)) = fun i => S.forest.zeroStep i (x i) := by
    funext i
    exact AtLevel.ancestor_eq_of_le _ _ _ _ (hy i)
  calc
    colour ⟨H, y⟩ = colour ⟨n + 1, fun i =>
      AtLevel.ancestor (S.forest.tree i) (Nat.succ_le_of_lt hn) (y i)⟩ :=
      hs n H hn (x star) y hzero ha
    _ = c := by rw [hprefix]; exact hc

/-- A one-section lift must protect all cells with the selected
spectator and zero-extend all other spectators. Demands need not
form complete cones, but must lie above the same localized roots.
This is an explicit hypothesis, not an additional axiom.
-/
def ProtectedSections {q r : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (eta : S.forest.Tuple r) (c : Fin (q + 1)) : Prop :=
  ∀ (n : ℕ), r ≤ n → ∀ X : S.Demands n,
    (∀ i, X i ⊆ S.coneDemands eta n i) →
    ∀ v : {a // a ∈ X star}, S.Neutral star v.val →
      ∃ (H : ℕ) (hH : n < H), ∃ L : S.Lift X H,
        (∀ w : {a // a ∈ X star}, w ≠ v →
          L.map star w = S.forest.zeroTo star hH.le w.val) ∧
        ∀ x : (i : Fin d) → {a // a ∈ X i},
          x star = v → S.Admissible (Lift.oldTuple (S := S) (X := X) x) →
            S.ProtectedColour star colour c (L.newTuple x)

/-- Simultaneously protect every legal cell using the spectators in
a finite subset of the ORIGINAL demands. The current spectator
frontier is reindexed through the injective lift.
-/
theorem protect_finset {q r n : ℕ}
    {colour : S.LevelTuple → Fin (q + 1)}
    {eta : S.forest.Tuple r} {c : Fin (q + 1)}
    (hs : S.ProtectedSections star colour eta c)
    (hr : r ≤ n) (X : S.Demands n)
    (hX : ∀ i, X i ⊆ S.coneDemands eta n i)
    (P : Finset {a // a ∈ X star}) :
    ∃ (H : ℕ) (hH : n < H), ∃ L : S.Lift X H,
      ∀ x : (i : Fin d) → {a // a ∈ X i},
        x star ∈ P → S.Admissible (Lift.oldTuple (S := S) (X := X) x) →
          S.ProtectedColour star colour c (L.newTuple x) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
      refine ⟨n + 1, Nat.lt_succ_self n, S.zeroLift (Nat.le_succ n) X, ?_⟩
      intro x hx _
      simp at hx
  | @insert a P ha ih =>
      obtain ⟨H, hnH, L, hL⟩ := ih
      let v : {b // b ∈ L.imageDemands star} := ⟨L.map star a, ⟨a, rfl⟩⟩
      have habove : ∀ i, L.imageDemands i ⊆ S.coneDemands eta H i := by
        intro i z hz
        obtain ⟨x, rfl⟩ := hz
        exact (hX i x.property).trans (L.extends_node i x)
      by_cases hv : S.Neutral star v.val
      · obtain ⟨K, hHK, M, hzero, hM⟩ :=
          hs H (hr.trans hnH.le) L.imageDemands habove v hv
        let N := L.follow hnH.le hHK.le M
        refine ⟨K, hnH.trans hHK, N, ?_⟩
        intro x hx hlegal
        let y := L.imageCell x
        have hy : S.Admissible (Lift.oldTuple (S := S) (X := L.imageDemands) y) :=
          (L.admissible_iff hnH.le x).mpr hlegal
        have hNy : N.newTuple x = M.newTuple y := rfl
        rw [hNy]
        by_cases hxa : x star = a
        · have hey : y star = v := by
            apply Subtype.ext
            change L.map star (x star) = L.map star a
            rw [hxa]
          exact hM y hey hy
        · have hxP : x star ∈ P := (Finset.mem_insert.mp hx).resolve_left hxa
          have hp := hL x hxP hlegal
          have hyv : y star ≠ v := by
            intro he
            apply hxa
            apply L.map_injective hnH.le star
            exact congrArg Subtype.val he
          apply S.protected_extension star hp hHK.le
          · intro i
            exact M.extends_node i (y i)
          · exact hzero (y star) hyv
      · refine ⟨H, hnH, L, ?_⟩
        intro x hx hlegal
        rcases Finset.mem_insert.mp hx with he | hmem
        · have hnew := (L.admissible_iff hnH.le x).mpr hlegal
          have hneu := S.admissible_neutral star (L.newTuple x) hnew
          apply False.elim
          apply hv
          change S.Neutral star (L.map star a)
          change S.Neutral star (L.map star (x star)) at hneu
          rwa [he] at hneu
        · exact hL x hmem hlegal

/-- All complete demand levels can be homogenized once the one-section
property holds. The initial zero lift ensures a strictly later target
even without a separate nonemptiness argument for neutral spectators.
-/
theorem denseSome_of_protectedSections {q r : ℕ}
    {colour : S.LevelTuple → Fin (q + 1)}
    {eta : S.forest.Tuple r} {c : Fin (q + 1)}
    (hs : S.ProtectedSections star colour eta c) (n : ℕ) (hr : r ≤ n) :
    S.DenseSome colour eta c n := by
  classical
  let X := S.coneDemands eta n
  letI : Fintype {a // a ∈ X star} := Fintype.ofFinite _
  obtain ⟨H, hH, L, hL⟩ := S.protect_finset star hs hr X
    (fun _ => Set.Subset.rfl) (Finset.univ : Finset {a // a ∈ X star})
  refine ⟨H, hH, L, ?_⟩
  intro x hx
  exact S.protected_now star (hL x (Finset.mem_univ _) hx)
    ((L.admissible_iff hH.le x).mpr hx)

end System
end AxiomatizedMilliken
