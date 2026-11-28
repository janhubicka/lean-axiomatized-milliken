import AxiomatizedMilliken.ConeSystem
import AxiomatizedMilliken.EndpointLift

/-!
# Decoded cone frontiers give actual completed ambient lifts

For a synchronized safe family in finitely many disjoint cones,
decode each selected frontier. Its ancestor projection at the
mandatory child level is injective, so it uniquely specifies a
safe lift on its active old demands. All unused demands may then
be extended by zeros. This is the main local operation for grafting.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Cone
variable {d e m : ℕ} (S : System d) (roots : Fin e → S.forest.Node m)
    (R : (system S roots).SafeStrong)

def frontier (k : ℕ) : Set (S.forest.Node (m + R.levels k)) :=
  decodeNode S.forest roots '' (system S roots).selectedNodes R.strong (R.levels k)

theorem root_boring : S.BoringInterval m (frontier S roots R 0) :=
  (boringInterval_iff S roots (n := 0) _).mp R.root_boring

theorem gap_boring (k : ℕ) :
    S.BoringInterval (m + R.levels k + 1) (frontier S roots R (k + 1)) :=
  (boringInterval_iff S roots (n := R.levels k + 1) _).mp (R.gaps_boring k)

/-- Descendant injectivity survives merging the coordinate tags of
different cones, because the roots themselves are distinct. -/
theorem image_ancestor_injective {n H : ℕ} (hn : n ≤ H)
    (hr : Function.Injective roots) (X : Set ((forest S.forest roots).Node H))
    (hi : Set.InjOn ((forest S.forest roots).ancestor hn) X) :
    Set.InjOn (S.forest.ancestor (Nat.add_le_add_left hn m))
      (decodeNode S.forest roots '' X) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ he
  have hd : decodeNode S.forest roots ((forest S.forest roots).ancestor hn x) =
      decodeNode S.forest roots ((forest S.forest roots).ancestor hn y) :=
    (decodeNode_ancestor S.forest roots hn x).trans
      (he.trans (decodeNode_ancestor S.forest roots hn y).symm)
  exact congrArg (decodeNode S.forest roots)
    (hi hx hy (decodeNode_injective S.forest roots hr hd))

theorem root_injective (hr : Function.Injective roots) :
    Set.InjOn (S.forest.ancestor (show m ≤ m + R.levels 0 by omega))
      (frontier S roots R 0) :=
  image_ancestor_injective S roots (Nat.zero_le (R.levels 0)) hr _
    ((system S roots).strongRoot_ancestor_injective R)

theorem gap_injective (hr : Function.Injective roots) (k : ℕ) :
    Set.InjOn (S.forest.ancestor
      (show m + R.levels k + 1 ≤ m + R.levels (k + 1) by
        have h : R.levels k < R.levels (k + 1) := R.strict (Nat.lt_succ_self k)
        omega)) (frontier S roots R (k + 1)) :=
  image_ancestor_injective S roots
    (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self k))) hr _
    ((system S roots).strongFrontier_ancestor_injective R k)

/-- First completed lift of the localized cone system. -/
def rootLift : S.Lift (n := m) (fun _ => Set.univ) (m + R.levels 0) :=
  S.fullEndpointLift (n := m) (by omega) _ (root_boring S roots R)

/-- Subsequent completed lift of the localized cone system. -/
def gapLift (k : ℕ) : S.Lift (n := m + R.levels k + 1) (fun _ => Set.univ)
    (m + R.levels (k + 1)) :=
  S.fullEndpointLift (by have h : R.levels k < R.levels (k + 1) := R.strict (Nat.lt_succ_self k); omega)
    _ (gap_boring S roots R k)

theorem rootLift_exact (hr : Function.Injective roots)
    (i : Fin d) (y : AtLevel (S.forest.tree i) (m + R.levels 0))
    (hy : (⟨i, y⟩ : S.forest.Node (m + R.levels 0)) ∈ frontier S roots R 0) :
    (rootLift S roots R).map i ⟨AtLevel.ancestor (S.forest.tree i)
      (show m ≤ m + R.levels 0 by omega) y, Set.mem_univ _⟩ = y :=
  S.fullEndpointLift_exact _ _ _ (root_injective S roots R hr) i y hy

theorem gapLift_exact (hr : Function.Injective roots) (k : ℕ)
    (i : Fin d) (y : AtLevel (S.forest.tree i) (m + R.levels (k + 1)))
    (hy : (⟨i, y⟩ : S.forest.Node (m + R.levels (k + 1))) ∈ frontier S roots R (k + 1)) :
    (gapLift S roots R k).map i ⟨AtLevel.ancestor (S.forest.tree i)
      (show m + R.levels k + 1 ≤ m + R.levels (k + 1) by
        have h : R.levels k < R.levels (k + 1) := R.strict (Nat.lt_succ_self k); omega) y, Set.mem_univ _⟩ = y :=
  S.fullEndpointLift_exact _ _ _ (gap_injective S roots R hr k) i y hy

end Cone
end
end AxiomatizedMilliken
