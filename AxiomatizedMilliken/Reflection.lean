import AxiomatizedMilliken.ReflectionGeometry
import AxiomatizedMilliken.RefinementDensity

/-!
# Reflection of synchronized safe refinements

All dimensions, including zero, use the explicit selected-level
inclusion. The geometric inverse is the preimage under the
intrinsic value map. The safe root and gap tests reflect by suffix
restriction and the already checked boring-interval equivalence.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section
namespace Refinement
variable {d : ℕ} {S : System d} (R Q : S.SafeStrong)
    (h : Q.Refines R)

def pullIndices (k : ℕ) : ℕ :=
  Classical.choose (h.1 (show Q.levels k ∈ Set.range Q.levels from ⟨k,rfl⟩))

theorem pullIndices_spec (k : ℕ) :
    R.levels (pullIndices R Q h k) = Q.levels k :=
  Classical.choose_spec (h.1 (show Q.levels k ∈ Set.range Q.levels from ⟨k,rfl⟩))

theorem pullIndices_strict : StrictMono (pullIndices R Q h) := by
  intro j k hj
  by_contra hn
  have hh := R.strict.monotone (Nat.le_of_not_gt hn)
  rw [pullIndices_spec R Q h k, pullIndices_spec R Q h j] at hh
  exact (not_le_of_gt (Q.strict hj)) hh

def pulledRows (i : Fin d) : StrongSubtree ((forest R).tree i) :=
  pullStrong R i (Q.strong i) (h.2 i) (pullIndices R Q h)
    (pullIndices_strict R Q h)
    (fun k => (congrFun (Q.synchronized i) k).trans (pullIndices_spec R Q h k).symm)

theorem pulledRows_frontier (k : ℕ) :
    decodeNode R '' (system R).selectedNodes (pulledRows R Q h) (pullIndices R Q h k) =
      S.selectedNodes Q.strong (R.levels (pullIndices R Q h k)) := by
  ext z
  rcases z with ⟨i,z⟩
  constructor
  · rintro ⟨⟨j,x⟩,hx,he⟩
    have hij : j = i := congrArg Sigma.fst he
    subst j
    have hd : decode R i x = z := eq_of_heq (Sigma.mk.inj he).2
    change nodeValue R i x.val ∈ (Q.strong i).carrier at hx
    have hv : nodeValue R i x.val = z.val :=
      (nodeValue_decode R i x).trans (congrArg (fun u => u.val) hd)
    change z.val ∈ (Q.strong i).carrier
    rw [← hv]
    exact hx
  · intro hz
    let x := encode R i z (h.2 i hz)
    have hd : decode R i x = z := decode_encode R i z (h.2 i hz)
    have hv : nodeValue R i x.val = z.val :=
      (nodeValue_decode R i x).trans (congrArg (fun u => u.val) hd)
    refine ⟨⟨i,x⟩,?_,?_⟩
    · change nodeValue R i x.val ∈ (Q.strong i).carrier
      rw [hv]
      exact hz
    · exact congrArg (fun u : AtLevel (S.forest.tree i) _ => (⟨i,u⟩ : S.forest.Node _)) hd

def pull : (system R).SafeStrong where
  levels := pullIndices R Q h
  strict := pullIndices_strict R Q h
  strong := pulledRows R Q h
  synchronized := fun _ => rfl
  root_boring := by
    apply (boringInterval_iff R (n := 0) _).mpr
    rw [pulledRows_frontier R Q h 0]
    apply S.interval_suffix (Nat.zero_le (R.levels 0))
    have e := pullIndices_spec R Q h 0
    exact (congrArg (fun l : ℕ =>
      S.BoringInterval 0 (S.selectedNodes Q.strong l)) e).mpr Q.root_boring
  gaps_boring := by
    intro k
    apply (boringInterval_iff R (n := pullIndices R Q h k + 1) _).mpr
    rw [pulledRows_frontier R Q h (k+1)]
    have e : Q.levels k + 1 ≤ R.levels (pullIndices R Q h k + 1) := by
      rw [← pullIndices_spec R Q h k]
      exact Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self _))
    apply S.interval_suffix e
    exact (congrArg (fun l : ℕ =>
      S.BoringInterval (Q.levels k+1) (S.selectedNodes Q.strong l))
      (pullIndices_spec R Q h (k+1))).mpr (Q.gaps_boring k)

theorem compose_pull_carrier (i : Fin d) :
    ((compose R (pull R Q h)).strong i).carrier = (Q.strong i).carrier := by
  change nodeValue R i '' (nodeValue R i ⁻¹' (Q.strong i).carrier) = _
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hz
    obtain ⟨x,hx⟩ := exists_nodeValue R i z (h.2 i hz)
    refine ⟨x,?_,hx⟩
    change nodeValue R i x ∈ (Q.strong i).carrier
    rw [hx]
    exact hz

theorem compose_pull_levels :
    (compose R (pull R Q h)).levels = Q.levels :=
  funext (pullIndices_spec R Q h)

end Refinement
end
end AxiomatizedMilliken
