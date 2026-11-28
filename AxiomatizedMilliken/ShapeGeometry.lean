import AxiomatizedMilliken.Tree
import Milliken.AmbientChild
import Milliken.GeneralTree.ThinningStrong

/-!
# Canonical parametrizations of uniformly labelled trees

For this corollary alone, choose a common alphabet of child labels.
The full word tree has this labelling. No such hypothesis occurs
in the dense-matrix or Milliken theorem.

The essential finite geometry is a bijection between the next
selected frontier and pairs consisting of a selected parent and
a letter. The same bijection exists for the ambient identity tree.
Taking their successive composites yields the canonical levelwise
parametrization, with no appeal to a partition theorem.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Shape

structure Labelling (U : AmbientTree) (α : Type) where
  child : ∀ x : U, α ≃ ChildIndex U x

namespace Labelling

variable {U : AmbientTree} {α : Type} (L : Labelling U α)

def childValue (x : U) (a : α) : U := (L.child x a).val

theorem child_covBy (x : U) (a : α) : x ⋖ L.childValue x a :=
  (L.child x a).property

theorem childValue_injective (x : U) : Function.Injective (L.childValue x) := by
  intro a b h
  exact (L.child x).injective (Subtype.ext h)

abbrev Frontier (R : StrongSubtree U) (n : ℕ) := {x : U // x ∈ R.sourceLevel n}

/-- The unique next selected node over the indicated letter. -/
def next (R : StrongSubtree U) (n : ℕ) (x : Frontier R n) (a : α) :
    Frontier R (n+1) :=
  let h := R.successor_unique n x.val x.property.1 x.property.2
    (L.childValue x.val a) (L.child_covBy x.val a)
  ⟨Classical.choose h, (Classical.choose_spec h).1.1, (Classical.choose_spec h).1.2.1⟩

theorem next_above (R : StrongSubtree U) (n : ℕ) (x : Frontier R n) (a : α) :
    L.childValue x.val a ≤ (L.next R n x a).val :=
  (Classical.choose_spec (R.successor_unique n x.val x.property.1 x.property.2
    (L.childValue x.val a) (L.child_covBy x.val a))).1.2.2

theorem next_eq_of_above (R : StrongSubtree U) (n : ℕ) (x : Frontier R n)
    (a : α) (z : Frontier R (n+1)) (hz : L.childValue x.val a ≤ z.val) :
    L.next R n x a = z := by
  apply Subtype.ext
  exact ((Classical.choose_spec (R.successor_unique n x.val x.property.1 x.property.2
    (L.childValue x.val a) (L.child_covBy x.val a))).2 z.val
    ⟨z.property.1,z.property.2,hz⟩).symm

theorem next_bijective (R : StrongSubtree U) (n : ℕ) :
    Function.Bijective (fun p : Frontier R n × α => L.next R n p.1 p.2) := by
  constructor
  · rintro ⟨x,a⟩ ⟨y,b⟩ h
    have hx : x.val ≤ (L.next R n x a).val :=
      (L.child_covBy x.val a).le.trans (L.next_above R n x a)
    have hy : y.val ≤ (L.next R n x a).val := by
      change L.next R n x a = L.next R n y b at h
      rw [h]
      exact (L.child_covBy y.val b).le.trans (L.next_above R n y b)
    have hxy : x.val = y.val :=
      U.eq_of_common_descendant_of_level_eq hx hy (x.property.2.trans y.property.2.symm)
    have hsub : x = y := Subtype.ext hxy
    subst y
    have ha : L.childValue x.val a ≤ (L.next R n x a).val := L.next_above R n x a
    have hb : L.childValue x.val b ≤ (L.next R n x a).val := by
      change L.next R n x a = L.next R n x b at h
      rw [h]
      exact L.next_above R n x b
    have hab : a = b := L.childValue_injective x.val
      (U.children_eq_of_common_descendant (L.child_covBy x.val a)
        (L.child_covBy x.val b) ha hb)
    subst b
    rfl
  · intro z
    obtain ⟨p,hp,hpl,hpz⟩ := R.predecessor_exists n z.val z.property.1 z.property.2
    let x : Frontier R n := ⟨p,hp,hpl⟩
    have hlt : p < z.val := by
      apply lt_of_le_of_ne hpz
      intro he
      have hh : R.levels n < R.levels (n+1) := R.levels_strictMono (Nat.lt_succ_self n)
      rw [he,z.property.2] at hpl
      omega
    obtain ⟨u,hu,huz⟩ := U.exists_child_le_of_lt hlt
    let a := (L.child p).symm ⟨u,hu⟩
    have he : L.childValue p a = u :=
      congrArg Subtype.val ((L.child p).apply_symm_apply ⟨u,hu⟩)
    refine ⟨(x,a),L.next_eq_of_above R n x a z ?_⟩
    change L.childValue p a ≤ z.val
    rw [he]
    exact huz

def nextEquiv (R : StrongSubtree U) (n : ℕ) :
    Frontier R n × α ≃ Frontier R (n+1) :=
  Equiv.ofBijective _ (L.next_bijective R n)

theorem nextEquiv_apply (R : StrongSubtree U) (n : ℕ) (x : Frontier R n) (a : α) :
    L.nextEquiv R n (x,a) = L.next R n x a := rfl

/-- The root level consists of precisely the selected root. -/
def rootEquiv (R Q : StrongSubtree U) : Frontier R 0 ≃ Frontier Q 0 where
  toFun _ := ⟨Q.root,Q.root_mem,Q.root_level⟩
  invFun _ := ⟨R.root,R.root_mem,R.root_level⟩
  left_inv x := by
    apply Subtype.ext
    exact U.eq_of_le_of_level_eq (R.root_below x.val x.property.1)
      (R.root_level.trans x.property.2.symm)
  right_inv x := by
    apply Subtype.ext
    exact U.eq_of_le_of_level_eq (Q.root_below x.val x.property.1)
      (Q.root_level.trans x.property.2.symm)

/-- Canonical letter-preserving bijections between the source levels
of any two strong subtrees of a uniformly labelled ambient tree. -/
def levelEquiv (L : Labelling U α) (R Q : StrongSubtree U) :
    (n : ℕ) → Frontier R n ≃ Frontier Q n
  | 0 => rootEquiv R Q
  | n+1 => (L.nextEquiv R n).symm.trans
      (((levelEquiv L R Q n).prodCongr (Equiv.refl α)).trans (L.nextEquiv Q n))

theorem levelEquiv_next (R Q : StrongSubtree U) (n : ℕ)
    (x : Frontier R n) (a : α) :
    L.levelEquiv R Q (n+1) (L.next R n x a) =
      L.next Q n (L.levelEquiv R Q n x) a := by
  change L.nextEquiv Q n
    (((L.levelEquiv R Q n).prodCongr (Equiv.refl α))
      ((L.nextEquiv R n).symm (L.nextEquiv R n (x,a)))) = _
  rw [(L.nextEquiv R n).symm_apply_apply]
  rfl

/-- The canonical identification depends only on the two endpoint
frontiers, not on the intermediate parametrization. -/
theorem levelEquiv_trans (R Q P : StrongSubtree U) (n : ℕ) :
    ∀ x : Frontier R n,
      L.levelEquiv Q P n (L.levelEquiv R Q n x) =
        L.levelEquiv R P n x := by
  induction n with
  | zero =>
      intro x
      rfl
  | succ n ih =>
      intro x
      obtain ⟨⟨y,a⟩,he⟩ := (L.next_bijective R n).2 x
      change L.next R n y a = x at he
      subst x
      rw [L.levelEquiv_next R Q, L.levelEquiv_next Q P,
        L.levelEquiv_next R P, ih y]

theorem levelEquiv_self (R : StrongSubtree U) (n : ℕ) (x : Frontier R n) :
    L.levelEquiv R R n x = x :=
  (L.levelEquiv R R n).injective (L.levelEquiv_trans R R R n x)

def ambientParam (R : StrongSubtree U) (x : U) : U :=
  (L.levelEquiv (identityStrongSubtree U) R (U.level x)
    ⟨x,Set.mem_univ _,rfl⟩).val

theorem ambientParam_identity (x : U) :
    L.ambientParam (identityStrongSubtree U) x = x := by
  unfold ambientParam
  rw [L.levelEquiv_self]

theorem ambientParam_level (R : StrongSubtree U) (x : U) :
    U.level (L.ambientParam R x) = R.levels (U.level x) :=
  (L.levelEquiv (identityStrongSubtree U) R (U.level x)
    ⟨x,Set.mem_univ _,rfl⟩).property.2

theorem ambientParam_mem (R : StrongSubtree U) (x : U) :
    L.ambientParam R x ∈ R.carrier :=
  (L.levelEquiv (identityStrongSubtree U) R (U.level x)
    ⟨x,Set.mem_univ _,rfl⟩).property.1

/-- At a known rank, avoid dependent rewriting of the parametrization. -/
theorem ambientParam_at (R : StrongSubtree U) (n : ℕ) (x : Frontier (identityStrongSubtree U) n) :
    L.ambientParam R x.val = (L.levelEquiv (identityStrongSubtree U) R n x).val := by
  rcases x with ⟨x,hx⟩
  have he : U.level x = n := hx.2
  subst n
  rfl

theorem ambientParam_injective (R : StrongSubtree U) :
    Function.Injective (L.ambientParam R) := by
  intro x y h
  have hl : U.level x = U.level y := R.levels_strictMono.injective
    ((L.ambientParam_level R x).symm.trans ((congrArg U.level h).trans
      (L.ambientParam_level R y)))
  let a : Frontier (identityStrongSubtree U) (U.level x) := ⟨x,Set.mem_univ _,rfl⟩
  let b : Frontier (identityStrongSubtree U) (U.level x) := ⟨y,Set.mem_univ _,hl.symm⟩
  have he : L.levelEquiv (identityStrongSubtree U) R (U.level x) a =
      L.levelEquiv (identityStrongSubtree U) R (U.level x) b :=
    Subtype.ext ((L.ambientParam_at R _ a).symm.trans (h.trans (L.ambientParam_at R _ b)))
  exact congrArg Subtype.val ((L.levelEquiv (identityStrongSubtree U) R _).injective he)

theorem ambientParam_range (R : StrongSubtree U) :
    Set.range (L.ambientParam R) = R.carrier := by
  ext z
  constructor
  · rintro ⟨x,rfl⟩
    exact L.ambientParam_mem R x
  · intro hz
    obtain ⟨n,hn⟩ := R.carrier_levels z hz
    let w : Frontier R n := ⟨z,hz,hn⟩
    let x := (L.levelEquiv (identityStrongSubtree U) R n).symm w
    refine ⟨x.val,(L.ambientParam_at R n x).trans ?_⟩
    exact congrArg Subtype.val ((L.levelEquiv (identityStrongSubtree U) R n).apply_symm_apply w)

/-- The image of each complete finite domain prefix is the actual
finite strong approximation, not merely a subset of it. -/
theorem ambientParam_prefix (R : StrongSubtree U) (k : ℕ) :
    L.ambientParam R '' {x : U | U.level x < k} = R.initialPart k := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨L.ambientParam_mem R x,U.level x,hx,L.ambientParam_level R x⟩
  · rintro ⟨hz,n,hn,hlev⟩
    let w : Frontier R n := ⟨z,hz,hlev⟩
    let x := (L.levelEquiv (identityStrongSubtree U) R n).symm w
    refine ⟨x.val,?_,(L.ambientParam_at R n x).trans ?_⟩
    · change U.level x.val < k
      exact x.property.2.trans_lt hn
    · exact congrArg Subtype.val ((L.levelEquiv (identityStrongSubtree U) R n).apply_symm_apply w)

end Labelling
end Shape
end
end AxiomatizedMilliken
