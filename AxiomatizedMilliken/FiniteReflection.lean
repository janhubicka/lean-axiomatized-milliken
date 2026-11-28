import AxiomatizedMilliken.Reflection
import AxiomatizedMilliken.FinitePrefix

/-!
# Reflection of intrinsic finite boring subtrees

A finite subtree contained in the selected outer carrier must be
reflected using its finite geometry, not an assumed infinite
realization inside the outer tree. Reindex its finitely many
selected heights and take the preimage of its carrier. Safety
reflects by the same interval equivalence used for infinite trees.

The forward map may use finite completion in the intrinsic tree.
Both maps are exact on carriers, independent of realization choices.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Refinement
variable {S : System 1} (R : S.SafeStrong)

variable {n : ℕ} (W : IntrinsicFiniteWitness (SingleTree.T S) (n+1))
    (hsub : W.carrier ⊆ (R.strong 0).carrier)

include hsub in
theorem finiteLevel_exists (j : Fin (n+1)) :
    ∃ k, W.levels j = R.levels k := by
  obtain ⟨z,hz⟩ := W.sourceLevel_nonempty j
  obtain ⟨k,hk⟩ := (R.strong 0).carrier_levels z (hsub hz.1)
  exact ⟨k,hz.2.symm.trans (hk.trans (congrFun (R.synchronized 0) k))⟩

def finiteIndices (j : Fin (n+1)) : ℕ :=
  Classical.choose (finiteLevel_exists R W hsub j)

theorem finiteIndices_spec (j : Fin (n+1)) :
    W.levels j = R.levels (finiteIndices R W hsub j) :=
  Classical.choose_spec (finiteLevel_exists R W hsub j)

theorem finiteIndices_strict : StrictMono (finiteIndices R W hsub) := by
  intro j k hj
  by_contra hn
  have hh := R.strict.monotone (Nat.le_of_not_gt hn)
  have hlt := W.levels_strictMono hj
  rw [← finiteIndices_spec R W hsub k, ← finiteIndices_spec R W hsub j] at hh
  exact (not_le_of_gt hlt) hh

/-- The finite inverse geometry, with no infinite extension of W
inside the old outer tree presupposed. -/
def pullWitness : IntrinsicFiniteWitness (SingleTree.T (system R)) (n+1) where
  carrier := nodeValue R 0 ⁻¹' W.carrier
  carrier_finite := W.carrier_finite.preimage (nodeValue_injective R 0).injOn
  levels := finiteIndices R W hsub
  levels_strictMono := finiteIndices_strict R W hsub
  root := nodePreimage R 0 W.root (hsub (W.root_mem (Nat.zero_lt_succ n)))
  root_mem := by
    intro hk
    change nodeValue R 0 (nodePreimage R 0 W.root _) ∈ W.carrier
    rw [nodeValue_preimage]
    exact W.root_mem hk
  root_level := by
    intro hk
    exact nodePreimage_level R 0 W.root _ _
      ((W.root_level hk).trans (finiteIndices_spec R W hsub ⟨0,hk⟩))
  root_below := by
    intro x hx
    apply (nodeValue_le_iff R 0 _ _).mp
    rw [nodeValue_preimage]
    exact W.root_below _ hx
  carrier_levels := by
    intro x hx
    obtain ⟨j,hj⟩ := W.carrier_levels (nodeValue R 0 x) hx
    exact ⟨j,R.strict.injective ((nodeValue_level R 0 x).symm.trans
      (hj.trans (finiteIndices_spec R W hsub j)))⟩
  predecessor_exists := by
    intro j hj x hx hxl
    have hxlev : (SingleTree.T S).level (nodeValue R 0 x) = W.levels ⟨j+1,hj⟩ :=
      (nodeValue_level R 0 x).trans ((congrArg R.levels hxl).trans
        (finiteIndices_spec R W hsub ⟨j+1,hj⟩).symm)
    obtain ⟨p,hp,hpl,hpx⟩ := W.predecessor_exists j hj (nodeValue R 0 x) hx hxlev
    let y := nodePreimage R 0 p (hsub hp)
    have he : nodeValue R 0 y = p := nodeValue_preimage R 0 p _
    refine ⟨y,?_,nodePreimage_level R 0 p _ _
      (hpl.trans (finiteIndices_spec R W hsub ⟨j,by omega⟩)),?_⟩
    · change nodeValue R 0 y ∈ W.carrier
      rw [he]
      exact hp
    · exact (nodeValue_le_iff R 0 y x).mp (he.symm ▸ hpx)
  successor_unique := by
    intro j hj x hx hxl y hxy
    have hxlev : (SingleTree.T S).level (nodeValue R 0 x) = W.levels ⟨j,by omega⟩ :=
      (nodeValue_level R 0 x).trans ((congrArg R.levels hxl).trans
        (finiteIndices_spec R W hsub ⟨j,by omega⟩).symm)
    obtain ⟨u,hu,hcone⟩ := child_cone_correspondence R 0 hxy
    obtain ⟨z,hz,huniq⟩ := W.successor_unique j hj (nodeValue R 0 x) hx hxlev u hu
    let w := nodePreimage R 0 z (hsub hz.1)
    have he : nodeValue R 0 w = z := nodeValue_preimage R 0 z _
    refine ⟨w,⟨?_,nodePreimage_level R 0 z _ _
      (hz.2.1.trans (finiteIndices_spec R W hsub ⟨j+1,hj⟩)),?_⟩,?_⟩
    · change nodeValue R 0 w ∈ W.carrier
      rw [he]
      exact hz.1
    · apply (hcone w).mpr
      rw [he]
      exact hz.2.2
    · intro v hv
      apply nodeValue_injective R 0
      rw [he]
      have hvl : (SingleTree.T S).level (nodeValue R 0 v) = W.levels ⟨j+1,hj⟩ :=
        (nodeValue_level R 0 v).trans ((congrArg R.levels hv.2.1).trans
          (finiteIndices_spec R W hsub ⟨j+1,hj⟩).symm)
      exact huniq _ ⟨hv.1,hvl,(hcone v).mp hv.2.2⟩
  empty_of_zero := by omega

/-- Comparison of the complete tagged frontier at a common old
height. This applies to arbitrary finite or infinite carriers. -/
theorem preimage_levelCarrier (C : Set (SingleTree.T S))
    (hc : C ⊆ (R.strong 0).carrier) (j : ℕ) :
    decodeNode R '' SingleTree.levelCarrier (system R) (nodeValue R 0 ⁻¹' C) j =
      SingleTree.levelCarrier S C (R.levels j) := by
  ext z
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨decode R 0 x,?_,rfl⟩
    change nodeValue R 0 x.val ∈ C at hx
    change (decode R 0 x).val ∈ C
    rw [← nodeValue_decode R 0 x]
    exact hx
  · rintro ⟨z,hz,rfl⟩
    let x := encode R 0 z (hc hz)
    have he : decode R 0 x = z := decode_encode R 0 z (hc hz)
    have hval : nodeValue R 0 x.val = z.val :=
      (nodeValue_decode R 0 x).trans (congrArg (fun a : AtLevel (SingleTree.T S) (R.levels j) => a.val) he)
    refine ⟨⟨0,x⟩,⟨x,?_,rfl⟩,?_⟩
    · change nodeValue R 0 x.val ∈ C
      rw [hval]
      exact hz
    · exact congrArg (fun a : AtLevel (SingleTree.T S) (R.levels j) =>
        (⟨0,a⟩ : S.forest.Node (R.levels j))) he

theorem pullWitness_boring
    (hroot : S.BoringInterval 0
      (SingleTree.levelCarrier S W.carrier (W.levels ⟨0,Nat.zero_lt_succ n⟩)))
    (hgap : ∀ j (hj : j+1 < n+1),
      S.BoringInterval (W.levels ⟨j,by omega⟩+1)
        (SingleTree.levelCarrier S W.carrier (W.levels ⟨j+1,hj⟩))) :
    SingleTree.FiniteBoring (system R)
      ⟨(pullWitness R W hsub).carrier,⟨pullWitness R W hsub,rfl⟩⟩ := by
  let V := pullWitness R W hsub
  refine ⟨V,rfl,?_,?_⟩
  · intro hk
    let j := finiteIndices R W hsub ⟨0,hk⟩
    change (system R).BoringInterval 0
      (SingleTree.levelCarrier (system R) (nodeValue R 0 ⁻¹' W.carrier) j)
    apply (boringInterval_iff R _).mpr
    rw [preimage_levelCarrier R W.carrier hsub j]
    apply S.interval_suffix (Nat.zero_le (R.levels 0))
    exact (congrArg (fun l : ℕ =>
      S.BoringInterval 0 (SingleTree.levelCarrier S W.carrier l))
      (finiteIndices_spec R W hsub ⟨0,hk⟩)).mp hroot
  · intro i hi
    let j := finiteIndices R W hsub ⟨i,by omega⟩
    let k := finiteIndices R W hsub ⟨i+1,hi⟩
    change (system R).BoringInterval (j+1)
      (SingleTree.levelCarrier (system R) (nodeValue R 0 ⁻¹' W.carrier) k)
    apply (boringInterval_iff R _).mpr
    rw [preimage_levelCarrier R W.carrier hsub k]
    have he : W.levels ⟨i,by omega⟩+1 ≤ R.levels (j+1) := by
      rw [finiteIndices_spec R W hsub ⟨i,by omega⟩]
      exact Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self j))
    apply S.interval_suffix he
    exact (congrArg (fun l : ℕ =>
      S.BoringInterval (W.levels ⟨i,by omega⟩+1)
        (SingleTree.levelCarrier S W.carrier l))
      (finiteIndices_spec R W hsub ⟨i+1,hi⟩)).mp (hgap i hi)

end Refinement

namespace SingleTree
variable {S : System 1} (R : S.SafeStrong)

/-- Push finite approximations forward using completion in the
intrinsic tree, then composition. The carrier formula makes the
choice of infinite realization immaterial. -/
def pushApprox {k : ℕ} (a : FiniteBoringApprox (Refinement.system R) k) :
    FiniteBoringApprox S k :=
  ofSafe S (Refinement.compose R (Classical.choose
    (exists_safe_realization (Refinement.system R) a))) k

theorem pushApprox_carrier {k : ℕ} (a : FiniteBoringApprox (Refinement.system R) k) :
    (pushApprox R a).val.carrier = Refinement.nodeValue R 0 '' a.val.carrier := by
  let Q := Classical.choose (exists_safe_realization (Refinement.system R) a)
  have hQ : (Q.strong 0).initialPart k = a.val.carrier :=
    Classical.choose_spec (exists_safe_realization (Refinement.system R) a)
  change (Refinement.mapStrong R 0 (Q.strong 0)).initialPart k = _
  exact (Refinement.mapStrong_prefix R 0 (Q.strong 0) k).trans
    (congrArg (fun X => Refinement.nodeValue R 0 '' X) hQ)

theorem pushApprox_contained {k : ℕ} (a : FiniteBoringApprox (Refinement.system R) k) :
    (pushApprox R a).val.carrier ⊆ (R.strong 0).carrier := by
  rw [pushApprox_carrier R a]
  rintro _ ⟨x,hx,rfl⟩
  exact Refinement.nodeValue_mem R 0 x

theorem exists_pullApprox {k : ℕ} (a : FiniteBoringApprox S k)
    (ha : a.val.carrier ⊆ (R.strong 0).carrier) :
    ∃ b : FiniteBoringApprox (Refinement.system R) k,
      b.val.carrier = Refinement.nodeValue R 0 ⁻¹' a.val.carrier := by
  obtain ⟨W,hW,hroot,hgap⟩ := a.property
  cases k with
  | zero =>
      let b := ofSafe (Refinement.system R) (Refinement.system R).identitySafeStrong 0
      refine ⟨b,?_⟩
      rw [ofSafe_carrier, StrongSubtree.initialPart_zero, ← hW, W.empty_of_zero rfl] <;> rfl
  | succ n =>
      have hsub : W.carrier ⊆ (R.strong 0).carrier := hW.symm ▸ ha
      let V := Refinement.pullWitness R W hsub
      let b : FiniteBoringApprox (Refinement.system R) (n+1) :=
        ⟨⟨V.carrier,⟨V,rfl⟩⟩,
          Refinement.pullWitness_boring R W hsub (hroot (Nat.zero_lt_succ n)) hgap⟩
      refine ⟨b,?_⟩
      change Refinement.nodeValue R 0 ⁻¹' W.carrier = _
      rw [hW]

def pullApprox {k : ℕ} (a : FiniteBoringApprox S k)
    (ha : a.val.carrier ⊆ (R.strong 0).carrier) :
    FiniteBoringApprox (Refinement.system R) k :=
  Classical.choose (exists_pullApprox R a ha)

theorem pullApprox_carrier {k : ℕ} (a : FiniteBoringApprox S k)
    (ha : a.val.carrier ⊆ (R.strong 0).carrier) :
    (pullApprox R a ha).val.carrier = Refinement.nodeValue R 0 ⁻¹' a.val.carrier :=
  Classical.choose_spec (exists_pullApprox R a ha)

theorem push_pullApprox {k : ℕ} (a : FiniteBoringApprox S k)
    (ha : a.val.carrier ⊆ (R.strong 0).carrier) :
    pushApprox R (pullApprox R a ha) = a := by
  apply finiteBoringApprox_ext S
  rw [pushApprox_carrier, pullApprox_carrier]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hz
    obtain ⟨x,hx⟩ := Refinement.exists_nodeValue R 0 z (ha hz)
    refine ⟨x,?_,hx⟩
    change Refinement.nodeValue R 0 x ∈ a.val.carrier
    rw [hx]
    exact hz

theorem pull_pushApprox {k : ℕ} (b : FiniteBoringApprox (Refinement.system R) k) :
    pullApprox R (pushApprox R b) (pushApprox_contained R b) = b := by
  apply finiteBoringApprox_ext (Refinement.system R)
  rw [pullApprox_carrier, pushApprox_carrier]
  ext x
  constructor
  · rintro ⟨y,hy,he⟩
    exact (Refinement.nodeValue_injective R 0 he) ▸ hy
  · intro hx
    exact ⟨x,hx,rfl⟩

/-- The exact equivalence of finite colouring objects. -/
def finiteApproxEquiv (k : ℕ) :
    FiniteBoringApprox (Refinement.system R) k ≃
      {a : FiniteBoringApprox S k // a.val.carrier ⊆ (R.strong 0).carrier} where
  toFun a := ⟨pushApprox R a,pushApprox_contained R a⟩
  invFun a := pullApprox R a.val a.property
  left_inv := pull_pushApprox R
  right_inv a := Subtype.ext (push_pullApprox R a.val a.property)

theorem pushApprox_refinement {k : ℕ} (Q : (Refinement.system R).SafeStrong)
    (a : FiniteBoringApprox (Refinement.system R) k) :
    (pushApprox R a).val.carrier ⊆ ((Refinement.compose R Q).strong 0).carrier ↔
      a.val.carrier ⊆ (Q.strong 0).carrier := by
  rw [pushApprox_carrier]
  change Refinement.nodeValue R 0 '' a.val.carrier ⊆
      Refinement.nodeValue R 0 '' (Q.strong 0).carrier ↔ _
  constructor
  · intro h x hx
    obtain ⟨y,hy,he⟩ := h ⟨x,hx,rfl⟩
    exact (Refinement.nodeValue_injective R 0 he) ▸ hy
  · intro h z hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact ⟨x,h hx,rfl⟩

end SingleTree
end
end AxiomatizedMilliken
