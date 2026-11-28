import AxiomatizedMilliken.HeightFusion

/-!
# Finite-colour induction in an arbitrary safe containing tree

The induction is uniform in the containing tree and the length of
the fixed stem. The reduced colour is the decided colour of all
one-level extensions in the protected fusion limit. This avoids
requiring the induction hypothesis in a different ambient system.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section
namespace SingleTree
variable (S : System 1)

/-- Height zero has only the empty finite carrier. -/
theorem finite_zero_eq (a b : FiniteBoringApprox S 0) : a = b := by
  apply finiteBoringApprox_ext S
  calc
    a.val.carrier = ((realize S a).strong 0).initialPart 0 :=
      (realize_prefix S a).symm
    _ = ∅ := StrongSubtree.initialPart_zero _
    _ = ((realize S b).strong 0).initialPart 0 := (StrongSubtree.initialPart_zero _).symm
    _ = b.val.carrier := realize_prefix S b

/-- The empty-stem one-level theorem inside an arbitrary safe
containing tree, with no protected levels required. -/
theorem singleton_in_refinement_of_dense
    (hd : ∀ d : ℕ, ∀ U : System d, U.DenseMatrixProperty)
    (A : S.SafeStrong) {q : ℕ}
    (colour : FiniteBoringApprox S 1 → Fin (q+1)) :
    ∃ (R : S.SafeStrong) (c : Fin (q+1)), R.Refines A ∧
      ∀ a : FiniteBoringApprox S 1,
        a.val.carrier ⊆ (R.strong 0).carrier → colour a = c := by
  let L := Refinement.system A
  let col : FiniteBoringApprox L 1 → Fin (q+1) :=
    fun a => colour (pushApprox A a)
  obtain ⟨Q,c,hQ⟩ := empty_pigeonhole L col (hd 1 L)
  let R := Refinement.compose A Q
  have hRA : R.Refines A := Refinement.compose_refines A Q
  refine ⟨R,c,hRA,?_⟩
  intro a ha
  have haA : a.val.carrier ⊆ (A.strong 0).carrier := ha.trans (hRA.2 0)
  let b := pullApprox A a haA
  have hp : pushApprox A b = a := push_pullApprox A a haA
  have hb : b.val.carrier ⊆ (Q.strong 0).carrier := by
    apply (pushApprox_refinement A Q b).mp
    rw [hp]
    exact ha
  let B := realize L b
  have hB : (B.strong 0).initialPart 1 ⊆ (Q.strong 0).carrier :=
    (realize_prefix L b).symm ▸ hb
  have hc := hQ B hB
  change colour (pushApprox A (ofSafe L B 1)) = c at hc
  rw [ofSafe_realize L b,hp] at hc
  exact hc

/-- Relative finite Milliken statement, uniform in the containing
safe tree and fixed initial segment. Quantifies over intrinsic
finite boring approximations, not only realized copies. -/
def FixedStemMilliken : Prop :=
  ∀ m ell q : ℕ, ell ≤ m →
    ∀ A : S.SafeStrong, ∀ colour : FiniteBoringApprox S m → Fin (q+1),
      ∃ R : S.SafeStrong, R.Refines A ∧
        r ell (R.strong 0) = r ell (A.strong 0) ∧
        ∃ c : Fin (q+1), ∀ a : FiniteBoringApprox S m,
          trunc S a ell = ofSafe S A ell →
          a.val.carrier ⊆ (R.strong 0).carrier →
          colour a = c

theorem fixedStemMilliken_of_dense
    (hd : ∀ d : ℕ, ∀ U : System d, U.DenseMatrixProperty) :
    FixedStemMilliken S := by
  classical
  intro m
  induction m with
  | zero =>
      intro ell q hle A colour
      have he : ell = 0 := by omega
      subst ell
      refine ⟨A,refines_refl S A,rfl,colour (ofSafe S A 0),?_⟩
      intro a _ _
      exact congrArg colour (finite_zero_eq S a (ofSafe S A 0))
  | succ m ih =>
      intro ell q hle A colour
      by_cases he : ell = m+1
      · subst ell
        refine ⟨A,refines_refl S A,rfl,colour (ofSafe S A (m+1)),?_⟩
        intro a htr _
        exact congrArg colour ((trunc_self S a).symm.trans htr)
      · have hℓ : ell ≤ m := by omega
        cases m with
        | zero =>
            have h0 : ell = 0 := by omega
            subst ell
            obtain ⟨R,c,hRA,hc⟩ := singleton_in_refinement_of_dense S hd A colour
            refine ⟨R,hRA,?_,c,fun a _ ha => hc a ha⟩
            apply FiniteApprox.ext_carrier
            change (R.strong 0).initialPart 0 = (A.strong 0).initialPart 0
            rw [StrongSubtree.initialPart_zero,StrongSubtree.initialPart_zero]
        | succ k =>
            obtain ⟨P,hPA,hPstem,hdec⟩ :=
              fuse_extension_decisions S hd colour A ell hℓ
            let col : FiniteBoringApprox S (k+1) → Fin (q+1) :=
              fun a => if h : ExtensionDecision S colour P a then Classical.choose h else 0
            obtain ⟨R,hRP,hRstem,c,hcol⟩ := ih ell q hℓ P col
            refine ⟨R,refines_trans S hRP hPA,hRstem.trans hPstem,c,?_⟩
            intro b htr hb
            let a := trunc S b (k+1)
            have haR : a.val.carrier ⊆ (R.strong 0).carrier :=
              (trunc_subset S b (Nat.le_succ (k+1))).trans hb
            have htrA : trunc S a ell = ofSafe S A ell :=
              (trunc_trunc S b hℓ (Nat.le_succ (k+1))).trans htr
            have htrP : trunc S a ell = ofSafe S P ell :=
              htrA.trans (ofSafe_eq_of_approx_eq S hPstem).symm
            have haP : a.val.carrier ⊆ (P.strong 0).carrier :=
              haR.trans (hRP.2 0)
            have hdecA := hdec a htrA haP
            have hcolA := hcol a htrP haR
            have hbP := hb.trans (hRP.2 0)
            have hc := Classical.choose_spec hdecA b (show trunc S b (k+1) = a from rfl) hbP
            have hcol' : col a = Classical.choose hdecA := by
              unfold col
              exact dif_pos hdecA
            exact hc.trans (hcol'.symm.trans hcolA)

/-- The exact absolute MillikenProperty stated for all intrinsic
finite boring approximations. -/
theorem milliken_of_fixedStem (h : FixedStemMilliken S) :
    MillikenProperty S := by
  intro k q hk colour
  let A := S.identitySafeStrong
  obtain ⟨R,hRA,hstem,c,hcol⟩ := h k 0 q (Nat.zero_le k) A colour
  exact ⟨R,c,fun a ha => hcol a (finite_zero_eq S _ _) ha⟩

/-- For the full initial segment of the ambient tree, the fixed
finite approximation condition protects all the old levels. -/
theorem fixesBefore_of_identity_prefix (R : S.SafeStrong) (ell : ℕ)
    (he : r ell (R.strong 0) = r ell ((S.identitySafeStrong).strong 0)) :
    FixesBefore S R ell := by
  let A := S.identitySafeStrong
  have hcar : (R.strong 0).initialPart ell = (A.strong 0).initialPart ell :=
    congrArg FiniteApprox.carrier he
  constructor
  · intro j hj
    have hlev := prefix_height_eq S hcar hj
    exact (congrFun (R.synchronized 0) j).symm.trans hlev
  · intro j hj x
    have hx : x.val ∈ (A.strong 0).initialPart ell :=
      ⟨Set.mem_univ _,j,hj,x.property⟩
    have hmem : x.val ∈ (R.strong 0).initialPart ell :=
      (congrArg (fun C : Set (T S) => x.val ∈ C) hcar).mpr hx
    exact hmem.1

/-- Relative theorem in the form of the manuscript, fixing the
complete initial ell ambient levels. -/
theorem relativeMilliken_of_fixedStem (h : FixedStemMilliken S)
    (ell m q : ℕ) (hm : ell ≤ m)
    (colour : FiniteBoringApprox S m → Fin (q+1)) :
    ∃ (R : S.SafeStrong) (c : Fin (q+1)), FixesBefore S R ell ∧
      ∀ a : FiniteBoringApprox S m,
        trunc S a ell = ofSafe S S.identitySafeStrong ell →
        a.val.carrier ⊆ (R.strong 0).carrier → colour a = c := by
  obtain ⟨R,hRA,hstem,c,hcol⟩ := h m ell q hm S.identitySafeStrong colour
  exact ⟨R,c,fixesBefore_of_identity_prefix S R ell hstem,hcol⟩

end SingleTree
end
end AxiomatizedMilliken
