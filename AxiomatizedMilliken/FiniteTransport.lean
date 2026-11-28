import AxiomatizedMilliken.FiniteReflection

/-!
# Finite approximation truncation and transport

A finite approximation has a canonical shorter stem, independent
of its chosen infinite realization. Pushforward through an intrinsic
refinement commutes with this operation. This supplies the exact
interface for the final finite-colour induction.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace SingleTree
variable (S : System 1)

def realize {k : ℕ} (a : FiniteBoringApprox S k) : S.SafeStrong :=
  Classical.choose (exists_safe_realization S a)

theorem realize_prefix {k : ℕ} (a : FiniteBoringApprox S k) :
    ((realize S a).strong 0).initialPart k = a.val.carrier :=
  Classical.choose_spec (exists_safe_realization S a)

theorem ofSafe_realize {k : ℕ} (a : FiniteBoringApprox S k) :
    ofSafe S (realize S a) k = a :=
  finiteBoringApprox_ext S (realize_prefix S a)

/-- Shorten a finite boring approximation without committing to
any particular continuation, for m ≤ k. Values beyond the supplied
height are only auxiliary and no independence is asserted there. -/
def trunc {k : ℕ} (a : FiniteBoringApprox S k) (m : ℕ) :
    FiniteBoringApprox S m :=
  ofSafe S (realize S a) m

theorem trunc_of_realization {k : ℕ} (a : FiniteBoringApprox S k)
    (A : S.SafeStrong) (ha : (A.strong 0).initialPart k = a.val.carrier)
    {m : ℕ} (hm : m ≤ k) :
    trunc S a m = ofSafe S A m := by
  apply finiteBoringApprox_ext S
  have he : r k ((realize S a).strong 0) = r k (A.strong 0) :=
    FiniteApprox.ext_carrier ((realize_prefix S a).trans ha.symm)
  exact congrArg FiniteApprox.carrier
    (r_coherent_le ((realize S a).strong 0) (A.strong 0) k he m hm)

theorem trunc_ofSafe (A : S.SafeStrong) {m k : ℕ} (hm : m ≤ k) :
    trunc S (ofSafe S A k) m = ofSafe S A m :=
  trunc_of_realization S (ofSafe S A k) A rfl hm

theorem trunc_self {k : ℕ} (a : FiniteBoringApprox S k) :
    trunc S a k = a :=
  ofSafe_realize S a

theorem trunc_subset {k m : ℕ} (a : FiniteBoringApprox S k) (hm : m ≤ k) :
    (trunc S a m).val.carrier ⊆ a.val.carrier := by
  have he := realize_prefix S a
  rw [← he]
  exact ((realize S a).strong 0).initialPart_mono hm

theorem trunc_trunc {k m l : ℕ} (a : FiniteBoringApprox S k)
    (hlm : l ≤ m) (hmk : m ≤ k) :
    trunc S (trunc S a m) l = trunc S a l := by
  exact trunc_of_realization S (trunc S a m) (realize S a) rfl hlm

/-- A finite stem is identified by its maximal retained ambient
height when it is nonempty. -/
def top {k : ℕ} (a : FiniteBoringApprox S (k+1)) : ℕ :=
  ((realize S a).strong 0).levels k

theorem top_ofSafe (A : S.SafeStrong) (k : ℕ) :
    top S (ofSafe S A (k+1)) = (A.strong 0).levels k :=
  prefix_height_eq S (realize_prefix S (ofSafe S A (k+1))) (Nat.lt_succ_self k)

theorem top_eq_of_realization {k : ℕ} (a : FiniteBoringApprox S (k+1))
    (A : S.SafeStrong) (ha : (A.strong 0).initialPart (k+1) = a.val.carrier) :
    top S a = (A.strong 0).levels k :=
  prefix_height_eq S ((realize_prefix S a).trans ha.symm) (Nat.lt_succ_self k)

theorem carrier_level_le_top {k : ℕ} (a : FiniteBoringApprox S (k+1))
    {x : T S} (hx : x ∈ a.val.carrier) :
    (T S).level x ≤ top S a := by
  have h : x ∈ ((realize S a).strong 0).initialPart (k+1) :=
    (congrArg (fun C : Set (T S) => x ∈ C) (realize_prefix S a)).mpr hx
  obtain ⟨_,j,hj,hl⟩ := h
  exact hl.le.trans (((realize S a).strong 0).levels_strictMono.monotone
    (Nat.le_of_lt_succ hj))

theorem exists_top_node {k : ℕ} (a : FiniteBoringApprox S (k+1)) :
    ∃ x ∈ a.val.carrier, (T S).level x = top S a := by
  obtain ⟨x,hx⟩ := ((realize S a).strong 0).sourceLevel_nonempty k
  exact ⟨x,(congrArg (fun C : Set (T S) => x ∈ C) (realize_prefix S a)).mp
    ⟨hx.1,k,Nat.lt_succ_self k,hx.2⟩,hx.2⟩

end SingleTree

namespace SingleTree
variable {S : System 1} (R : S.SafeStrong)

theorem pushApprox_ofSafe (Q : (Refinement.system R).SafeStrong) (k : ℕ) :
    pushApprox R (ofSafe (Refinement.system R) Q k) =
      ofSafe S (Refinement.compose R Q) k := by
  apply finiteBoringApprox_ext S
  rw [pushApprox_carrier R]
  exact (Refinement.mapStrong_prefix R 0 (Q.strong 0) k).symm

theorem pushApprox_injective (k : ℕ) :
    Function.Injective (pushApprox R (k := k)) := by
  intro a b hab
  apply finiteBoringApprox_ext (Refinement.system R)
  have he := congrArg (fun a : FiniteBoringApprox S k => a.val.carrier) hab
  rw [pushApprox_carrier R a,pushApprox_carrier R b] at he
  ext x
  constructor
  · intro hx
    have hm : Refinement.nodeValue R 0 x ∈ Refinement.nodeValue R 0 '' b.val.carrier :=
      (congrArg (fun C => Refinement.nodeValue R 0 x ∈ C) he).mp ⟨x,hx,rfl⟩
    obtain ⟨y,hy,h⟩ := hm
    exact (Refinement.nodeValue_injective R 0 h) ▸ hy
  · intro hx
    have hm : Refinement.nodeValue R 0 x ∈ Refinement.nodeValue R 0 '' a.val.carrier :=
      (congrArg (fun C => Refinement.nodeValue R 0 x ∈ C) he).mpr ⟨x,hx,rfl⟩
    obtain ⟨y,hy,h⟩ := hm
    exact (Refinement.nodeValue_injective R 0 h) ▸ hy

theorem pushApprox_trunc {k m : ℕ} (a : FiniteBoringApprox (Refinement.system R) k)
    (hm : m ≤ k) :
    pushApprox R (trunc (Refinement.system R) a m) =
      trunc S (pushApprox R a) m := by
  let Q := realize (Refinement.system R) a
  have ha := ofSafe_realize (Refinement.system R) a
  have he : ofSafe S (Refinement.compose R Q) k = pushApprox R a :=
    (pushApprox_ofSafe R Q k).symm.trans (congrArg (pushApprox R) ha)
  have hprefix : ((Refinement.compose R Q).strong 0).initialPart k =
      (pushApprox R a).val.carrier :=
    congrArg (fun b : FiniteBoringApprox S k => b.val.carrier) he
  exact (pushApprox_ofSafe R Q m).trans
    (trunc_of_realization S (pushApprox R a) (Refinement.compose R Q) hprefix hm).symm

theorem pushApprox_top {k : ℕ} (a : FiniteBoringApprox (Refinement.system R) (k+1)) :
    top S (pushApprox R a) = R.levels (top (Refinement.system R) a) := by
  let Q := realize (Refinement.system R) a
  have ha := ofSafe_realize (Refinement.system R) a
  have he : ofSafe S (Refinement.compose R Q) (k+1) = pushApprox R a :=
    (pushApprox_ofSafe R Q (k+1)).symm.trans (congrArg (pushApprox R) ha)
  have hc : ((Refinement.compose R Q).strong 0).initialPart (k+1) =
      (pushApprox R a).val.carrier :=
    congrArg (fun b : FiniteBoringApprox S (k+1) => b.val.carrier) he
  exact top_eq_of_realization S (pushApprox R a) (Refinement.compose R Q) hc

/-- A longer ambient approximation and its pulled-back stem agree
after truncation. This is the form used in relative pigeonhole. -/
theorem pullApprox_trunc {k m : ℕ} (a : FiniteBoringApprox S k)
    (ha : a.val.carrier ⊆ (R.strong 0).carrier) (hm : m ≤ k) :
    trunc (Refinement.system R) (pullApprox R a ha) m =
      pullApprox R (trunc S a m) ((trunc_subset S a hm).trans ha) := by
  apply pushApprox_injective R m
  rw [pushApprox_trunc R _ hm, push_pullApprox R a ha, push_pullApprox]

end SingleTree
end
end AxiomatizedMilliken
