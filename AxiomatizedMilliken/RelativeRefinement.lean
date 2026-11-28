import AxiomatizedMilliken.FiniteTransport
import AxiomatizedMilliken.Pigeonhole

/-!
# Relative pigeonhole in an arbitrary safe refinement

Move the finite colouring and the specified stem into the intrinsic
system. Apply the relative one-step theorem there and compose back.
Finite push/pull is exact on carriers, truncations and terminal levels.
The new refinement preserves the original selected prefix through
the terminal level of the stem.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace SingleTree
variable {S : System 1} (R : S.SafeStrong)

/-- Fixing all intrinsic levels through n protects all of the
original finite approximation, not merely the common level list. -/
theorem compose_fixed_prefix (P : (Refinement.system R).SafeStrong)
    (n : ℕ) (hp : FixesBefore (Refinement.system R) P (n+1)) :
    (∀ j ≤ n, (Refinement.compose R P).levels j = R.levels j) ∧
    r (n+1) ((Refinement.compose R P).strong 0) = r (n+1) (R.strong 0) := by
  have hl (j : ℕ) (hj : j < n+1) : (P.strong 0).levels j = j :=
    (congrFun (P.synchronized 0) j).trans (hp.1 j hj)
  constructor
  · intro j hj
    exact congrArg R.levels (hp.1 j (Nat.lt_succ_of_le hj))
  · apply FiniteApprox.ext_carrier
    change (Refinement.mapStrong R 0 (P.strong 0)).initialPart (n+1) =
      (R.strong 0).initialPart (n+1)
    refine (Refinement.mapStrong_prefix R 0 (P.strong 0) (n+1)).trans ?_
    ext z
    constructor
    · rintro ⟨x,⟨hx,j,hj,hlev⟩,rfl⟩
      refine ⟨Refinement.nodeValue_mem R 0 x,j,hj,?_⟩
      calc
        (SingleTree.T S).level (Refinement.nodeValue R 0 x) =
            R.levels ((SingleTree.T (Refinement.system R)).level x) :=
          Refinement.nodeValue_level R 0 x
        _ = R.levels j := congrArg R.levels (hlev.trans (hl j hj))
        _ = (R.strong 0).levels j := (congrFun (R.synchronized 0) j).symm
    · rintro ⟨hz,j,hj,hlev⟩
      let x := Refinement.nodePreimage R 0 z hz
      have hxlev : (SingleTree.T (Refinement.system R)).level x = j :=
        Refinement.nodePreimage_level R 0 z hz j
          (hlev.trans (congrFun (R.synchronized 0) j))
      have hx : x ∈ (P.strong 0).carrier := hp.2 j hj ⟨x,hxlev⟩
      exact ⟨x,⟨hx,j,hj,hxlev.trans (hl j hj).symm⟩,
        Refinement.nodeValue_preimage R 0 z hz⟩

/-- A local decision of the colour of every permitted one-level
extension of a fixed nonempty finite stem. The stem is allowed to
skip selected levels in the containing refinement. -/
theorem relative_in_refinement_of_dense
    (hd : ∀ d : ℕ, ∀ U : System d, U.DenseMatrixProperty)
    {k q : ℕ} (a : FiniteBoringApprox S (k+1))
    (ha : a.val.carrier ⊆ (R.strong 0).carrier)
    (n : ℕ) (htop : top S a = R.levels n)
    (colour : FiniteBoringApprox S (k+2) → Fin (q+1)) :
    ∃ Q : S.SafeStrong, Q.Refines R ∧
      (∀ j ≤ n, Q.levels j = R.levels j) ∧
      r (n+1) (Q.strong 0) = r (n+1) (R.strong 0) ∧
      ∃ c : Fin (q+1), ∀ b : FiniteBoringApprox S (k+2),
        trunc S b (k+1) = a →
        b.val.carrier ⊆ (Q.strong 0).carrier →
        colour b = c := by
  let L := Refinement.system R
  let a' := pullApprox R a ha
  let A := realize L a'
  have hpush : pushApprox R a' = a := push_pullApprox R a ha
  have htop' : (A.strong 0).levels k = n := by
    have he := pushApprox_top R a'
    have hp := congrArg (fun b : FiniteBoringApprox S (k+1) => top S b) hpush
    apply R.strict.injective
    exact he.symm.trans (hp.trans htop)
  let col : FiniteBoringApprox L (k+2) → Fin (q+1) :=
    fun b => colour (pushApprox R b)
  obtain ⟨P,c,hfix,hcol⟩ :=
    relativePigeonhole_of_dense L hd (k+1) q A col
  have hf : FixesBefore L P (n+1) := by
    have he := hfix (Nat.succ_pos k)
    change FixesBefore L P ((A.strong 0).levels k+1) at he
    exact (congrArg (fun j : ℕ => FixesBefore L P (j+1)) htop').mp he
  let Q := Refinement.compose R P
  have hQR : Q.Refines R := Refinement.compose_refines R P
  obtain ⟨hlevels,hstem⟩ := compose_fixed_prefix R P n hf
  refine ⟨Q,hQR,hlevels,hstem,c,?_⟩
  intro b htr hb
  have hbR : b.val.carrier ⊆ (R.strong 0).carrier := hb.trans (hQR.2 0)
  let b' := pullApprox R b hbR
  let B := realize L b'
  have hpushb : pushApprox R b' = b := push_pullApprox R b hbR
  have hbP : b'.val.carrier ⊆ (P.strong 0).carrier := by
    apply (pushApprox_refinement R P b').mp
    rw [hpushb]
    exact hb
  have htr' : trunc L b' (k+1) = a' := by
    apply pushApprox_injective R (k+1)
    rw [pushApprox_trunc R b' (by omega),hpushb,htr,hpush]
  have hBstem : (B.strong 0).initialPart (k+1) = (A.strong 0).initialPart (k+1) :=
    (congrArg (fun a : FiniteBoringApprox L (k+1) => a.val.carrier) htr').trans
      (realize_prefix L a').symm
  have hBsub : (B.strong 0).initialPart (k+2) ⊆ (P.strong 0).carrier :=
    (realize_prefix L b').symm ▸ hbP
  have hc := hcol B hBstem hBsub
  change colour (pushApprox R (ofSafe L B (k+2))) = c at hc
  rw [ofSafe_realize L b',hpushb] at hc
  exact hc

end SingleTree
end
end AxiomatizedMilliken
