import AxiomatizedMilliken.RelativeRefinement

/-!
# Protected finite-height fusion

Index every decision by an actual finite ambient carrier. A decision
says that all one-level boring extensions of that carrier in a
specified refinement have one colour. It is inherited by containment.

At a stage, the relevant stems lie in a finite protected prefix;
enumerate those finite objects once, using the exact carrier
extensionality theorem. This argument uses only the relative local
step and the checked ordinary protected fusion construction.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section
namespace SingleTree
variable (S : System 1)

theorem refines_refl (R : S.SafeStrong) : R.Refines R :=
  ⟨Set.Subset.rfl,fun _ => Set.Subset.rfl⟩

theorem refines_trans {R Q P : S.SafeStrong}
    (hRQ : R.Refines Q) (hQP : Q.Refines P) : R.Refines P :=
  ⟨hRQ.1.trans hQP.1,fun i => (hRQ.2 i).trans (hQP.2 i)⟩

def PrefixRefines (n : ℕ) (Q R : S.SafeStrong) : Prop :=
  Q.Refines R ∧ (∀ j ≤ n, Q.levels j = R.levels j) ∧
    r (n+1) (Q.strong 0) = r (n+1) (R.strong 0)

theorem prefixRefines_refl (n : ℕ) (R : S.SafeStrong) :
    PrefixRefines S n R R :=
  ⟨refines_refl S R,fun _ _ => rfl,rfl⟩

theorem prefixRefines_trans {n : ℕ} {P Q R : S.SafeStrong}
    (hPQ : PrefixRefines S n P Q) (hQR : PrefixRefines S n Q R) :
    PrefixRefines S n P R :=
  ⟨refines_trans S hPQ.1 hQR.1,
    fun j hj => (hPQ.2.1 j hj).trans (hQR.2.1 j hj),
    hPQ.2.2.trans hQR.2.2⟩

theorem ofSafe_eq_of_approx_eq {R Q : S.SafeStrong} {k : ℕ}
    (he : r k (R.strong 0) = r k (Q.strong 0)) :
    ofSafe S R k = ofSafe S Q k :=
  finiteBoringApprox_ext S (congrArg FiniteApprox.carrier he)

def ExtensionDecision {k q : ℕ} (colour : FiniteBoringApprox S (k+2) → Fin (q+1))
    (R : S.SafeStrong) (a : FiniteBoringApprox S (k+1)) : Prop :=
  ∃ c : Fin (q+1), ∀ b : FiniteBoringApprox S (k+2),
    trunc S b (k+1) = a → b.val.carrier ⊆ (R.strong 0).carrier → colour b = c

theorem extensionDecision_mono {k q : ℕ}
    {colour : FiniteBoringApprox S (k+2) → Fin (q+1)}
    {R Q : S.SafeStrong} {a : FiniteBoringApprox S (k+1)}
    (hQR : Q.Refines R) (h : ExtensionDecision S colour R a) :
    ExtensionDecision S colour Q a := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun b hb hsub => hc b hb (hsub.trans (hQR.2 0))⟩

/-- All possible positive stems ending at the selected stage level
form a finite collection of actual carriers. -/
abbrev StageStem (R : S.SafeStrong) (n k : ℕ) :=
  {a : FiniteBoringApprox S (k+1) //
    a.val.carrier ⊆ (R.strong 0).initialPart (n+1) ∧ top S a = R.levels n}

instance stageStem_finite (R : S.SafeStrong) (n k : ℕ) :
    Finite (StageStem S R n k) := by
  let C := {x : T S // x ∈ (R.strong 0).initialPart (n+1)}
  letI : Finite C := ((R.strong 0).initialPart_finite (n+1)).to_subtype
  let f : StageStem S R n k → Set C :=
    fun a => {x | x.val ∈ a.val.val.carrier}
  apply Finite.of_injective f
  intro a b hab
  apply Subtype.ext
  apply finiteBoringApprox_ext S
  ext z
  constructor
  · intro hz
    let x : C := ⟨z,a.property.1 hz⟩
    have hx : x ∈ f a := hz
    exact (congrArg (fun U : Set C => x ∈ U) hab).mp hx
  · intro hz
    let x : C := ⟨z,b.property.1 hz⟩
    have hx : x ∈ f b := hz
    exact (congrArg (fun U : Set C => x ∈ U) hab).mpr hx

theorem decide_stems_finset
    (hd : ∀ d : ℕ, ∀ U : System d, U.DenseMatrixProperty)
    {k q : ℕ} (colour : FiniteBoringApprox S (k+2) → Fin (q+1))
    (R : S.SafeStrong) (n : ℕ) (P : Finset (StageStem S R n k)) :
    ∃ Q : S.SafeStrong, PrefixRefines S n Q R ∧
      ∀ a ∈ P, ExtensionDecision S colour Q a.val := by
  classical
  induction P using Finset.induction_on with
  | empty =>
      refine ⟨R,prefixRefines_refl S n R,?_⟩
      intro a ha
      simp at ha
  | @insert a P ha ih =>
      obtain ⟨Q,hQR,hP⟩ := ih
      have hcar : (Q.strong 0).initialPart (n+1) = (R.strong 0).initialPart (n+1) :=
        congrArg FiniteApprox.carrier hQR.2.2
      have haQ : a.val.val.carrier ⊆ (Q.strong 0).carrier := by
        intro z hz
        exact (Q.strong 0).initialPart_subset (n+1)
          ((congrArg (fun U : Set (T S) => z ∈ U) hcar).mpr (a.property.1 hz))
      have htop : top S a.val = Q.levels n :=
        a.property.2.trans (hQR.2.1 n le_rfl).symm
      obtain ⟨B,hBQ,hlev,hstem,c,hc⟩ :=
        relative_in_refinement_of_dense Q hd a.val haQ n htop colour
      have hpBQ : PrefixRefines S n B Q := ⟨hBQ,hlev,hstem⟩
      refine ⟨B,prefixRefines_trans S hpBQ hQR,?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with he | hm
      · subst b
        exact ⟨c,hc⟩
      · exact extensionDecision_mono S hBQ (hP b hm)

theorem decide_stems_stage
    (hd : ∀ d : ℕ, ∀ U : System d, U.DenseMatrixProperty)
    {k q : ℕ} (colour : FiniteBoringApprox S (k+2) → Fin (q+1))
    (R : S.SafeStrong) (n : ℕ) :
    ∃ Q : S.SafeStrong, PrefixRefines S n Q R ∧
      ∀ a : StageStem S R n k, ExtensionDecision S colour Q a.val := by
  classical
  letI : Fintype (StageStem S R n k) := Fintype.ofFinite _
  obtain ⟨Q,hQR,h⟩ := decide_stems_finset S hd colour R n
    (Finset.univ : Finset (StageStem S R n k))
  exact ⟨Q,hQR,fun a => h a (Finset.mem_univ _)⟩

/-- A stem contained in the protected limit with the specified
terminal height is already a stage stem in the corresponding
finite prefix. -/
theorem stageStem_of_limit {k : ℕ} (P : S.ProtectedSequence)
    (a : FiniteBoringApprox S (k+1))
    (ha : a.val.carrier ⊆ (P.limit.strong 0).carrier)
    (n : ℕ) (hn : top S a = P.limit.levels n) :
    a.val.carrier ⊆ ((P.seq n).strong 0).initialPart (n+1) ∧
      top S a = (P.seq n).levels n := by
  have he : P.limit.levels n = (P.seq n).levels n :=
    P.protected_levels n n le_rfl
  refine ⟨?_,hn.trans he⟩
  intro x hx
  have hm := (P.limit_refines n).2 0 (ha hx)
  obtain ⟨j,hj⟩ := ((P.seq n).strong 0).carrier_levels x hm
  have hlev := (carrier_level_le_top S a hx).trans (le_of_eq (hn.trans he))
  have hle : (P.seq n).levels j ≤ (P.seq n).levels n :=
    (congrFun ((P.seq n).synchronized 0) j).symm.le.trans
      (hj.symm.le.trans hlev)
  have hjn : j ≤ n := by
    by_contra hnot
    exact (not_le_of_gt ((P.seq n).strict (Nat.lt_of_not_ge hnot))) hle
  exact ⟨hm,j,Nat.lt_succ_of_le hjn,hj⟩

/-- The fusion decides all eligible stems. The initial ell selected
levels of the given safe tree remain fixed, including at early
stages whose protected prefixes would otherwise be too short. -/
theorem fuse_extension_decisions
    (hd : ∀ d : ℕ, ∀ U : System d, U.DenseMatrixProperty)
    {k q : ℕ} (colour : FiniteBoringApprox S (k+2) → Fin (q+1))
    (A : S.SafeStrong) (ell : ℕ) (hell : ell ≤ k+1) :
    ∃ R : S.SafeStrong, R.Refines A ∧
      r ell (R.strong 0) = r ell (A.strong 0) ∧
      ∀ a : FiniteBoringApprox S (k+1),
        trunc S a ell = ofSafe S A ell →
        a.val.carrier ⊆ (R.strong 0).carrier →
        ExtensionDecision S colour R a := by
  classical
  have step : ∀ (n : ℕ) (R : S.SafeStrong), ∃ Q : S.SafeStrong,
      PrefixRefines S n Q R ∧ r ell (Q.strong 0) = r ell (R.strong 0) ∧
      (ell ≤ n+1 → ∀ a : StageStem S R n k, ExtensionDecision S colour Q a.val) := by
    intro n R
    by_cases hn : ell ≤ n+1
    · obtain ⟨Q,hQR,hdec⟩ := decide_stems_stage S hd colour R n
      exact ⟨Q,hQR,r_coherent_le (Q.strong 0) (R.strong 0) (n+1) hQR.2.2 ell hn,
        fun _ => hdec⟩
    · exact ⟨R,prefixRefines_refl S n R,rfl,fun h => (hn h).elim⟩
  choose next hnext using step
  let seq : ℕ → S.SafeStrong := Nat.rec A (fun n R => next n R)
  have hstep (n : ℕ) :
      PrefixRefines S n (seq (n+1)) (seq n) ∧
      r ell ((seq (n+1)).strong 0) = r ell ((seq n).strong 0) ∧
      (ell ≤ n+1 → ∀ a : StageStem S (seq n) n k,
        ExtensionDecision S colour (seq (n+1)) a.val) := hnext n (seq n)
  let P : S.ProtectedSequence := {
    seq := seq
    descending := fun n => (hstep n).1.1
    protected_approx := by
      intro n i
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      exact (hstep n).1.2.2
    protected_levels := fun n => (hstep n).1.2.1 }
  have hpref (n : ℕ) : r ell ((seq n).strong 0) = r ell (A.strong 0) := by
    induction n with
    | zero => rfl
    | succ n ih => exact (hstep n).2.1.trans ih
  have hstem : r ell (P.limit.strong 0) = r ell (A.strong 0) :=
    (P.limit_approx 0 ell).trans (hpref ell)
  refine ⟨P.limit,P.limit_refines 0,hstem,?_⟩
  intro a htr ha
  obtain ⟨x,hxa,hxlev⟩ := exists_top_node S a
  obtain ⟨n,hn⟩ := (P.limit.strong 0).carrier_levels x (ha hxa)
  have htop : top S a = P.limit.levels n :=
    hxlev.symm.trans (hn.trans (congrFun (P.limit.synchronized 0) n))
  have hnell : ell ≤ n+1 := by
    by_contra hnot
    have hlt : n+1 < ell := Nat.lt_of_not_ge hnot
    obtain ⟨z,hz⟩ := (P.limit.strong 0).sourceLevel_nonempty (n+1)
    have hzp : z ∈ (P.limit.strong 0).initialPart ell := ⟨hz.1,n+1,hlt,hz.2⟩
    have hzc : z ∈ (trunc S a ell).val.carrier := by
      rw [htr,ofSafe_carrier S A ell]
      exact (congrArg (fun U : Set (T S) => z ∈ U)
        (congrArg FiniteApprox.carrier hstem)).mp hzp
    have hza := trunc_subset S a hell hzc
    have hzle := carrier_level_le_top S a hza
    have he : (T S).level z = P.limit.levels (n+1) :=
      hz.2.trans (congrFun (P.limit.synchronized 0) (n+1))
    have hh : P.limit.levels n < P.limit.levels (n+1) :=
      P.limit.strict (Nat.lt_succ_self n)
    have hz' : P.limit.levels (n+1) ≤ P.limit.levels n :=
      he.symm.le.trans (hzle.trans htop.le)
    exact (not_le_of_gt hh) hz'
  let a' : StageStem S (seq n) n k :=
    ⟨a,stageStem_of_limit S P a ha n htop⟩
  have h := (hstep n).2.2 hnell a'
  exact extensionDecision_mono S (P.limit_refines (n+1)) h

end SingleTree
end
end AxiomatizedMilliken
