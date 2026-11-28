import AxiomatizedMilliken.StabilizationTransport
import AxiomatizedMilliken.StabilizationAssembly

/-!
# Global preliminary stabilization

All decisions are indexed by original mandatory-child tuples at
the fixed boundary, not by their moving representatives. Their
monotonicity makes the finite stage an ordinary finite induction.

At the limit, the boundary of any requested section is one of the
decisions made at the corresponding finite stage. The literal
zero-padding theorem transports the intrinsic zero ray into the
original tree; the two colours in (S) therefore agree.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace System
variable {d : ℕ} (S : System d) (star : Fin d)

theorem admissible_prefix {m H : ℕ} (hm : m ≤ H) (x : S.forest.Tuple H)
    (hx : S.Admissible x) :
    S.Admissible (fun i => AtLevel.ancestor (S.forest.tree i) hm (x i)) := by
  have he : S.forest.ancestor hm '' S.forest.tupleSet x =
      S.forest.tupleSet (fun i => AtLevel.ancestor (S.forest.tree i) hm (x i)) := by
    ext z
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i, x i⟩, ⟨i, rfl⟩, rfl⟩
  exact (congrArg (S.BoringInterval 0) he).mp
    (((S.interval_split (Nat.zero_le m) hm _).mp hx).1)

/-- Refine while protecting a given finite collection of ambient
boundary tuples. Earlier decisions persist under containment. -/
theorem decide_finset {q k : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (hs : star ∈ S.profiled) (hcard : S.profiled.card = k + 1)
    (ih : ∀ e : ℕ, ∀ T : System e, T.profiled.card = k → T.DenseMatrixProperty)
    (R : S.SafeStrong) (hp : S.ZeroPadded star R) (n : ℕ)
    (P : Finset (S.forest.Tuple (R.levels n + 1))) :
    ∃ Q : S.SafeStrong, S.ZeroPadded star Q ∧ S.ProtectsThrough n Q R ∧
      ∀ b ∈ P, S.Boundary R n rfl b → S.Decides star colour Q b := by
  classical
  induction P using Finset.induction_on with
  | empty =>
      refine ⟨R, hp, S.protects_refl n R, ?_⟩
      intro b hb _
      simp at hb
  | @insert b P hb ihP =>
      obtain ⟨Q, hpQ, hQR, hP⟩ := ihP
      by_cases hboundary : S.Boundary R n rfl b
      · have he : R.levels n + 1 = Q.levels n + 1 :=
          congrArg (fun j : ℕ => j + 1) (hQR.2.1 n le_rfl).symm
        have hbQ : S.Boundary Q n he b := S.boundary_protected hQR rfl b hboundary
        have localStep : ∀ (m : ℕ) (hm : m = Q.levels n + 1)
            (a : S.forest.Tuple m), S.Boundary Q n hm a →
            ∃ A : S.SafeStrong, S.ZeroPadded star A ∧ S.ProtectsThrough n A Q ∧
              S.Decides star colour A a := by
          intro m hm a ha
          subst m
          exact Refinement.decide_boundary Q star colour hpQ hs hcard ih n a ha
        obtain ⟨A, hpA, hAQ, hA⟩ := localStep (R.levels n + 1) he b hbQ
        refine ⟨A, hpA, S.protects_trans hAQ hQR, ?_⟩
        intro a ha haB
        rcases Finset.mem_insert.mp ha with heq | hmem
        · subst a
          exact hA
        · exact S.decides_refines star hAQ.1 (hP a hmem haB)
      · refine ⟨Q, hpQ, hQR, ?_⟩
        intro a ha haB
        rcases Finset.mem_insert.mp ha with heq | hmem
        · subst a
          exact (hboundary haB).elim
        · exact hP a hmem haB

theorem decide_stage {q k : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (hs : star ∈ S.profiled) (hcard : S.profiled.card = k + 1)
    (ih : ∀ e : ℕ, ∀ T : System e, T.profiled.card = k → T.DenseMatrixProperty)
    (R : S.SafeStrong) (hp : S.ZeroPadded star R) (n : ℕ) :
    ∃ Q : S.SafeStrong, S.ZeroPadded star Q ∧ S.ProtectsThrough n Q R ∧
      ∀ b : S.forest.Tuple (R.levels n + 1),
        S.Boundary R n rfl b → S.Decides star colour Q b := by
  classical
  letI : Fintype (S.forest.Tuple (R.levels n + 1)) := Fintype.ofFinite _
  obtain ⟨Q, hpQ, hQR, hdec⟩ :=
    S.decide_finset star colour hs hcard ih R hp n
      (Finset.univ : Finset (S.forest.Tuple (R.levels n + 1)))
  exact ⟨Q, hpQ, hQR, fun b hb => hdec b (Finset.mem_univ b) hb⟩

/-- The protected limit has (S) whenever every stage has made
all its boundary decisions. This lemma uses only the geometry
and the already proved hereditary decision calculus. -/
theorem stabilized_limit {q : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (P : S.ProtectedSequence)
    (hp : ∀ n, S.ZeroPadded star (P.seq n))
    (hdec : ∀ n (b : S.forest.Tuple ((P.seq n).levels n + 1)),
      S.Boundary (P.seq n) n rfl b →
        S.Decides star colour (P.seq (n + 1)) b) :
    (Refinement.system P.limit).Stabilized star (Refinement.pullColour P.limit colour) := by
  let R := P.limit
  have hpR : S.ZeroPadded star R := P.limit_padded star hp
  intro n H hn v x hz ha
  let h := Nat.succ_le_of_lt hn
  let m := (P.seq n).levels n + 1
  have hnlevel : (P.seq n).levels n = R.levels n :=
    (P.protected_levels n n le_rfl).symm
  have hm0 : R.levels n ≤ m := by dsimp [m]; omega
  have hm1 : m ≤ R.levels (n + 1) := by
    have hh : R.levels n < R.levels (n + 1) := R.strict (Nat.lt_succ_self n)
    dsimp [m]
    omega
  let h1 := R.strict.monotone h
  let hmH := hm1.trans h1
  let X := Refinement.decodeTuple R x
  let y : (Refinement.forest R).Tuple (n + 1) :=
    fun i => AtLevel.ancestor ((Refinement.forest R).tree i) h (x i)
  let Y := Refinement.decodeTuple R y
  let b : S.forest.Tuple m :=
    fun i => AtLevel.ancestor (S.forest.tree i) hmH (X i)
  have hY (i : Fin d) : Y i = AtLevel.ancestor (S.forest.tree i) h1 (X i) :=
    Refinement.decode_ancestor R i h (x i)
  have hboundary : S.Boundary (P.seq n) n rfl b := by
    intro i
    let h0 : (P.seq n).levels n ≤ m := Nat.le_succ _
    let p := AtLevel.ancestor (S.forest.tree i) h0 (b i)
    let u := AtLevel.ancestor ((Refinement.forest R).tree i) hn.le (x i)
    have he : p.val = (Refinement.decode R i u).val := by
      calc
        p.val = (AtLevel.ancestor (S.forest.tree i) (h0.trans hmH) (X i)).val :=
          congrArg (fun w : AtLevel (S.forest.tree i) ((P.seq n).levels n) => w.val)
            (AtLevel.ancestor_comp _ h0 hmH (X i))
        _ = (AtLevel.ancestor (S.forest.tree i) (R.strict.monotone hn.le) (X i)).val :=
          AtLevel.ancestor_val_eq hnlevel rfl _ _ (X i) (X i) rfl
        _ = (Refinement.decode R i u).val :=
          (congrArg (fun w : AtLevel (S.forest.tree i) (R.levels n) => w.val)
            (Refinement.decode_ancestor R i hn.le (x i))).symm
    have hu := (P.limit_refines n).2 i (Refinement.decode_mem R i u)
    exact he.symm ▸ hu
  obtain ⟨c, hc⟩ := hdec n b hboundary
  have hXmem (i : Fin d) : (X i).val ∈ ((P.seq (n + 1)).strong i).carrier :=
    (P.limit_refines (n + 1)).2 i (Refinement.decode_mem R i (x i))
  have hYmem (i : Fin d) : (Y i).val ∈ ((P.seq (n + 1)).strong i).carrier :=
    (P.limit_refines (n + 1)).2 i (Refinement.decode_mem R i (y i))
  have hXabove (i : Fin d) : (b i).val ≤ (X i).val :=
    AtLevel.ancestor_le _ hmH (X i)
  have hYabove (i : Fin d) : (b i).val ≤ (Y i).val := by
    have hh := AtLevel.ancestor_le (S.forest.tree i) hm1 (Y i)
    have he : AtLevel.ancestor (S.forest.tree i) hm1 (Y i) = b i :=
      (congrArg (AtLevel.ancestor (S.forest.tree i) hm1) (hY i)).trans
        (AtLevel.ancestor_comp _ hm1 h1 (X i))
    rw [he] at hh
    exact hh
  let w := Refinement.decode R star v
  have hXzero : X star = S.forest.zeroTo star (R.strict.monotone hn.le) w :=
    (congrArg (Refinement.decode R star) hz).trans
      (Refinement.decode_zeroTo_padded R star hpR hn.le v)
  have hbzero : b star = S.forest.zeroTo star hm0 w :=
    (congrArg (AtLevel.ancestor (S.forest.tree star) hmH) hXzero).trans
      (S.forest.zeroTo_ancestor star hm0 hmH w)
  have hXray : X star = S.forest.zeroTo star hmH (b star) :=
    hXzero.trans ((congrArg (S.forest.zeroTo star hmH) hbzero).trans
      (S.forest.zeroTo_comp star hm0 hmH w)).symm
  have hYray : Y star = S.forest.zeroTo star hm1 (b star) :=
    ((hY star).trans (congrArg (AtLevel.ancestor (S.forest.tree star) h1) hXray)).trans
      (S.forest.zeroTo_ancestor star hm1 h1 (b star))
  have hXa : S.Admissible X := (Refinement.admissible_iff R x).mp ha
  have hYa : S.Admissible Y := by
    have he : Y = fun i => AtLevel.ancestor (S.forest.tree i) h1 (X i) := funext hY
    exact he.symm ▸ S.admissible_prefix h1 X hXa
  exact (hc (R.levels H) hmH X hXmem hXabove hXray hXa).trans
    (hc (R.levels (n + 1)) hm1 Y hYmem hYabove hYray hYa).symm

/-- Construct the protected sequence by the finite stage theorem.
There is no circular use of the full-dimensional dense theorem. -/
theorem exists_stabilized_refinement {q k : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (hs : star ∈ S.profiled) (hcard : S.profiled.card = k + 1)
    (ih : ∀ e : ℕ, ∀ T : System e, T.profiled.card = k → T.DenseMatrixProperty) :
    ∃ R : S.SafeStrong,
      (Refinement.system R).Stabilized star (Refinement.pullColour R colour) := by
  classical
  let A := {R : S.SafeStrong // S.ZeroPadded star R}
  have step : ∀ (n : ℕ) (R : A), ∃ Q : A,
      S.ProtectsThrough n Q.val R.val ∧
      ∀ b : S.forest.Tuple (R.val.levels n + 1),
        S.Boundary R.val n rfl b → S.Decides star colour Q.val b := by
    intro n R
    obtain ⟨Q, hpQ, hQR, hdec⟩ :=
      S.decide_stage star colour hs hcard ih R.val R.property n
    exact ⟨⟨Q, hpQ⟩, hQR, hdec⟩
  choose next hnext using step
  let root : A := ⟨(S.zeroSchedule id strictMono_id).safeStrong,
    S.zeroSchedule_padded star id strictMono_id⟩
  let seq : ℕ → A := Nat.rec root (fun n R => next n R)
  have hstep (n : ℕ) :
      S.ProtectsThrough n (seq (n + 1)).val (seq n).val ∧
      ∀ b : S.forest.Tuple ((seq n).val.levels n + 1),
        S.Boundary (seq n).val n rfl b → S.Decides star colour (seq (n + 1)).val b :=
    hnext n (seq n)
  let P : S.ProtectedSequence := {
    seq := fun n => (seq n).val
    descending := fun n => (hstep n).1.1
    protected_approx := fun n => (hstep n).1.2.2
    protected_levels := fun n => (hstep n).1.2.1 }
  exact ⟨P.limit, S.stabilized_limit star colour P (fun n => (seq n).property)
    (fun n => (hstep n).2)⟩

end System

/-- The actual preliminary stabilization theorem. -/
theorem stabilizationStep : StabilizationStep := by
  intro k ih d S hk star hs q colour
  exact S.exists_stabilized_refinement star colour hs hk ih

/-- Dense matrices with boring extensions, for arbitrary finite
dimension and arbitrary locally finite pruned tree shapes. -/
theorem denseMatrix (d : ℕ) (S : System d) : S.DenseMatrixProperty :=
  denseMatrix_of_stabilization stabilizationStep d S

end
end AxiomatizedMilliken
