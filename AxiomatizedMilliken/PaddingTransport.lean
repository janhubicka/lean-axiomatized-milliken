import AxiomatizedMilliken.EraseConstraint
import AxiomatizedMilliken.RefinementComposition
import AxiomatizedMilliken.GraftAgreement

/-!
# Literal-zero padding through composition and fusion

The protected spectator is a genuine row of the old forest.
For a zero-padded refinement, intrinsic zero paths decode to
literal old zero paths. Thus zero-padded refinements compose.
The property is finite at every root and gap and is retained by
the checked protected fusion limit.

These facts are geometric, and do not use a Ramsey hypothesis.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Forest
variable {d : ℕ} (F : Forest d)

theorem zeroTo_one (i : Fin d) {n : ℕ} (x : AtLevel (F.tree i) n) :
    F.zeroTo i (Nat.le_succ n) x = F.zeroStep i x := by
  rw [F.zeroTo_succ i (le_refl n), Forest.zeroTo_self]

end Forest

namespace AtLevel

/-- Raw ancestors are independent of the chosen equal-height casts.
This is convenient when passing to a protected fusion limit. -/
theorem ancestor_val_eq {T : AmbientTree} {m n m' n' : ℕ}
    (hm : m = m') (hn : n = n') (h : m ≤ n) (h' : m' ≤ n')
    (x : AtLevel T n) (y : AtLevel T n') (he : x.val = y.val) :
    (ancestor T h x).val = (ancestor T h' y).val := by
  subst m'
  subst n'
  have hxy : x = y := Subtype.ext he
  subst y
  rfl

end AtLevel

namespace Cone
variable {d e m : ℕ} (F : Forest d) (roots : Fin e → F.Node m)

theorem decode_zeroTo (i : Fin e) {n H : ℕ} (h : n ≤ H)
    (x : AtLevel ((forest F roots).tree i) n) :
    (decode F (roots i) ((forest F roots).zeroTo i h x)).val =
      F.zeroTo (roots i).1 (Nat.add_le_add_left h m) (decode F (roots i) x).val := by
  induction H, h using Nat.le_induction with
  | base => rw [Forest.zeroTo_self, Forest.zeroTo_self]
  | succ H h ih =>
      calc
        (decode F (roots i) ((forest F roots).zeroTo i (Nat.le_succ_of_le h) x)).val =
            (decode F (roots i) ((forest F roots).zeroStep i
              ((forest F roots).zeroTo i h x))).val :=
          congrArg (fun y => (decode F (roots i) y).val)
            ((forest F roots).zeroTo_succ i h x)
        _ = F.zeroStep (roots i).1 (decode F (roots i)
            ((forest F roots).zeroTo i h x)).val := decode_zeroStep F roots i _
        _ = F.zeroStep (roots i).1
            (F.zeroTo (roots i).1 (Nat.add_le_add_left h m) (decode F (roots i) x).val) :=
          congrArg (F.zeroStep (roots i).1) ih
        _ = _ := (F.zeroTo_succ (roots i).1 (Nat.add_le_add_left h m) _).symm

end Cone

namespace Refinement
variable {d : ℕ} {S : System d} (R : S.SafeStrong) (star : Fin d)

theorem decode_zeroStep_padded (hp : S.ZeroPadded star R) {n : ℕ}
    (x : AtLevel ((forest R).tree star) n) :
    decode R star ((forest R).zeroStep star x) =
      S.forest.zeroTo star (R.strict.monotone (Nat.le_succ n)) (decode R star x) := by
  let y := (forest R).zeroStep star x
  let h := Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n))
  have hy := hp.2 n (decode R star y) (decode_mem R star y)
  change decode R star y = S.forest.zeroTo star h
    (AtLevel.ancestor (S.forest.tree star) h (decode R star y)) at hy
  calc
    decode R star y = S.forest.zeroTo star h
        (AtLevel.ancestor (S.forest.tree star) h (decode R star y)) := hy
    _ = S.forest.zeroTo star h (S.forest.zeroStep star (decode R star x)) :=
      congrArg (S.forest.zeroTo star h) (decode_zero_first R star x)
    _ = S.forest.zeroTo star h
        (S.forest.zeroTo star (Nat.le_succ (R.levels n)) (decode R star x)) :=
      congrArg (S.forest.zeroTo star h) (S.forest.zeroTo_one star _).symm
    _ = _ := S.forest.zeroTo_comp star (Nat.le_succ (R.levels n)) h _

theorem decode_zeroTo_padded (hp : S.ZeroPadded star R) {n H : ℕ} (h : n ≤ H)
    (x : AtLevel ((forest R).tree star) n) :
    decode R star ((forest R).zeroTo star h x) =
      S.forest.zeroTo star (R.strict.monotone h) (decode R star x) := by
  induction H, h using Nat.le_induction with
  | base => rw [Forest.zeroTo_self, Forest.zeroTo_self]
  | succ H h ih =>
      calc
        decode R star ((forest R).zeroTo star (Nat.le_succ_of_le h) x) =
            decode R star ((forest R).zeroStep star ((forest R).zeroTo star h x)) :=
          congrArg (decode R star) ((forest R).zeroTo_succ star h x)
        _ = S.forest.zeroTo star (R.strict.monotone (Nat.le_succ H))
            (decode R star ((forest R).zeroTo star h x)) :=
          decode_zeroStep_padded R star hp _
        _ = S.forest.zeroTo star (R.strict.monotone (Nat.le_succ H))
            (S.forest.zeroTo star (R.strict.monotone h) (decode R star x)) :=
          congrArg (S.forest.zeroTo star (R.strict.monotone (Nat.le_succ H))) ih
        _ = _ := S.forest.zeroTo_comp star (R.strict.monotone h)
            (R.strict.monotone (Nat.le_succ H)) _

theorem composed_node_exists (Q : (system R).SafeStrong) (i : Fin d) (k : ℕ)
    (x : AtLevel (S.forest.tree i) ((compose R Q).levels k))
    (hx : x.val ∈ ((compose R Q).strong i).carrier) :
    ∃ y : AtLevel ((forest R).tree i) (Q.levels k),
      y.val ∈ (Q.strong i).carrier ∧ decode R i y = x := by
  have hm : (⟨i, x⟩ : S.forest.Node ((compose R Q).levels k)) ∈
      S.selectedNodes (compose R Q).strong ((compose R Q).levels k) := hx
  have he := compose_frontier R Q k
  have hmem := he ▸ hm
  obtain ⟨⟨j, y⟩, hy, hz⟩ := hmem
  have hij : j = i := congrArg Sigma.fst hz
  subst j
  exact ⟨y, hy, eq_of_heq (Sigma.mk.inj hz).2⟩

theorem compose_padded (Q : (system R).SafeStrong)
    (hp : S.ZeroPadded star R) (hq : (system R).ZeroPadded star Q) :
    S.ZeroPadded star (compose R Q) := by
  constructor
  · intro x hx
    obtain ⟨y, hy, he⟩ := composed_node_exists R Q star 0 x hx
    let u := (system R).rootAt star
    have hy' : y = (forest R).zeroTo star (Nat.zero_le _) u := hq.1 y hy
    have hu := hp.1 (decode R star u) (decode_mem R star u)
    have hdy : decode R star y =
        decode R star ((forest R).zeroTo star (Nat.zero_le (Q.levels 0)) u) :=
      congrArg (fun z : AtLevel ((forest R).tree star) (Q.levels 0) => decode R star z) hy'
    let h := Nat.zero_le (Q.levels 0)
    let h' := R.strict.monotone h
    have h1 : decode R star ((forest R).zeroTo star h u) =
        S.forest.zeroTo star h' (decode R star u) :=
      decode_zeroTo_padded R star hp h u
    have h2 : S.forest.zeroTo star h' (decode R star u) =
        S.forest.zeroTo star h'
          (S.forest.zeroTo star (Nat.zero_le (R.levels 0)) (S.rootAt star)) :=
      congrArg (S.forest.zeroTo star h') hu
    have h3 := S.forest.zeroTo_comp star (Nat.zero_le (R.levels 0)) h' (S.rootAt star)
    change x = S.forest.zeroTo star (Nat.zero_le (R.levels (Q.levels 0))) (S.rootAt star)
    exact he.symm.trans (hdy.trans (h1.trans (h2.trans h3)))
  · intro k x hx
    obtain ⟨y, hy, he⟩ := composed_node_exists R Q star (k + 1) x hx
    let n := Q.levels k
    let H := Q.levels (k + 1)
    let h : n + 1 ≤ H := Nat.succ_le_of_lt (Q.strict (Nat.lt_succ_self k))
    let u := AtLevel.ancestor ((forest R).tree star) h y
    let e : R.levels n + 1 ≤ R.levels (n + 1) :=
      Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self n))
    let f : R.levels (n + 1) ≤ R.levels H := R.strict.monotone h
    have hy' : y = (forest R).zeroTo star h u := hq.2 k y hy
    have hd : decode R star u = S.forest.zeroTo star e
        (AtLevel.ancestor (S.forest.tree star) e (decode R star u)) :=
      hp.2 n (decode R star u) (decode_mem R star u)
    have hanc : AtLevel.ancestor (S.forest.tree star) e (decode R star u) =
        AtLevel.ancestor (S.forest.tree star) (e.trans f) x := by
      have hdu : decode R star u = AtLevel.ancestor (S.forest.tree star) f (decode R star y) :=
        decode_ancestor R star h y
      rw [hdu, AtLevel.ancestor_comp, he]
    have hdy : decode R star y = decode R star ((forest R).zeroTo star h u) :=
      congrArg (fun z : AtLevel ((forest R).tree star) H => decode R star z) hy'
    have h1 : decode R star ((forest R).zeroTo star h u) =
        S.forest.zeroTo star f (decode R star u) :=
      decode_zeroTo_padded R star hp h u
    have h2 : S.forest.zeroTo star f (decode R star u) =
        S.forest.zeroTo star f (S.forest.zeroTo star e
          (AtLevel.ancestor (S.forest.tree star) e (decode R star u))) :=
      congrArg (S.forest.zeroTo star f) hd
    have h3 := S.forest.zeroTo_comp star e f
      (AtLevel.ancestor (S.forest.tree star) e (decode R star u))
    have h4 := congrArg (S.forest.zeroTo star (e.trans f)) hanc
    change x = S.forest.zeroTo star (e.trans f)
      (AtLevel.ancestor (S.forest.tree star) (e.trans f) x)
    exact he.symm.trans (hdy.trans (h1.trans (h2.trans (h3.trans h4))))

end Refinement

namespace System
variable {d : ℕ} {S : System d}

/-- Same selected heights and selected endpoints imply the same
padding at the relevant gap, regardless of the other coordinates. -/
theorem ProtectedSequence.limit_padded (P : ProtectedSequence S) (star : Fin d)
    (hp : ∀ n, S.ZeroPadded star (P.seq n)) :
    S.ZeroPadded star P.limit := by
  constructor
  · intro x hx
    let A := P.seq 1
    have hlev : P.limit.levels 0 = A.levels 0 := rfl
    let y : AtLevel (S.forest.tree star) (A.levels 0) :=
      AtLevel.castHeight hlev x
    have hm : x.val ∈ (P.limitTree star).sourceLevel 0 :=
      ⟨hx, x.property.trans (congrFun (P.limit_synchronized star) 0).symm⟩
    rw [P.limit_sourceLevel star 0] at hm
    have hy := (hp 1).1 y hm.1
    apply Subtype.ext
    exact congrArg (fun z : AtLevel (S.forest.tree star) (A.levels 0) => z.val) hy
  · intro k x hx
    let A := P.seq (k + 2)
    have hlev : P.limit.levels (k + 1) = A.levels (k + 1) := rfl
    have hprev : P.limit.levels k = A.levels k :=
      (P.protected_levels (k + 1) k (Nat.le_succ k)).symm
    let y : AtLevel (S.forest.tree star) (A.levels (k + 1)) :=
      AtLevel.castHeight hlev x
    have hm : x.val ∈ (P.limitTree star).sourceLevel (k + 1) :=
      ⟨hx, x.property.trans (congrFun (P.limit_synchronized star) (k + 1)).symm⟩
    rw [P.limit_sourceLevel star (k + 1)] at hm
    have hy := (hp (k + 2)).2 k y hm.1
    let h := Nat.succ_le_of_lt (A.strict (Nat.lt_succ_self k))
    let h' := Nat.succ_le_of_lt (P.limit.strict (Nat.lt_succ_self k))
    let u := AtLevel.ancestor (S.forest.tree star) h y
    let v := AtLevel.ancestor (S.forest.tree star) h' x
    have huv : u.val = v.val :=
      AtLevel.ancestor_val_eq
        (congrArg (fun j : ℕ => j + 1) hprev.symm) hlev.symm h h' y x rfl
    have he : y.val = S.forest.iterZero star u.val
        (A.levels (k + 1) - (A.levels k + 1)) :=
      congrArg (fun z : AtLevel (S.forest.tree star) (A.levels (k + 1)) => z.val) hy
    apply Subtype.ext
    change x.val = S.forest.iterZero star v.val
      (P.limit.levels (k + 1) - (P.limit.levels k + 1))
    have hlen : A.levels (k + 1) - (A.levels k + 1) =
        P.limit.levels (k + 1) - (P.limit.levels k + 1) := by omega
    exact he.trans (congrArg₂ (S.forest.iterZero star) huv hlen)

end System
end
end AxiomatizedMilliken
