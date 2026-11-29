import AxiomatizedMilliken.Aged.AgedRows
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Countable

/-!
# Fair finite-stage construction of a left-dense presentation

A request is just a length, a unary colour and a word of that
length. Revisit each request at arbitrarily late stages using
the natural-number pairing function. At a stage where the request
is compatible with the existing base, realize it with zero padding.
Otherwise add a fixed allowed unary colour with all-zero relations.

This proves left-density on the actual finite-prefix models; the
ordinary Fraïssé extension property and age equality are a separate
final step, not a premise of the construction.
-/

namespace AxiomatizedMilliken.Aged
open Model
noncomputable section

variable {P : Palette} {K : ModelClass P}

namespace Model

theorem eq_of_colours {V : Type} {A B : Model P V}
    (hu : A.unary = B.unary) (hr : A.rel = B.rel) : A = B := by
  cases A
  cases B
  cases hu
  cases hr
  rfl

def finitePrefix {m n : ℕ} (B : Model P (Fin n)) (h : m ≤ n) :
    Model P (Fin m) :=
  B.pull (Fin.castLE h)

def finitePrefixEmb {m n : ℕ} (B : Model P (Fin n)) (h : m ≤ n) :
    Emb (B.finitePrefix h) B :=
  Emb.pullEmbedding B (Fin.castLE h) (by
    intro x y he
    exact Fin.ext (congrArg (fun z : Fin n => z.val) he))

theorem old_finitePrefix {n : ℕ} (B : Model P (Fin (n+1))) :
    B.old = B.finitePrefix (Nat.le_succ n) := rfl

end Model

def Allowed {n : ℕ} (B : Model P (Fin n))
    (u : P.Unary) (w : Words P n) : Prop :=
  K ((singleton u).glue B (fun _ => w))

def padded {m n : ℕ} (w : Words P m) : Words P n :=
  fun i => if h : i.val < m then w ⟨i.val,h⟩ else P.zero

theorem padded_old {m n : ℕ} (h : m ≤ n) (w : Words P m) (i : Fin m) :
    padded (n := n) w (Fin.castLE h i) = w i := by
  unfold padded
  change (if hi : i.val < m then w ⟨i.val,hi⟩ else P.zero) = w i
  rw [dif_pos i.isLt] <;> rfl

theorem padded_new {m n : ℕ} (w : Words P m) (i : Fin n) (hi : m ≤ i.val) :
    padded w i = P.zero := by
  unfold padded
  rw [dif_neg (Nat.not_lt_of_ge hi)]

/-- Adding new base vertices with only zero relations to the
future test preserves its entire labelled age. The new glue is
the free amalgam of the old glue and the enlarged base. -/
theorem age_pad (hh : Hereditary K) (hf : FreeClosed K)
    {L : Type} {m n : ℕ} (B : Model P (Fin n)) (h : m ≤ n) (hB : K B)
    (f : L → Words P m) :
    age K B (fun l => padded (n := n) (f l)) =
      age K (B.finitePrefix h) f := by
  apply Set.Subset.antisymm
  · exact age_subset_of_base_embedding K hh (B.finitePrefixEmb h) _ _
      (fun l i => padded_old h (f l) i)
  · intro t ht
    let A := t.model.glue B (fun v => padded (n := n) (f (t.label v)))
    let C := t.model.glue (B.finitePrefix h) (fun v => f (t.label v))
    let e : Emb C A := Model.glueEmbedding (Model.Emb.id _) (B.finitePrefixEmb h)
      (fun v i => padded_old h (f (t.label v)) i)
    let g : Emb B A := Model.glueRight t.model B _
    have hCover : A.FreeCover (Set.range e.toFun) (Set.range g.toFun) := by
      constructor
      · intro x
        cases x with
        | inl v => exact Or.inl ⟨Sum.inl v,rfl⟩
        | inr i => exact Or.inr ⟨i,rfl⟩
      · intro x hx y hy
        cases x with
        | inr i => exact (hx.2 ⟨i,rfl⟩).elim
        | inl v =>
          cases y with
          | inl t => exact (hy.2 ⟨Sum.inl t,rfl⟩).elim
          | inr i =>
            have hi : m ≤ i.val := by
              by_contra hn
              have hlt : i.val < m := Nat.lt_of_not_ge hn
              exact hy.2 ⟨Sum.inr (⟨i.val,hlt⟩ : Fin m),
                congrArg Sum.inr (Fin.ext rfl)⟩
            exact padded_new (f (t.label v)) i hi
    exact free_of_embedding_cover K hh hf e g hCover ht hB

/-- The one-point request case of age_pad. -/
theorem allowed_pad (hh : Hereditary K) (hf : FreeClosed K)
    {m n : ℕ} (B : Model P (Fin n)) (h : m ≤ n) (hB : K B)
    (u : P.Unary) (w : Words P m)
    (hw : Allowed (K := K) (B.finitePrefix h) u w) :
    Allowed (K := K) B u (padded w) := by
  have ha := age_pad hh hf B h hB (fun _ : Unit => w)
  exact ((age_eq_iff K hh B (B.finitePrefix h) _ _).mp ha
    (singleton u) (id : Unit → Unit)).mpr hw

/-- Reindex the one-point glue with the new vertex last. -/
def addVertex (n : ℕ) : Fin (n+1) ≃ Unit ⊕ Fin n where
  toFun := Fin.lastCases (Sum.inl ()) Sum.inr
  invFun := Sum.elim (fun _ => Fin.last n) Fin.castSucc
  left_inv := by
    intro i
    cases i using Fin.lastCases <;> simp
  right_inv := by
    intro x
    cases x with
    | inl u =>
      cases u
      simp
    | inr i => simp

def extendModel {n : ℕ} (B : Model P (Fin n))
    (u : P.Unary) (w : Words P n) : Model P (Fin (n+1)) :=
  ((singleton u).glue B (fun _ => w)).pull (addVertex n)

theorem extend_old {n : ℕ} (B : Model P (Fin n))
    (u : P.Unary) (w : Words P n) : (extendModel B u w).old = B := by
  apply Model.eq_of_colours
  · funext i
    change (((singleton u).glue B (fun _ => w)).unary
      (addVertex n i.castSucc)) = B.unary i
    simp [addVertex,Model.glue]
  · funext i j
    change (((singleton u).glue B (fun _ => w)).rel
      (addVertex n i.castSucc) (addVertex n j.castSucc)) = B.rel i j
    simp [addVertex,Model.glue]

theorem extend_unary {n : ℕ} (B : Model P (Fin n))
    (u : P.Unary) (w : Words P n) :
    (extendModel B u w).unary (Fin.last n) = u := by
  simp [extendModel,Model.pull,addVertex,Model.glue,singleton]

theorem extend_coding {n : ℕ} (B : Model P (Fin n))
    (u : P.Unary) (w : Words P n) :
    lastCode (extendModel B u w) = w := by
  funext i
  simp [lastCode,extendModel,Model.pull,addVertex,Model.glue]

theorem extend_good (hh : Hereditary K) {n : ℕ} (B : Model P (Fin n))
    (u : P.Unary) (w : Words P n) (h : Allowed (K := K) B u w) :
    K (extendModel B u w) :=
  hh h ⟨Model.Emb.pullEmbedding _ (addVertex n) (addVertex n).injective⟩

theorem allowed_empty (hh : Hereditary K) (B : Model P (Fin 0))
    (u : P.Unary) (hu : K (singleton u)) :
    Allowed (K := K) B u Fin.elim0 := by
  let e := Model.glueLeft (singleton u) B (fun _ => Fin.elim0)
  apply (good_iff_of_surjective K hh e ?_).mp hu
  intro x
  cases x with
  | inl v => exact ⟨v,rfl⟩
  | inr i => exact Fin.elim0 i

theorem allowed_zero (hh : Hereditary K) (hf : FreeClosed K)
    {n : ℕ} (B : Model P (Fin n)) (hB : K B)
    (u : P.Unary) (hu : K (singleton u)) :
    Allowed (K := K) B u (fun _ => P.zero) := by
  have h := allowed_pad hh hf B (Nat.zero_le n) hB u Fin.elim0
    (allowed_empty hh (B.finitePrefix (Nat.zero_le n)) u hu)
  have he : padded (n := n) (Fin.elim0 : Words P 0) = fun _ => P.zero := by
    funext i
    exact padded_new _ _ (Nat.zero_le _)
  rw [he] at h
  exact h

theorem allowed_singleton_of_nonempty (hh : Hereditary K)
    {V : Type} [Finite V] (A : Model P V) (hA : K A) (v : V) :
    K (singleton (A.unary v)) := by
  apply hh hA
  exact ⟨{
    toFun := fun _ => v
    injective := fun x y _ => Subsingleton.elim x y
    map_unary := fun _ => rfl
    map_rel := fun _ _ => A.diagonal v }⟩

structure Request (P : Palette) where
  length : ℕ
  unary : P.Unary
  word : Words P length

def Request.asSigma (q : Request P) : Σ n : ℕ, P.Unary × Words P n :=
  ⟨q.length,q.unary,q.word⟩

theorem Request.asSigma_injective : Function.Injective (Request.asSigma (P := P)) := by
  rintro ⟨n,u,w⟩ ⟨m,v,z⟩ h
  have hn : n = m := congrArg Sigma.fst h
  subst m
  have hpair : (u,w) = (v,z) := eq_of_heq (Sigma.mk.inj h).2
  cases hpair
  rfl

instance : Countable (Request P) := by
  letI := P.finiteUnary
  letI := P.finiteBinary
  exact Request.asSigma_injective.countable

/-- Every request recurs cofinally, even if the set of requests is
finite or the injection into the naturals is not surjective. -/
def requestAt (e : Request P → ℕ) (fallback : Request P) (n : ℕ) :
    Request P := by
  classical
  exact if h : ∃ q, e q = (Nat.unpair n).1 then Classical.choose h else fallback

theorem requestAt_pair (e : Request P → ℕ) (he : Function.Injective e)
    (fallback q : Request P) (b : ℕ) :
    requestAt e fallback (Nat.pair (e q) b) = q := by
  classical
  unfold requestAt
  rw [Nat.unpair_pair]
  let h : ∃ q', e q' = e q := ⟨q,rfl⟩
  rw [dif_pos h]
  exact he (Classical.choose_spec h)

theorem request_cofinally (e : Request P → ℕ) (he : Function.Injective e)
    (fallback q : Request P) (B : ℕ) :
    ∃ n ≥ B, requestAt e fallback n = q :=
  ⟨Nat.pair (e q) B,Nat.right_le_pair _ _,requestAt_pair e he fallback q B⟩

structure StageChoice {n : ℕ} (B : Model P (Fin n)) where
  unary : P.Unary
  word : Words P n
  allowed : Allowed (K := K) B unary word

def chooseRequest (hh : Hereditary K) (hf : FreeClosed K)
    (u0 : P.Unary) (hu0 : K (singleton u0))
    {n : ℕ} (B : Model P (Fin n)) (hB : K B) (q : Request P) :
    StageChoice (K := K) B := by
  classical
  exact if h : q.length ≤ n then
    if ha : Allowed (K := K) (B.finitePrefix h) q.unary q.word then
      ⟨q.unary,padded q.word,allowed_pad hh hf B h hB q.unary q.word ha⟩
    else ⟨u0,fun _ => P.zero,allowed_zero hh hf B hB u0 hu0⟩
  else ⟨u0,fun _ => P.zero,allowed_zero hh hf B hB u0 hu0⟩

theorem chooseRequest_realizes (hh : Hereditary K) (hf : FreeClosed K)
    (u0 : P.Unary) (hu0 : K (singleton u0))
    {n : ℕ} (B : Model P (Fin n)) (hB : K B) (q : Request P)
    (h : q.length ≤ n)
    (ha : Allowed (K := K) (B.finitePrefix h) q.unary q.word) :
    (chooseRequest hh hf u0 hu0 B hB q).unary = q.unary ∧
      (chooseRequest hh hf u0 hu0 B hB q).word = padded q.word := by
  classical
  unfold chooseRequest
  rw [dif_pos h,dif_pos ha]
  exact ⟨rfl,rfl⟩

def emptyModel : Model P (Fin 0) where
  unary := Fin.elim0
  rel x := Fin.elim0 x
  diagonal x := Fin.elim0 x
  reverse x := Fin.elim0 x

/-- A chain of actual good finite bases, with no limit assumed. -/
def states (hh : Hereditary K) (hf : FreeClosed K) (he : EmptyGood K)
    (u0 : P.Unary) (hu0 : K (singleton u0))
    (schedule : ℕ → Request P) :
    (n : ℕ) → {B : Model P (Fin n) // K B}
  | 0 => ⟨emptyModel,he emptyModel⟩
  | n+1 =>
      let B := states hh hf he u0 hu0 schedule n
      let c := chooseRequest hh hf u0 hu0 B.val B.property (schedule n)
      ⟨extendModel B.val c.unary c.word,
        extend_good hh B.val c.unary c.word c.allowed⟩

theorem states_old (hh : Hereditary K) (hf : FreeClosed K) (he : EmptyGood K)
    (u0 : P.Unary) (hu0 : K (singleton u0)) (schedule : ℕ → Request P) (n : ℕ) :
    (states hh hf he u0 hu0 schedule (n+1)).val.old =
      (states hh hf he u0 hu0 schedule n).val :=
  extend_old _ _ _

end
end AxiomatizedMilliken.Aged
