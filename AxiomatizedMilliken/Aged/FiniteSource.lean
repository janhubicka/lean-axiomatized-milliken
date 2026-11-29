import AxiomatizedMilliken.Aged.RelativeTheorem

/-!
# Arbitrary finite source structures

Every good enumerated finite structure is an exact initial segment
of a good infinite presentation: append isolated vertices of an
allowed unary colour. This does not require the source to be
left-dense. The target supplies an allowed singleton and the
empty structure.

We give an intrinsic finite-source embedding type, with its
finite-base age tests and coding data computed from the supplied
finite model, not from an assumed infinite continuation. Its
equivalence with AgedPrefix for any completing presentation
commutes with postcomposition. Thus the finite-height theorem
applies to the original finite structure itself.
-/

namespace AxiomatizedMilliken.Aged
open Model
noncomputable section

variable {P : Palette} {K : ModelClass P}

/-- The all-neutral constant-unary model belongs to the class
in every finite cardinality once its singleton does. -/
def neutralModel (u : P.Unary) (V : Type) : Model P V where
  unary _ := u
  rel _ _ := P.zero
  diagonal _ := rfl
  reverse _ _ := P.flip_zero.symm

theorem neutral_good (hh : Hereditary K) (hf : FreeClosed K)
    (he : EmptyGood K) (u : P.Unary) (hu : K (singleton u))
    (V : Type) [Finite V] : K (neutralModel u V) := by
  obtain ⟨F,hF,hiff⟩ := (freeClosed_iff_forb K hh he).mp hf
  apply (hiff (neutralModel u V)).mpr
  intro W _ D hD hemb
  obtain ⟨e⟩ := hemb
  obtain ⟨w⟩ := (hF D hD).1
  have hall (v : W) : v = w := by
    by_contra hne
    apply (hF D hD).2 v w hne
    exact (e.map_rel v w).symm
  let g : Emb D (singleton u) := {
    toFun := fun _ => ()
    injective := fun x y _ => (hall x).trans (hall y).symm
    map_unary := fun x => e.map_unary x
    map_rel := fun x y => e.map_rel x y }
  exact ((hiff (singleton u)).mp hu) D hD ⟨g⟩

/-- Append countably many isolated vertices with the fixed allowed
unary colour to the original enumerated finite structure. -/
def completeModel {k : ℕ} (D : Model P (Fin k)) (u : P.Unary) :
    Model P ℕ where
  unary x := if h : x < k then D.unary ⟨x,h⟩ else u
  rel x y := if hx : x < k then
    if hy : y < k then D.rel ⟨x,hx⟩ ⟨y,hy⟩ else P.zero
    else P.zero
  diagonal x := by
    by_cases h : x < k
    · simp only [dif_pos h]
      exact D.diagonal _
    · simp only [dif_neg h]
  reverse x y := by
    by_cases hx : x < k <;> by_cases hy : y < k
    · simp only [dif_pos hx,dif_pos hy]
      exact D.reverse _ _
    · simp only [dif_pos hx,dif_neg hy,P.flip_zero]
    · simp only [dif_neg hx,dif_pos hy,P.flip_zero]
    · simp only [dif_neg hx,dif_neg hy,P.flip_zero]

theorem completeModel_initial {k : ℕ} (D : Model P (Fin k)) (u : P.Unary) :
    (completeModel D u).initialModel k = D := by
  apply Model.eq_of_colours
  · funext i
    change (if h : i.val < k then D.unary ⟨i.val,h⟩ else u) = D.unary i
    rw [dif_pos i.isLt] <;> rfl
  · funext i j
    change (if hi : i.val < k then
      if hj : j.val < k then D.rel ⟨i.val,hi⟩ ⟨j.val,hj⟩ else P.zero
      else P.zero) = D.rel i j
    rw [dif_pos i.isLt,dif_pos j.isLt] <;> rfl

theorem completeModel_good (hh : Hereditary K) (hf : FreeClosed K)
    (he : EmptyGood K) {k : ℕ} (D : Model P (Fin k)) (hD : K D)
    (u : P.Unary) (hu : K (singleton u)) (n : ℕ) :
    K ((completeModel D u).initialModel n) := by
  let C := (completeModel D u).initialModel n
  let S : Set (Fin n) := {i | i.val < k}
  let T : Set (Fin n) := {i | k ≤ i.val}
  have hcover : C.FreeCover S T := by
    constructor
    · intro i
      exact lt_or_ge i.val k
    · intro x hx y hy
      have hx' : x.val < k := hx.1
      have hy' : ¬ y.val < k := Nat.not_lt_of_ge hy.1
      change (completeModel D u).rel x.val y.val = P.zero
      simp only [completeModel,dif_pos hx',dif_neg hy']
  let e : Emb (C.restrict S) D := {
    toFun := fun x => ⟨x.val.val,x.property⟩
    injective := by
      intro x y h
      apply Subtype.ext
      apply Fin.ext
      exact congrArg (fun z : Fin k => z.val) h
    map_unary := by
      intro x
      change D.unary ⟨x.val.val,x.property⟩ =
        (if h : x.val.val < k then D.unary ⟨x.val.val,h⟩ else u)
      rw [dif_pos (show x.val.val < k from x.property)]
    map_rel := by
      intro x y
      change D.rel ⟨x.val.val,x.property⟩ ⟨y.val.val,y.property⟩ =
        (if hx : x.val.val < k then
          if hy : y.val.val < k then D.rel ⟨x.val.val,hx⟩ ⟨y.val.val,hy⟩ else P.zero
          else P.zero)
      rw [dif_pos (show x.val.val < k from x.property),
        dif_pos (show y.val.val < k from y.property)] }
  let g : Emb (C.restrict T) (neutralModel u (Fin n)) := {
    toFun := Subtype.val
    injective := Subtype.val_injective
    map_unary := by
      intro x
      change u = (if h : x.val.val < k then D.unary ⟨x.val.val,h⟩ else u)
      rw [dif_neg (Nat.not_lt_of_ge x.property)]
    map_rel := by
      intro x y
      change P.zero = (if hx : x.val.val < k then
        if hy : y.val.val < k then D.rel ⟨x.val.val,hx⟩ ⟨y.val.val,hy⟩ else P.zero
        else P.zero)
      rw [dif_neg (Nat.not_lt_of_ge x.property)] }
  exact hf C S T hcover (hh hD ⟨e⟩)
    (hh (neutral_good hh hf he u hu (Fin n)) ⟨g⟩)

/-- Every finite good model extends to a good presentation with
exactly the given prefix. The target need only be good; it gives
the empty model and an allowed singleton. -/
theorem finite_source_completion (hh : Hereditary K) (hf : FreeClosed K)
    (B : GoodPresentation K) {k : ℕ} (D : Model P (Fin k)) (hD : K D) :
    ∃ A : GoodPresentation K, A.model.initialModel k = D := by
  have he : EmptyGood K := by
    intro V _ _ C
    exact hh (B.good 0) ⟨{
      toFun := fun v => isEmptyElim v
      injective := fun v => isEmptyElim v
      map_unary := fun v => isEmptyElim v
      map_rel := fun v => isEmptyElim v }⟩
  let u := B.model.unary 0
  have hu : K (singleton u) :=
    allowed_singleton_of_nonempty hh (B.model.initialModel 1) (B.good 1) (Fin.last 0)
  exact ⟨⟨completeModel D u,completeModel_good hh hf he D hD u hu⟩,
    completeModel_initial D u⟩

/-- A finite source row uses only the supplied finite model and a
source vertex in its actual domain. -/
structure FiniteSourceRow {k : ℕ} (D : Model P (Fin k))
    (B : GoodPresentation K) (n : Fin k) where
  height : ℕ
  map : Words P n.val → Words P height
  injective : Function.Injective map
  age_eq : age K (D.finitePrefix n.isLt.le) (id : Words P n.val → Words P n.val) =
    age K (B.model.initialModel height) map
  coding_eq : map (fun i : Fin n.val =>
      D.rel n (Fin.castLE n.isLt.le i)) = B.model.coding height
  unary_eq : D.unary n = B.model.unary height

/-- The intrinsic finite aged embedding domain, with its literal
first-child compatibility relation. -/
structure FiniteSourceEmb {k : ℕ} (D : Model P (Fin k)) (B : GoodPresentation K) where
  row : (n : Fin k) → FiniteSourceRow D B n
  adjacent : ∀ (n : ℕ) (hn : n+1 < k),
    ∃ h : (row ⟨n,by omega⟩).height+1 ≤ (row ⟨n+1,hn⟩).height,
      ∀ w : Words P (n+1),
        cut h ((row ⟨n+1,hn⟩).map w) =
          successorMap (row ⟨n,by omega⟩).map w

namespace FiniteSourceEmb

variable {k : ℕ} {D : Model P (Fin k)} {A B : GoodPresentation K}

theorem initial_eq (hD : A.model.initialModel k = D) (n : Fin k) :
    A.model.initialModel n.val = D.finitePrefix n.isLt.le :=
  congrArg (fun M : Model P (Fin k) => M.finitePrefix n.isLt.le) hD

theorem unary_eq (hD : A.model.initialModel k = D) (n : Fin k) : A.model.unary n.val = D.unary n :=
  congrArg (fun M : Model P (Fin k) => M.unary n) hD

theorem coding_eq (hD : A.model.initialModel k = D) (n : Fin k) :
    A.model.coding n.val = (fun i : Fin n.val => D.rel n (Fin.castLE n.isLt.le i)) :=
  congrArg (fun M : Model P (Fin k) => fun i : Fin n.val =>
    M.rel n (Fin.castLE n.isLt.le i)) hD

def toPrefix (hD : A.model.initialModel k = D) (g : FiniteSourceEmb D B) : AgedPrefix A B k where
  row n hn := {
    height := (g.row ⟨n,hn⟩).height
    map := (g.row ⟨n,hn⟩).map
    injective := (g.row ⟨n,hn⟩).injective
    age_eq := (congrArg (fun M => age K M (id : Words P n → Words P n))
      (initial_eq hD ⟨n,hn⟩)).trans (g.row ⟨n,hn⟩).age_eq
    coding_eq := (congrArg (g.row ⟨n,hn⟩).map (coding_eq hD ⟨n,hn⟩)).trans
      (g.row ⟨n,hn⟩).coding_eq
    unary_eq := (unary_eq hD ⟨n,hn⟩).trans (g.row ⟨n,hn⟩).unary_eq }
  adjacent n hn := g.adjacent n hn

def fromPrefix (hD : A.model.initialModel k = D) (g : AgedPrefix A B k) : FiniteSourceEmb D B where
  row n := {
    height := (g.row n.val n.isLt).height
    map := (g.row n.val n.isLt).map
    injective := (g.row n.val n.isLt).injective
    age_eq := (congrArg (fun M => age K M (id : Words P n.val → Words P n.val))
      (initial_eq hD n)).symm.trans (g.row n.val n.isLt).age_eq
    coding_eq := (congrArg (g.row n.val n.isLt).map (coding_eq hD n)).symm.trans
      (g.row n.val n.isLt).coding_eq
    unary_eq := (unary_eq hD n).symm.trans (g.row n.val n.isLt).unary_eq }
  adjacent n hn := g.adjacent n hn

theorem from_to (hD : A.model.initialModel k = D) (g : FiniteSourceEmb D B) :
    fromPrefix hD (toPrefix hD g) = g := by
  cases g
  congr <;> (funext n; cases n; rfl)

theorem to_from (hD : A.model.initialModel k = D) (g : AgedPrefix A B k) :
    toPrefix hD (fromPrefix hD g) = g := by
  apply AgedPrefix.ext_rows
  intro n hn
  -- The two transports preserve the height and word map definitionally;
  -- all other fields are proof-irrelevant. Do not eliminate an
  -- individual projection while leaving g in the other side.
  rfl

def equivPrefix (hD : A.model.initialModel k = D) : FiniteSourceEmb D B ≃ AgedPrefix A B k where
  toFun := toPrefix hD
  invFun := fromPrefix hD
  left_inv := from_to hD
  right_inv := to_from hD

/-- Postcompose an intrinsic finite embedding. The formula does
not depend on an infinite source presentation. -/
def post (g : FiniteSourceEmb D B) (H : AgedEmbedding B B) : FiniteSourceEmb D B where
  row n := {
    height := (H.row (g.row n).height).height
    map := (H.row (g.row n).height).map ∘ (g.row n).map
    injective := (H.row (g.row n).height).injective.comp (g.row n).injective
    age_eq := (g.row n).age_eq.trans
      (age_family_pullback _ _ id (H.row (g.row n).height).map
        (H.row (g.row n).height).age_eq (g.row n).map)
    coding_eq := (congrArg (H.row (g.row n).height).map (g.row n).coding_eq).trans
      (H.row (g.row n).height).coding_eq
    unary_eq := (g.row n).unary_eq.trans (H.row (g.row n).height).unary_eq }
  adjacent n hn := by
    -- The compatibility computation only depends on the first
    -- edge, so use the finite-prefix proof with a completion of D.
    -- The completion is not a new assumption: here construct
    -- compatibility directly from the two edge equalities.
    obtain ⟨h,he⟩ := g.adjacent n hn
    let r := g.row ⟨n,by omega⟩
    let s := g.row ⟨n+1,hn⟩
    have hlt : r.height < s.height := h
    refine ⟨Nat.succ_le_of_lt (H.heights_strict hlt),?_⟩
    intro w
    have ha := H.first_edge_eq hlt (s.map w)
    have hb := congrArg (successorMap (H.row r.height).map) (he w)
    have hc : successorMap (H.row r.height).map (successorMap r.map w) =
        successorMap ((H.row r.height).map ∘ r.map) w := by
      unfold successorMap
      rw [Fin.init_snoc,Fin.snoc_last] <;> rfl
    exact ha.trans (hb.trans hc)

theorem toPrefix_post (hD : A.model.initialModel k = D) (g : FiniteSourceEmb D B) (H : AgedEmbedding B B) :
    toPrefix hD (g.post H) = (toPrefix hD g).post H := by
  apply AgedPrefix.ext_rows
  intro n hn
  rfl

end FiniteSourceEmb

/-- The manuscript's finite-source aged Milliken theorem, on the
intrinsic embeddings of an arbitrary supplied finite model.
There is no source-completion or extra Ramsey hypothesis. -/
theorem agedMilliken_finite_source (hh : Hereditary K) (hf : FreeClosed K)
    (B : GoodPresentation K) (hB : LeftDense B)
    {k : ℕ} (D : Model P (Fin k)) (hD : K D)
    (q : ℕ) (χ : FiniteSourceEmb D B → Fin (q+1)) :
    ∃ (H : AgedEmbedding B B) (c : Fin (q+1)),
      ∀ g : FiniteSourceEmb D B, χ (g.post H) = c := by
  obtain ⟨A,hA⟩ := finite_source_completion hh hf B D hD
  let E := FiniteSourceEmb.equivPrefix (B := B) hA
  obtain ⟨H,c,hc⟩ := agedMilliken (A := A) (B := B) hh hf hB
    k q (fun f => χ (E.symm f))
  refine ⟨H,c,?_⟩
  intro g
  have he : E (g.post H) = (E g).post H :=
    FiniteSourceEmb.toPrefix_post hA g H
  exact (congrArg χ (E.symm_apply_apply (g.post H))).symm.trans
    ((congrArg (fun f => χ (E.symm f)) he).trans (hc (E g)))

end
end AxiomatizedMilliken.Aged
