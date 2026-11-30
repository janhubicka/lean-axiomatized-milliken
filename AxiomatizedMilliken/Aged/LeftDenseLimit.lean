import AxiomatizedMilliken.Aged.LeftDenseConstruction

/-!
# The infinite left-dense presentation

The coherent finite bases constructed in LeftDenseConstruction
determine a single model on ℕ. We prove its exact prefix equations,
the cofinal zero-padded realization of all allowed one-point
requests, and the ordinary one-point extension property over any
finite embedded submodel. The age equality follows by induction
on the finite size. The extension property is the Fraïssé-limit
characterization adopted in the appendix.
-/

namespace AxiomatizedMilliken.Aged
open Model
noncomputable section
variable {P : Palette} {K : ModelClass P}

structure CoherentBases (P : Palette) where
  base : (n : ℕ) → Model P (Fin n)
  old_eq : ∀ n, (base (n+1)).old = base n

namespace CoherentBases
variable (C : CoherentBases P)

theorem prefix_eq {n m : ℕ} (h : n ≤ m) :
    (C.base m).finitePrefix h = C.base n := by
  induction m with
  | zero =>
      have he : n = 0 := Nat.eq_zero_of_le_zero h
      subst n
      rfl
  | succ m ih =>
      by_cases he : n = m+1
      · subst n
        rfl
      · have hn : n ≤ m := by omega
        calc
          (C.base (m+1)).finitePrefix h =
              ((C.base (m+1)).old).finitePrefix hn := rfl
          _ = (C.base m).finitePrefix hn :=
            congrArg (fun B : Model P (Fin m) => B.finitePrefix hn) (C.old_eq m)
          _ = C.base n := ih hn

theorem unary_eq {n m : ℕ} (h : n ≤ m) (i : Fin n) :
    (C.base m).unary (Fin.castLE h i) = (C.base n).unary i :=
  congrArg (fun B : Model P (Fin n) => B.unary i) (C.prefix_eq h)

theorem rel_eq {n m : ℕ} (h : n ≤ m) (i j : Fin n) :
    (C.base m).rel (Fin.castLE h i) (Fin.castLE h j) = (C.base n).rel i j :=
  congrArg (fun B : Model P (Fin n) => B.rel i j) (C.prefix_eq h)

def unary (i : ℕ) : P.Unary := (C.base (i+1)).unary (Fin.last i)

def rel (i j : ℕ) : P.Binary :=
  (C.base (max i j+1)).rel
    ⟨i,Nat.lt_succ_of_le (le_max_left _ _)⟩
    ⟨j,Nat.lt_succ_of_le (le_max_right _ _)⟩

theorem unary_at {n : ℕ} (i : Fin n) :
    C.unary i.val = (C.base n).unary i := by
  exact (C.unary_eq (Nat.succ_le_of_lt i.isLt) (Fin.last i.val)).symm

theorem rel_at {n : ℕ} (i j : Fin n) :
    C.rel i.val j.val = (C.base n).rel i j := by
  have h : max i.val j.val+1 ≤ n :=
    Nat.succ_le_of_lt (max_lt_iff.mpr ⟨i.isLt,j.isLt⟩)
  exact (C.rel_eq h
    (⟨i.val,Nat.lt_succ_of_le (le_max_left _ _)⟩ : Fin (max i.val j.val+1))
    ⟨j.val,Nat.lt_succ_of_le (le_max_right _ _)⟩).symm

def limit : Model P ℕ where
  unary := C.unary
  rel := C.rel
  diagonal i := by
    let a : Fin (i+1) := Fin.last i
    exact (C.rel_at a a).trans ((C.base (i+1)).diagonal a)
  reverse i j := by
    let n := max i j+1
    let a : Fin n := ⟨i,Nat.lt_succ_of_le (le_max_left _ _)⟩
    let b : Fin n := ⟨j,Nat.lt_succ_of_le (le_max_right _ _)⟩
    calc
      C.rel j i = (C.base n).rel b a := C.rel_at b a
      _ = P.flip ((C.base n).rel a b) := (C.base n).reverse a b
      _ = P.flip (C.rel i j) := congrArg P.flip (C.rel_at a b).symm

theorem limit_prefix (n : ℕ) : C.limit.initialModel n = C.base n := by
  apply Model.eq_of_colours
  · funext i
    exact C.unary_at i
  · funext i j
    exact C.rel_at i j

end CoherentBases

/-- Left-density with arbitrarily late realization. The version
with no extra lower bound follows by setting B := m. -/
def LeftDense (A : GoodPresentation K) : Prop :=
  ∀ (m : ℕ) (u : P.Unary) (w : Words P m),
    Allowed (K := K) (A.model.initialModel m) u w →
      ∀ B : ℕ, ∃ (n : ℕ), B ≤ n ∧ m ≤ n ∧
        A.model.unary n = u ∧ A.model.coding n = padded w

variable (hh : Hereditary K) (hf : FreeClosed K) (he : EmptyGood K)
variable (u0 : P.Unary) (hu0 : K (singleton u0))
variable (schedule : ℕ → Request P)

def constructedBases : CoherentBases P where
  base n := (states hh hf he u0 hu0 schedule n).val
  old_eq := states_old hh hf he u0 hu0 schedule

def constructedPresentation : GoodPresentation K where
  model := (constructedBases hh hf he u0 hu0 schedule).limit
  good n := by
    rw [(constructedBases hh hf he u0 hu0 schedule).limit_prefix n]
    exact (states hh hf he u0 hu0 schedule n).property

theorem constructed_leftDense
    (hs : ∀ (q : Request P) (B : ℕ), ∃ n ≥ B, schedule n = q) :
    LeftDense (constructedPresentation hh hf he u0 hu0 schedule) := by
  let C := constructedBases hh hf he u0 hu0 schedule
  let A := constructedPresentation hh hf he u0 hu0 schedule
  intro m u w hallow B
  let q : Request P := ⟨m,u,w⟩
  obtain ⟨n,hn,hq⟩ := hs q (max B m)
  have hm : m ≤ n := (le_max_right _ _).trans hn
  have hB : B ≤ n := (le_max_left _ _).trans hn
  let S := states hh hf he u0 hu0 schedule n
  have ha : Allowed (K := K) (S.val.finitePrefix hm) u w := by
    change Allowed (K := K) ((C.base n).finitePrefix hm) u w
    rw [C.prefix_eq hm,← C.limit_prefix m]
    exact hallow
  let c := chooseRequest hh hf u0 hu0 S.val S.property (schedule n)
  have hc : c.unary = u ∧ c.word = padded w := by
    change (chooseRequest hh hf u0 hu0 S.val S.property (schedule n)).unary = u ∧
      (chooseRequest hh hf u0 hu0 S.val S.property (schedule n)).word = padded w
    rw [hq]
    exact chooseRequest_realizes hh hf u0 hu0 S.val S.property q hm ha
  have hstage : C.base (n+1) = extendModel S.val c.unary c.word := rfl
  refine ⟨n,hB,hm,?_,?_⟩
  · change (C.base (n+1)).unary (Fin.last n) = u
    rw [hstage,extend_unary,hc.1]
  · change A.model.coding n = padded w
    have hcode : lastCode (A.model.initialModel (n+1)) = A.model.coding n := rfl
    rw [← hcode]
    change lastCode (C.limit.initialModel (n+1)) = padded w
    rw [C.limit_prefix,hstage,extend_coding,hc.2]

/-- An arbitrary finite submodel embedded in the infinite model
may be placed inside a sufficiently large finite prefix. -/
theorem bounded_embedding {V : Type} [Finite V] {D : Model P V}
    (A : GoodPresentation K) (e : Emb D A.model) :
    ∃ (n : ℕ) (g : Emb D (A.model.initialModel n)),
      ∀ v, (g.toFun v).val = e.toFun v := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  let n := Finset.univ.sup e.toFun + 1
  have hv (v : V) : e.toFun v < n := by
    have h : e.toFun v ≤ Finset.univ.sup e.toFun :=
      Finset.le_sup (f := e.toFun) (Finset.mem_univ v)
    exact Nat.lt_succ_of_le h
  exact ⟨n,{
    toFun := fun v => ⟨e.toFun v,hv v⟩
    injective := fun _ _ h => e.injective (congrArg (fun z : Fin n => z.val) h)
    map_unary := e.map_unary
    map_rel := e.map_rel },fun _ => rfl⟩

include hh hf in
/-- A good request over any finite embedded model can be extended
freely over the entire finite prefix. The function on the image
of e is well defined by injectivity; elsewhere it is zero. -/
theorem allowed_over_embedding
    {V : Type} [Finite V] {n : ℕ} {D : Model P V}
    (B : Model P (Fin n)) (hB : K B) (e : Emb D B)
    (u : P.Unary) (w : V → P.Binary)
    (hw : K ((singleton u).glue D (fun _ => w))) :
    ∃ v : Words P n, Allowed (K := K) B u v ∧
      ∀ x, v (e.toFun x) = w x := by
  classical
  let v : Words P n := fun i =>
    if h : ∃ x, e.toFun x = i then w (Classical.choose h) else P.zero
  have hv (x : V) : v (e.toFun x) = w x := by
    unfold v
    let hx : ∃ y, e.toFun y = e.toFun x := ⟨x,rfl⟩
    rw [dif_pos hx]
    exact congrArg w (e.injective (Classical.choose_spec hx))
  let E : Emb ((singleton u).glue D (fun _ => w))
      ((singleton u).glue B (fun _ => v)) :=
    Model.glueEmbedding (Model.Emb.id (singleton u)) e (fun _ x => hv x)
  let G := Model.glueRight (singleton u) B (fun _ => v)
  have cover : ((singleton u).glue B (fun _ => v)).FreeCover
      (Set.range E.toFun) (Set.range G.toFun) := by
    constructor
    · intro x
      cases x with
      | inl a => exact Or.inl ⟨Sum.inl a,rfl⟩
      | inr i => exact Or.inr ⟨i,rfl⟩
    · intro x hx y hy
      cases x with
      | inr i => exact (hx.2 ⟨i,rfl⟩).elim
      | inl a =>
        cases y with
        | inl b => exact (hy.2 ⟨Sum.inl b,rfl⟩).elim
        | inr i =>
          have hi : ¬ ∃ x, e.toFun x = i := by
            rintro ⟨x,hx'⟩
            exact hy.2 ⟨Sum.inr x,congrArg Sum.inr hx'⟩
          change v i = P.zero
          unfold v
          rw [dif_neg hi]
  exact ⟨v,free_of_embedding_cover K hh hf E G cover hw hB,hv⟩

/-- The ordinary finite one-point extension property, expressed
on all embeddings into the enumerated model. -/
def OnePointProperty (A : GoodPresentation K) : Prop :=
  ∀ {V : Type} [Finite V] {D : Model P V} (e : Emb D A.model)
    (u : P.Unary) (w : V → P.Binary),
    K ((singleton u).glue D (fun _ => w)) →
      ∃ n : ℕ, (∀ x, e.toFun x ≠ n) ∧ A.model.unary n = u ∧
        ∀ x, A.model.rel n (e.toFun x) = w x

include hh hf in
theorem leftDense_onePoint (A : GoodPresentation K) (hA : LeftDense A) :
    OnePointProperty A := by
  intro V _ D e u w hw
  obtain ⟨m,g,hg⟩ := bounded_embedding A e
  obtain ⟨v,hv,hcompat⟩ := allowed_over_embedding hh hf
    (A.model.initialModel m) (A.good m) g u w hw
  obtain ⟨n,_,hmn,hu,hcode⟩ := hA m u v hv m
  refine ⟨n,?_,hu,?_⟩
  · intro x heq
    have hlt := (g.toFun x).isLt
    rw [hg x] at hlt
    omega
  · intro x
    have hc := congrFun hcode (Fin.castLE hmn (g.toFun x))
    change A.model.rel n (g.toFun x).val =
      padded v (Fin.castLE hmn (g.toFun x)) at hc
    exact (congrArg (A.model.rel n) (hg x)).symm.trans
      (hc.trans ((padded_old hmn v (g.toFun x)).trans (hcompat x)))

include hh in
/-- Extend an embedding of the old finite base by its final vertex. -/
theorem embed_fin (A : GoodPresentation K) (hA : OnePointProperty A)
    (n : ℕ) (D : Model P (Fin n)) (hD : K D) :
    Nonempty (Emb D A.model) := by
  induction n with
  | zero =>
      exact ⟨{
        toFun := Fin.elim0
        injective := fun i => i.elim0
        map_unary := fun i => i.elim0
        map_rel := fun i => i.elim0 }⟩
  | succ n ih =>
      have hOld : K D.old := hh hD ⟨D.oldEmbedding⟩
      obtain ⟨e⟩ := ih D.old hOld
      let u := D.unary (Fin.last n)
      let w := lastCode D
      let E := (singleton u).glue D.old (fun _ => w)
      let q : Emb E D := {
        toFun := (addVertex n).symm
        injective := (addVertex n).symm.injective
        map_unary := by
          intro x
          cases x with
          | inl x => rfl
          | inr i => rfl
        map_rel := by
          intro x y
          cases x with
          | inl x =>
            cases y with
            | inl y => exact D.diagonal _
            | inr j => rfl
          | inr i =>
            cases y with
            | inl y => exact D.reverse (Fin.last n) i.castSucc
            | inr j => rfl }
      have hE : K E := hh hD ⟨q⟩
      obtain ⟨a,ha,hu,hr⟩ := hA e u w hE
      let f : Unit ⊕ Fin n → ℕ := Sum.elim (fun _ => a) e.toFun
      have hi : Function.Injective f := by
        intro x y h
        cases x with
        | inl x =>
          cases y with
          | inl y => exact congrArg Sum.inl (Subsingleton.elim x y)
          | inr y => exact (ha y h.symm).elim
        | inr x =>
          cases y with
          | inl y => exact (ha x h).elim
          | inr y => exact congrArg Sum.inr (e.injective h)
      let g : Emb E A.model := {
        toFun := f
        injective := hi
        map_unary := by
          intro x
          cases x with
          | inl x => exact hu
          | inr i => exact e.map_unary i
        map_rel := by
          intro x y
          cases x with
          | inl x =>
            cases y with
            | inl y => exact A.model.diagonal a
            | inr j => exact hr j
          | inr i =>
            cases y with
            | inl y =>
                exact (A.model.reverse a (e.toFun i)).trans (congrArg P.flip (hr i))
            | inr j => exact e.map_rel i j }
      exact ⟨g.comp (q.inverse (addVertex n).symm.surjective)⟩

include hh in
theorem age_eq_class (A : GoodPresentation K) (hA : OnePointProperty A)
    {V : Type} [Finite V] (D : Model P V) :
    K D ↔ Nonempty (Emb D A.model) := by
  constructor
  · intro hD
    letI : Fintype V := Fintype.ofFinite V
    let e := (Fintype.equivFin V).symm
    let E := D.pull e
    let q := Model.Emb.pullEmbedding D e e.injective
    have hE : K E := hh hD ⟨q⟩
    obtain ⟨g⟩ := embed_fin hh A hA _ E hE
    exact ⟨g.comp (q.inverse e.surjective)⟩
  · rintro ⟨e⟩
    obtain ⟨n,g,hg⟩ := bounded_embedding A e
    exact hh (A.good n) ⟨g⟩

include hh hf he in
/-- Left-dense enumerated Fraïssé limit existence. We use exactly
the manuscript's equivalent one-point-extension characterization
of a countably infinite ultrahomogeneous model of the class. -/
theorem exists_leftDense
    (hNonempty : ∃ (V : Type) (_ : Finite V) (D : Model P V) (v : V), K D) :
    ∃ A : GoodPresentation K, LeftDense A ∧ OnePointProperty A ∧
      ∀ {V : Type} [Finite V] (D : Model P V),
        K D ↔ Nonempty (Emb D A.model) := by
  classical
  obtain ⟨V,hV,D,v,hD⟩ := hNonempty
  letI : Finite V := hV
  let u0 := D.unary v
  have hu0 := allowed_singleton_of_nonempty hh D hD v
  obtain ⟨e,hinj⟩ := Countable.exists_injective_nat (Request P)
  let fallback : Request P := ⟨0,u0,Fin.elim0⟩
  let schedule := requestAt e fallback
  let A := constructedPresentation hh hf he u0 hu0 schedule
  have hd : LeftDense A := constructed_leftDense hh hf he u0 hu0 schedule
    (request_cofinally e hinj fallback)
  have hOne : OnePointProperty A := leftDense_onePoint hh hf A hd
  refine ⟨A,hd,hOne,?_⟩
  intro V _ D
  exact age_eq_class hh A hOne D

end
end AxiomatizedMilliken.Aged
