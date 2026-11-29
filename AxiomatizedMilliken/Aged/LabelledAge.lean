import AxiomatizedMilliken.Aged.FreeAmalgamation
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Labelled ages over finite bases

Finite tests use canonical vertex types Fin k, so profiles are
ordinary sets in Type, as required by the sorted certificate
interface. The all-finite-test equivalence below allows restrictions
and auxiliary one-point extensions to use arbitrary finite types.
The base may be any finite model, and labels may repeat.
-/

namespace AxiomatizedMilliken.Aged
open Model
noncomputable section

variable {P : Palette}

structure Test (P : Palette) (L : Type) where
  size : ℕ
  model : Model P (Fin size)
  label : Fin size → L

namespace Test

def relabel {L L' : Type} (θ : L' → L) (D : Test P L') : Test P L where
  size := D.size
  model := D.model
  label := θ ∘ D.label

end Test

/-- The literal future/base glue of the manuscript. -/
def GoodTest (K : ModelClass P) {V L W : Type} (B : Model P V)
    (f : L → V → P.Binary) (D : Model P W) (φ : W → L) : Prop :=
  K (D.glue B (fun v i => f (φ v) i))

def age (K : ModelClass P) {V L : Type} (B : Model P V)
    (f : L → V → P.Binary) : Set (Test P L) :=
  {D | GoodTest K B f D.model D.label}

def pullAge {L L' : Type} (θ : L' → L) (U : Set (Test P L)) :
    Set (Test P L') := Test.relabel θ ⁻¹' U

theorem age_natural (K : ModelClass P) {V L L' : Type}
    (B : Model P V) (f : L → V → P.Binary) (θ : L' → L) :
    age K B (f ∘ θ) = pullAge θ (age K B f) := rfl

theorem pullAge_id {L : Type} (U : Set (Test P L)) :
    pullAge id U = U := by
  ext t
  cases t
  rfl

theorem pullAge_comp {L L' L'' : Type} (θ : L' → L) (ψ : L'' → L')
    (U : Set (Test P L)) :
    pullAge ψ (pullAge θ U) = pullAge (θ ∘ ψ) U := rfl

theorem pullAge_mono {L L' : Type} (θ : L' → L) :
    Monotone (pullAge (P := P) θ) :=
  fun _ _ h _ ht => h ht

theorem good_iff_of_surjective (K : ModelClass P) (hh : Hereditary K)
    {V W : Type} [Finite V] [Finite W] {A : Model P V} {B : Model P W}
    (e : Model.Emb A B) (hs : Function.Surjective e.toFun) :
    K A ↔ K B :=
  ⟨fun h => hh h ⟨e.inverse hs⟩,fun h => hh h ⟨e⟩⟩

/-- Replacing the future domain by a canonical finite enumeration
does not change membership in the labelled age. -/
theorem goodTest_reindex (K : ModelClass P) (hh : Hereditary K)
    {V L W X : Type} [Finite V] [Finite W] [Finite X]
    (B : Model P V) (f : L → V → P.Binary) (D : Model P W)
    (φ : W → L) (e : X ≃ W) :
    GoodTest K B f (D.pull e) (φ ∘ e) ↔ GoodTest K B f D φ := by
  let g : Model.Emb ((D.pull e).glue B (fun v i => f ((φ ∘ e) v) i))
      (D.glue B (fun v i => f (φ v) i)) :=
    Model.glueEmbedding (Model.Emb.pullEmbedding D e e.injective)
      (Model.Emb.id B) (fun _ _ => rfl)
  apply good_iff_of_surjective K hh g
  intro v
  cases v with
  | inl w => exact ⟨Sum.inl (e.symm w),congrArg Sum.inl (e.apply_symm_apply w)⟩
  | inr i => exact ⟨Sum.inr i,rfl⟩

/-- Equality of the canonical test sets is equivalent to the
all-finite-test formulation. This is essential for using subtypes
of labels and for moving a base vertex into a test. -/
theorem age_eq_iff (K : ModelClass P) (hh : Hereditary K)
    {V W L : Type} [Finite V] [Finite W]
    (B : Model P V) (C : Model P W)
    (f : L → V → P.Binary) (g : L → W → P.Binary) :
    age K B f = age K C g ↔
      ∀ {X : Type} [Finite X] (D : Model P X) (φ : X → L),
        GoodTest K B f D φ ↔ GoodTest K C g D φ := by
  constructor
  · intro he X _ D φ
    letI : Fintype X := Fintype.ofFinite X
    let e := (Fintype.equivFin X).symm
    let t : Test P L := ⟨Fintype.card X,D.pull e,φ ∘ e⟩
    have ht : t ∈ age K B f ↔ t ∈ age K C g := Iff.of_eq
      (congrArg (fun U : Set (Test P L) => t ∈ U) he)
    exact (goodTest_reindex K hh B f D φ e).symm.trans
      (ht.trans (goodTest_reindex K hh C g D φ e))
  · intro h
    ext t
    exact h t.model t.label

/-- Enlarging a base along an embedding can only decrease its age
provided the cross colours agree on the old base. -/
theorem age_subset_of_base_embedding (K : ModelClass P) (hh : Hereditary K)
    {V W L : Type} [Finite V] [Finite W]
    {B : Model P V} {C : Model P W} (e : Model.Emb B C)
    (f : L → V → P.Binary) (g : L → W → P.Binary)
    (h : ∀ l i, g l (e.toFun i) = f l i) :
    age K C g ⊆ age K B f := by
  intro t ht
  exact hh ht ⟨Model.glueEmbedding (Model.Emb.id t.model) e
    (fun v i => h (t.label v) i)⟩

theorem empty_test_good (K : ModelClass P) (hh : Hereditary K)
    {V X : Type} [Finite V] [Finite X] (B : Model P V) (hB : K B)
    (f : Empty → V → P.Binary) (D : Model P X) (φ : X → Empty) :
    GoodTest K B f D φ := by
  let e := Model.glueRight D B (fun v i => f (φ v) i)
  have hs : Function.Surjective e.toFun := by
    intro x
    cases x with
    | inl v => exact (φ v).elim
    | inr i => exact ⟨i,rfl⟩
  exact (good_iff_of_surjective K hh e hs).mp hB

theorem age_empty_constant (K : ModelClass P) (hh : Hereditary K)
    {V W : Type} [Finite V] [Finite W] (B : Model P V) (C : Model P W)
    (hB : K B) (hC : K C) (f : Empty → V → P.Binary)
    (g : Empty → W → P.Binary) : age K B f = age K C g := by
  ext t
  exact ⟨fun _ => empty_test_good K hh C hC g t.model t.label,
    fun _ => empty_test_good K hh B hB f t.model t.label⟩

/-- The restriction to the range of a model embedding is isomorphic
to its source. -/
theorem good_range_restrict (K : ModelClass P) (hh : Hereditary K)
    {V W : Type} [Finite V] [Finite W] {A : Model P V} {B : Model P W}
    (e : Model.Emb A B) (hA : K A) :
    K (B.restrict (Set.range e.toFun)) := by
  let e' := e.factor (Set.range e.toFun) (fun v => ⟨v,rfl⟩)
  have hs : Function.Surjective e'.toFun := by
    rintro ⟨w,⟨v,rfl⟩⟩
    exact ⟨v,rfl⟩
  exact (good_iff_of_surjective K hh e' hs).mp hA

/-- A useful free-amalgamation criterion for two actual embeddings
into the target, instead of transports between restriction types. -/
theorem free_of_embedding_cover (K : ModelClass P)
    (hh : Hereditary K) (hf : FreeClosed K)
    {V W X : Type} [Finite V] [Finite W] [Finite X]
    {A : Model P V} {B : Model P W} {C : Model P X}
    (e : Model.Emb B A) (g : Model.Emb C A)
    (hc : A.FreeCover (Set.range e.toFun) (Set.range g.toFun))
    (hB : K B) (hC : K C) : K A :=
  hf A _ _ hc (good_range_restrict K hh e hB) (good_range_restrict K hh g hC)

namespace Model

def old {n : ℕ} (B : Model P (Fin (n+1))) : Model P (Fin n) :=
  B.pull Fin.castSucc

def oldEmbedding {n : ℕ} (B : Model P (Fin (n+1))) :
    Emb B.old B :=
  Emb.pullEmbedding B Fin.castSucc (Fin.castSucc_injective n)

def initialModel (B : Model P ℕ) (n : ℕ) : Model P (Fin n) :=
  B.pull Fin.val

def coding (B : Model P ℕ) (n : ℕ) : Fin n → P.Binary :=
  fun i => B.rel n i.val

end Model

/-- The one-step profile axiom P4 is literally free amalgamation.
The old full test and the new active test are both good. Their
images cover the new full test, and the only possible new cross
pairs join an inactive future vertex to the final base vertex.
These pairs have neutral colour by the zero-completion hypothesis. -/
theorem age_zero_completion (K : ModelClass P) (hh : Hereditary K)
    (hf : FreeClosed K) {L : Type} {n : ℕ}
    (B : Model P (Fin (n+1))) (f : L → Fin (n+1) → P.Binary)
    (H : Set L)
    (hH : age K B (fun l : H => f l.val) =
      age K B.old (fun l : H => Fin.init (f l.val)))
    (hz : ∀ l ∉ H, f l (Fin.last n) = P.zero) :
    age K B f = age K B.old (fun l => Fin.init (f l)) := by
  classical
  apply Set.Subset.antisymm
  · exact age_subset_of_base_embedding K hh B.oldEmbedding _ _ (fun _ _ => rfl)
  · intro t ht
    let D := t.model
    let φ := t.label
    let A : Set (Fin t.size) := {v | φ v ∈ H}
    let φH : A → H := fun v => ⟨φ v.val,v.property⟩
    let D0 := D.restrict A
    let oldFull := D.glue B.old (fun v i => f (φ v) i.castSucc)
    let oldActive := D0.glue B.old (fun v i => f (φ v.val) i.castSucc)
    let newActive := D0.glue B (fun v i => f (φ v.val) i)
    let newFull := D.glue B (fun v i => f (φ v) i)
    have hOld : K oldFull := ht
    have hOA : K oldActive := hh hOld
      ⟨Model.glueEmbedding (Model.Emb.inclusion D A) (Model.Emb.id B.old)
        (fun _ _ => rfl)⟩
    have he := (age_eq_iff K hh B B.old _ _).mp hH D0 φH
    have hNA : K newActive := he.mpr hOA
    let e : Model.Emb oldFull newFull :=
      Model.glueEmbedding (Model.Emb.id D) B.oldEmbedding (fun _ _ => rfl)
    let g : Model.Emb newActive newFull :=
      Model.glueEmbedding (Model.Emb.inclusion D A) (Model.Emb.id B)
        (fun _ _ => rfl)
    have hCover : newFull.FreeCover (Set.range e.toFun) (Set.range g.toFun) := by
      constructor
      · intro x
        cases x with
        | inl v => exact Or.inl ⟨Sum.inl v,rfl⟩
        | inr i => exact Or.inr ⟨Sum.inr i,rfl⟩
      · intro x hx y hy
        cases x with
        | inr i => exact (hx.2 ⟨Sum.inr i,rfl⟩).elim
        | inl v =>
          cases y with
          | inl w => exact (hy.2 ⟨Sum.inl w,rfl⟩).elim
          | inr i =>
            have hInactive : φ v ∉ H := by
              intro hv
              exact hx.2 ⟨Sum.inl (⟨v,hv⟩ : A),rfl⟩
            have hi : i = Fin.last n := by
              cases i using Fin.lastCases with
              | last => rfl
              | cast j => exact (hy.2 ⟨Sum.inr j,rfl⟩).elim
            subst i
            exact hz (φ v) hInactive
    exact free_of_embedding_cover K hh hf e g hCover hOld hNA

end
end AxiomatizedMilliken.Aged
