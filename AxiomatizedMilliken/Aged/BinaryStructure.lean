import Mathlib.Data.Set.Finite.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Normalized finite binary structures

A finite palette has unary colours, binary colours, a distinguished
zero colour and an involution reversing the directed pair. We extend
the pair colouring to the diagonal by zero. This is equivalent to
the paper's distinct-pair definition but makes restriction, gluing,
and embeddings ordinary functions rather than dependent pair maps.

Vertex types need not be finite until the finite-class definitions.
This permits the same structure interface for the eventual limit on ℕ.
-/

namespace AxiomatizedMilliken.Aged
noncomputable section

structure Palette where
  Unary : Type
  Binary : Type
  finiteUnary : Finite Unary
  finiteBinary : Finite Binary
  nonemptyUnary : Nonempty Unary
  zero : Binary
  flip : Binary → Binary
  flip_flip : Function.Involutive flip
  flip_zero : flip zero = zero

attribute [instance] Palette.finiteUnary Palette.finiteBinary

structure Model (P : Palette) (V : Type) where
  unary : V → P.Unary
  rel : V → V → P.Binary
  diagonal : ∀ x, rel x x = P.zero
  reverse : ∀ x y, rel y x = P.flip (rel x y)

namespace Model
variable {P : Palette} {V W X : Type}

def restrict (A : Model P V) (S : Set V) : Model P S where
  unary x := A.unary x.val
  rel x y := A.rel x.val y.val
  diagonal x := A.diagonal x.val
  reverse x y := A.reverse x.val y.val

def pull (A : Model P V) (f : W → V) : Model P W where
  unary x := A.unary (f x)
  rel x y := A.rel (f x) (f y)
  diagonal x := A.diagonal (f x)
  reverse x y := A.reverse (f x) (f y)

structure Emb (A : Model P V) (B : Model P W) where
  toFun : V → W
  injective : Function.Injective toFun
  map_unary : ∀ x, B.unary (toFun x) = A.unary x
  map_rel : ∀ x y, B.rel (toFun x) (toFun y) = A.rel x y

namespace Emb

def id (A : Model P V) : Emb A A where
  toFun := _root_.id
  injective := fun _ _ h => h
  map_unary _ := rfl
  map_rel _ _ := rfl

def comp {A : Model P V} {B : Model P W} {C : Model P X}
    (g : Emb B C) (f : Emb A B) : Emb A C where
  toFun := g.toFun ∘ f.toFun
  injective := g.injective.comp f.injective
  map_unary x := (g.map_unary (f.toFun x)).trans (f.map_unary x)
  map_rel x y := (g.map_rel (f.toFun x) (f.toFun y)).trans (f.map_rel x y)

def inclusion (A : Model P V) (S : Set V) : Emb (A.restrict S) A where
  toFun := Subtype.val
  injective := Subtype.val_injective
  map_unary _ := rfl
  map_rel _ _ := rfl

def factor {A : Model P V} {B : Model P W} (e : Emb A B)
    (S : Set W) (h : ∀ v, e.toFun v ∈ S) : Emb A (B.restrict S) where
  toFun v := ⟨e.toFun v,h v⟩
  injective := fun _ _ he => e.injective (congrArg Subtype.val he)
  map_unary := e.map_unary
  map_rel := e.map_rel

def intoUniv (A : Model P V) : Emb A (A.restrict Set.univ) where
  toFun v := ⟨v,Set.mem_univ _⟩
  injective := fun _ _ h => congrArg Subtype.val h
  map_unary _ := rfl
  map_rel _ _ := rfl

def pullEmbedding (A : Model P V) (f : W → V) (hf : Function.Injective f) :
    Emb (A.pull f) A where
  toFun := f
  injective := hf
  map_unary _ := rfl
  map_rel _ _ := rfl

def inverse {A : Model P V} {B : Model P W} (e : Emb A B)
    (h : Function.Surjective e.toFun) : Emb B A := by
  let E := Equiv.ofBijective e.toFun ⟨e.injective,h⟩
  have he (w : W) : e.toFun (E.symm w) = w := E.apply_symm_apply w
  exact {
    toFun := E.symm
    injective := E.symm.injective
    map_unary := fun w => (e.map_unary (E.symm w)).symm.trans (congrArg B.unary (he w))
    map_rel := fun x y => (e.map_rel (E.symm x) (E.symm y)).symm.trans
      (congrArg₂ B.rel (he x) (he y)) }

end Emb

/-- Glue two disjoint models, with the supplied cross colours
directed from the left vertex to the right vertex. Taking the cross
map constantly zero gives their free disjoint amalgam. -/
def glue (A : Model P V) (B : Model P W) (cross : V → W → P.Binary) :
    Model P (V ⊕ W) where
  unary := Sum.elim A.unary B.unary
  rel x y :=
    match x,y with
    | .inl a,.inl b => A.rel a b
    | .inr a,.inr b => B.rel a b
    | .inl a,.inr b => cross a b
    | .inr b,.inl a => P.flip (cross a b)
  diagonal x := by
    cases x with
    | inl x => exact A.diagonal x
    | inr x => exact B.diagonal x
  reverse x y := by
    cases x with
    | inl x =>
      cases y with
      | inl y => exact A.reverse x y
      | inr y => rfl
    | inr x =>
      cases y with
      | inl y => exact (P.flip_flip (cross y x)).symm
      | inr y => exact B.reverse x y

def glueLeft (A : Model P V) (B : Model P W) (cross : V → W → P.Binary) :
    Emb A (A.glue B cross) where
  toFun := Sum.inl
  injective := Sum.inl_injective
  map_unary _ := rfl
  map_rel _ _ := rfl

def glueRight (A : Model P V) (B : Model P W) (cross : V → W → P.Binary) :
    Emb B (A.glue B cross) where
  toFun := Sum.inr
  injective := Sum.inr_injective
  map_unary _ := rfl
  map_rel _ _ := rfl

/-- The precise induced embedding of two restrictions into a glue.
Used later for P2 of labelled ages and moving a base vertex into a
finite future test. -/
def glueEmbedding {A : Model P V} {B : Model P W}
    {A' : Model P X} {Y : Type} {B' : Model P Y}
    {c : V → W → P.Binary} {c' : X → Y → P.Binary}
    (e : Emb A A') (g : Emb B B')
    (hc : ∀ v w, c' (e.toFun v) (g.toFun w) = c v w) :
    Emb (A.glue B c) (A'.glue B' c') where
  toFun := Sum.map e.toFun g.toFun
  injective := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (e.injective (Sum.inl.inj h))
      | inr y =>
          change (Sum.inl (e.toFun x) : X ⊕ Y) = Sum.inr (g.toFun y) at h
          cases h
    | inr x =>
      cases y with
      | inl y =>
          change (Sum.inr (g.toFun x) : X ⊕ Y) = Sum.inl (e.toFun y) at h
          cases h
      | inr y => exact congrArg Sum.inr (g.injective (Sum.inr.inj h))
  map_unary x := by
    cases x with
    | inl x => exact e.map_unary x
    | inr x => exact g.map_unary x
  map_rel x y := by
    cases x with
    | inl x =>
      cases y with
      | inl y => exact e.map_rel x y
      | inr y => exact hc x y
    | inr x =>
      cases y with
      | inl y => exact congrArg P.flip (hc y x)
      | inr y => exact g.map_rel x y

/-- Nonempty and no neutral colour on any distinct pair. -/
def Irreducible (A : Model P V) : Prop :=
  Nonempty V ∧ ∀ x y : V, x ≠ y → A.rel x y ≠ P.zero

/-- A free amalgam is characterized by a two-set cover and no
nonzero cross colours between the exclusive parts. This is the
overlap-independent form of the free-amalgamation definition. -/
def FreeCover (A : Model P V) (S T : Set V) : Prop :=
  (∀ v, v ∈ S ∨ v ∈ T) ∧
  ∀ x ∈ S \ T, ∀ y ∈ T \ S, A.rel x y = P.zero

theorem irreducible_in_one_side {A : Model P V} {B : Model P W}
    (e : Emb B A) (hB : B.Irreducible) {S T : Set V}
    (hc : A.FreeCover S T) :
    (∀ v, e.toFun v ∈ S) ∨ (∀ v, e.toFun v ∈ T) := by
  classical
  by_cases hS : ∀ v, e.toFun v ∈ S
  · exact Or.inl hS
  · right
    push_neg at hS
    obtain ⟨v,hv⟩ := hS
    have hvT : e.toFun v ∈ T := (hc.1 _).resolve_left hv
    intro w
    by_contra hw
    have hwS : e.toFun w ∈ S := (hc.1 _).resolve_right hw
    have hne : w ≠ v := by
      intro he
      subst w
      exact hw hvT
    exact hB.2 w v hne ((e.map_rel w v).symm.trans
      (hc.2 _ ⟨hwS,hw⟩ _ ⟨hvT,hv⟩))

/-- Removing either of two vertices with neutral mutual colour
expresses the original model as a free amalgam of proper restrictions. -/
theorem freeCover_remove_pair (A : Model P V) {x y : V}
    (hne : x ≠ y) (hzero : A.rel x y = P.zero) :
    A.FreeCover {v | v ≠ y} {v | v ≠ x} := by
  constructor
  · intro v
    by_cases hv : v = y
    · right
      exact fun h => hne (h.symm.trans hv)
    · exact Or.inl hv
  · intro a ha b hb
    have hax : a = x := by
      by_contra hn
      exact ha.2 hn
    have hby : b = y := by
      by_contra hn
      exact hb.2 hn
    subst a
    subst b
    exact hzero

end Model
end
end AxiomatizedMilliken.Aged
