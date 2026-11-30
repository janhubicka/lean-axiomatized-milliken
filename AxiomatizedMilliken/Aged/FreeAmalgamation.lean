import AxiomatizedMilliken.Aged.BinaryStructure
import Mathlib.Data.Nat.Find

/-!
# Free amalgamation iff forbidding irreducibles

The class interface is on finite models over arbitrary finite vertex
types. Heredity under embeddings includes isomorphism invariance.
The cover formulation of free amalgamation permits arbitrary overlap
and does not require choosing a particular pushout presentation.

The converse chooses a bad finite model of least cardinality among
those embedding into the given excluded model. This avoids a nested
subtype/cardinality argument and supplies the actual forbidden witness.
-/

namespace AxiomatizedMilliken.Aged
open Model
noncomputable section

variable {P : Palette}

abbrev ModelClass (P : Palette) := {V : Type} → Model P V → Prop

def Hereditary (K : ModelClass P) : Prop :=
  ∀ {V W : Type} [Finite V] [Finite W] {A : Model P V} {B : Model P W},
    K B → Nonempty (Model.Emb A B) → K A

def EmptyGood (K : ModelClass P) : Prop :=
  ∀ {V : Type} [Finite V] [IsEmpty V] (A : Model P V), K A

def FreeClosed (K : ModelClass P) : Prop :=
  ∀ {V : Type} [Finite V] (A : Model P V) (S T : Set V),
    A.FreeCover S T → K (A.restrict S) → K (A.restrict T) → K A

def Forb (F : ModelClass P) {V : Type} (A : Model P V) : Prop :=
  ∀ {W : Type} [Finite W] (B : Model P W), F B →
    ¬ Nonempty (Model.Emb B A)

def AllIrreducible (F : ModelClass P) : Prop :=
  ∀ {V : Type} [Finite V] (A : Model P V), F A → A.Irreducible

theorem forb_hereditary (F : ModelClass P) : Hereditary (Forb F) := by
  intro V W _ _ A B hB he
  intro X _ C hC hbad
  obtain ⟨e⟩ := he
  obtain ⟨g⟩ := hbad
  exact hB C hC ⟨e.comp g⟩

theorem forb_empty (F : ModelClass P) (hF : AllIrreducible F) :
    EmptyGood (Forb F) := by
  intro V _ _ A W _ B hB he
  obtain ⟨v⟩ := (hF B hB).1
  obtain ⟨e⟩ := he
  exact isEmptyElim (e.toFun v)

/-- Every forbidden irreducible in a free amalgam would already be
contained in one of its sides. -/
theorem forb_freeClosed (F : ModelClass P) (hF : AllIrreducible F) :
    FreeClosed (Forb F) := by
  intro V _ A S T hc hS hT W _ B hB he
  obtain ⟨e⟩ := he
  rcases Model.irreducible_in_one_side e (hF B hB) hc with h | h
  · exact hS B hB ⟨e.factor S h⟩
  · exact hT B hB ⟨e.factor T h⟩

def MinimalBad (K : ModelClass P) {V : Type} (A : Model P V) : Prop :=
  ¬ K A ∧ ∀ S : Set V, S ≠ Set.univ → K (A.restrict S)

/-- A minimal excluded model is irreducible; otherwise its two
proper restrictions, deleting opposite vertices, freely amalgamate
to recover it. -/
theorem minimalBad_irreducible (K : ModelClass P) (he : EmptyGood K)
    (hf : FreeClosed K) {V : Type} [Finite V] (A : Model P V)
    (hA : MinimalBad K A) : A.Irreducible := by
  classical
  refine ⟨?_,?_⟩
  · by_contra hn
    letI : IsEmpty V := ⟨fun x => hn ⟨x⟩⟩
    exact hA.1 (he A)
  · intro x y hne hz
    let S : Set V := {v | v ≠ y}
    let T : Set V := {v | v ≠ x}
    have hS : S ≠ Set.univ := by
      intro h
      have hy : y ∈ S := h.symm ▸ Set.mem_univ y
      exact hy rfl
    have hT : T ≠ Set.univ := by
      intro h
      have hx : x ∈ T := h.symm ▸ Set.mem_univ x
      exact hx rfl
    exact hA.1 (hf A S T (A.freeCover_remove_pair hne hz)
      (hA.2 S hS) (hA.2 T hT))

theorem card_proper_subset {V : Type} [Finite V] (S : Set V)
    (hS : S ≠ Set.univ) : Nat.card S < Nat.card V := by
  classical
  letI : Fintype V := Fintype.ofFinite V
  letI : Fintype S := Fintype.ofFinite S
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective
    (fun x : S => x.val) Subtype.val_injective
  intro hsurj
  apply hS
  ext v
  constructor
  · exact fun _ => Set.mem_univ _
  · intro _
    obtain ⟨x,hx⟩ := hsurj v
    rw [← hx]
    exact x.property

/-- Every finite excluded model contains a minimal excluded model.
No finiteness assumption on the family of obstructions is used. -/
theorem exists_minimalBad (K : ModelClass P)
    {V : Type} [Finite V] (A : Model P V) (hA : ¬ K A) :
    ∃ (W : Type) (_ : Finite W) (B : Model P W),
      MinimalBad K B ∧ Nonempty (Model.Emb B A) := by
  classical
  let witness (n : ℕ) := ∃ (W : Type) (_ : Finite W) (B : Model P W),
    Nat.card W = n ∧ ¬ K B ∧ Nonempty (Model.Emb B A)
  have hex : ∃ n, witness n :=
    ⟨Nat.card V,V,inferInstance,A,rfl,hA,⟨Model.Emb.id A⟩⟩
  obtain ⟨W,hW,B,hcard,hbad,⟨e⟩⟩ := Nat.find_spec hex
  letI : Finite W := hW
  refine ⟨W,hW,B,⟨hbad,?_⟩,⟨e⟩⟩
  intro S hS
  by_contra hbadS
  have hlt := card_proper_subset S hS
  rw [hcard] at hlt
  exact Nat.find_min hex hlt
    ⟨S,inferInstance,B.restrict S,rfl,hbadS,
      ⟨e.comp (Model.Emb.inclusion B S)⟩⟩

theorem minimalBad_forb_iff (K : ModelClass P) (hK : Hereditary K)
    {V : Type} [Finite V] (A : Model P V) :
    K A ↔ Forb (MinimalBad K) A := by
  constructor
  · intro hA W _ B hB he
    exact hB.1 (hK hA he)
  · intro hF
    by_contra hA
    obtain ⟨W,hW,B,hB,he⟩ := exists_minimalBad K A hA
    letI : Finite W := hW
    exact hF B hB he

/-- The exact finite free-amalgamation characterization in the
appendix, quantified over all finite vertex types. The left side
assumes heredity and the empty model; the right side requires only
a family of irreducibles, not a finite family. -/
theorem freeClosed_iff_forb (K : ModelClass P) (hh : Hereditary K)
    (he : EmptyGood K) :
    FreeClosed K ↔ ∃ F : ModelClass P, AllIrreducible F ∧
      ∀ {V : Type} [Finite V] (A : Model P V), K A ↔ Forb F A := by
  constructor
  · intro hf
    refine ⟨MinimalBad K,?_,?_⟩
    · intro V _ A hA
      exact minimalBad_irreducible K he hf A hA
    · intro V _ A
      exact minimalBad_forb_iff K hh A
  · rintro ⟨F,hF,hiff⟩ V _ A S T hc hS hT
    exact (hiff A).mpr (forb_freeClosed F hF A S T hc
      ((hiff (A.restrict S)).mp hS) ((hiff (A.restrict T)).mp hT))

end
end AxiomatizedMilliken.Aged
