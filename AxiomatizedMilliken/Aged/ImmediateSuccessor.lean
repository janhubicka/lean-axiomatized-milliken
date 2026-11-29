import AxiomatizedMilliken.Aged.LabelledAge

/-!
# Moving the final base vertex into the future test

The immediate-successor age lemma is a finite rearrangement of
glued structures. We prove it over actual Fin (n+1) base models,
without assuming that the new age equality holds.
-/

namespace AxiomatizedMilliken.Aged
open Model
noncomputable section

variable {P : Palette}

def singleton (u : P.Unary) : Model P Unit where
  unary _ := u
  rel _ _ := P.zero
  diagonal _ := rfl
  reverse _ _ := P.flip_zero.symm

def lastCode {n : ℕ} (B : Model P (Fin (n+1))) :
    Fin n → P.Binary :=
  fun i => B.rel (Fin.last n) i.castSucc

def augment {V : Type} {n : ℕ} (D : Model P V)
    (φ : V → Fin (n+1) → P.Binary) (u : P.Unary) : Model P (V ⊕ Unit) :=
  D.glue (singleton u) (fun v _ => φ v (Fin.last n))

def augmentLabels {V : Type} {n : ℕ} (B : Model P (Fin (n+1)))
    (φ : V → Fin (n+1) → P.Binary) : V ⊕ Unit → Fin n → P.Binary :=
  Sum.elim (fun v => Fin.init (φ v)) (fun _ => lastCode B)

/-- The test vertex, then the old base, then the new base vertex:
the permutation merely moves that final vertex between summands. -/
def moveVertex {V : Type} (n : ℕ) : (V ⊕ Unit) ⊕ Fin n → V ⊕ Fin (n+1)
  | .inl (.inl v) => .inl v
  | .inl (.inr _) => .inr (Fin.last n)
  | .inr i => .inr i.castSucc

def moveVertexEquiv (V : Type) (n : ℕ) : (V ⊕ Unit) ⊕ Fin n ≃ V ⊕ Fin (n+1) where
  toFun := moveVertex n
  invFun := Sum.elim (fun v => Sum.inl (Sum.inl v))
    (Fin.lastCases (Sum.inl (Sum.inr ())) (fun i => Sum.inr i))
  left_inv := by
    intro x
    rcases x with (v|u)|i
    · rfl
    · cases u
      simp [moveVertex]
    · simp [moveVertex]
  right_inv := by
    intro x
    rcases x with v|i
    · rfl
    · cases i using Fin.lastCases <;> simp [moveVertex]

/-- Explicit isomorphism in the gluing argument. All comparisons
are literal colour equalities; the only non-definitional ones use
the reverse-colour and diagonal axioms of the final base model. -/
def moveVertexEmbedding {V : Type} {n : ℕ}
    (B : Model P (Fin (n+1))) (D : Model P V)
    (φ : V → Fin (n+1) → P.Binary) :
    Emb ((augment D φ (B.unary (Fin.last n))).glue B.old (augmentLabels B φ))
      (D.glue B φ) where
  toFun := moveVertex n
  injective := (moveVertexEquiv V n).injective
  map_unary := by
    intro x
    rcases x with (v|u)|i <;> rfl
  map_rel := by
    intro x y
    rcases x with (v|u)|i <;> rcases y with (w|z)|j
    · rfl
    · rfl
    · rfl
    · rfl
    · exact B.diagonal _
    · rfl
    · rfl
    · exact B.reverse (Fin.last n) i.castSucc
    · rfl

theorem move_vertex_good_iff (K : ModelClass P) (hh : Hereditary K)
    {V : Type} [Finite V] {n : ℕ} (B : Model P (Fin (n+1)))
    (D : Model P V) (φ : V → Fin (n+1) → P.Binary) :
    K ((augment D φ (B.unary (Fin.last n))).glue B.old (augmentLabels B φ)) ↔
      K (D.glue B φ) :=
  good_iff_of_surjective K hh (moveVertexEmbedding B D φ)
    (moveVertexEquiv V n).surjective

def successorMap {m n : ℕ} (γ : (Fin m → P.Binary) → (Fin n → P.Binary))
    (s : Fin (m+1) → P.Binary) : Fin (n+1) → P.Binary :=
  Fin.snoc (α := fun _ : Fin (n+1) => P.Binary) (γ (Fin.init s)) (s (Fin.last m))

theorem successorMap_init {m n : ℕ}
    (γ : (Fin m → P.Binary) → (Fin n → P.Binary)) (s : Fin (m+1) → P.Binary) :
    Fin.init (successorMap γ s) = γ (Fin.init s) := by
  unfold successorMap
  exact Fin.init_snoc _ _

theorem successorMap_last {m n : ℕ}
    (γ : (Fin m → P.Binary) → (Fin n → P.Binary)) (s : Fin (m+1) → P.Binary) :
    successorMap γ s (Fin.last n) = s (Fin.last m) := by
  unfold successorMap
  exact Fin.snoc_last _ _

theorem successorMap_injective {m n : ℕ}
    (γ : (Fin m → P.Binary) → (Fin n → P.Binary)) (hg : Function.Injective γ) :
    Function.Injective (successorMap γ) := by
  intro s t h
  have hi : Fin.init s = Fin.init t := hg
    ((successorMap_init γ s).symm.trans
      ((congrArg (fun u : Fin (n+1) → P.Binary => Fin.init u) h).trans
        (successorMap_init γ t)))
  have hl : s (Fin.last m) = t (Fin.last m) :=
    (successorMap_last γ s).symm.trans
      ((congrFun h (Fin.last n)).trans (successorMap_last γ t))
  calc
    s = Fin.snoc (Fin.init s) (s (Fin.last m)) := (Fin.snoc_init_self s).symm
    _ = Fin.snoc (Fin.init t) (t (Fin.last m)) := by rw [hi,hl]
    _ = t := Fin.snoc_init_self t

/-- The literal immediate-successor map preserves labelled ages
if the old full-level age map sends the coding word to the coding
word and preserves the unary colour. This is the combinatorial
content of the appendix's immediate-successor lemma. -/
theorem successor_age (K : ModelClass P) (hh : Hereditary K)
    {m n : ℕ} (A : Model P (Fin (m+1))) (B : Model P (Fin (n+1)))
    (γ : (Fin m → P.Binary) → (Fin n → P.Binary))
    (hAge : age K A.old (id : (Fin m → P.Binary) → _) = age K B.old γ)
    (hc : γ (lastCode A) = lastCode B)
    (hu : A.unary (Fin.last m) = B.unary (Fin.last n)) :
    age K A (id : (Fin (m+1) → P.Binary) → _) =
      age K B (successorMap γ) := by
  apply (age_eq_iff K hh A B _ _).mpr
  intro V _ D φ
  let D' := augment D φ (A.unary (Fin.last m))
  let ψ := augmentLabels A φ
  have htest := (age_eq_iff K hh A.old B.old _ _).mp hAge D' ψ
  have hD : augment D (successorMap γ ∘ φ) (B.unary (Fin.last n)) = D' := by
    unfold augment D'
    have hcross : (fun v : V => fun _ : Unit =>
        (successorMap γ (φ v)) (Fin.last n)) =
        (fun v : V => fun _ : Unit => φ v (Fin.last m)) := by
      funext v u
      exact successorMap_last γ (φ v)
    change D.glue (singleton (B.unary (Fin.last n)))
      (fun v _ => successorMap γ (φ v) (Fin.last n)) = _
    rw [← hu,hcross]
    rfl
  have hψ : augmentLabels B (successorMap γ ∘ φ) = γ ∘ ψ := by
    funext x
    cases x with
    | inl v => exact successorMap_init γ (φ v)
    | inr v => exact hc.symm
  change K (D.glue A φ) ↔ K (D.glue B (successorMap γ ∘ φ))
  have hA := move_vertex_good_iff K hh A D φ
  have hB := move_vertex_good_iff K hh B D (successorMap γ ∘ φ)
  rw [hD,hψ] at hB
  exact hA.symm.trans (htest.trans hB)

end
end AxiomatizedMilliken.Aged
