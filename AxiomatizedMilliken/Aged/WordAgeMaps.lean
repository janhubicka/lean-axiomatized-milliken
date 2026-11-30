import AxiomatizedMilliken.Aged.CodingSynchronization
import AxiomatizedMilliken.Aged.AgedDenseMatrix

/-!
# Finite word age maps and zero completion across an arbitrary gap

This is the finite calculus required by the stage recursion of the
relative aged pigeonhole theorem. In particular, completion of a
partial map is on the whole labelled family, not separately on
each transversal.

An age-preserving full source-level map can be padded to a coding
node of the correct unary colour by left-density. The result is
an actual AgedRow and preserves all the earlier word prefixes.
-/

namespace AxiomatizedMilliken.Aged
open Model
noncomputable section

variable {P : Palette} {K : ModelClass P}

theorem age_family_pullback {V W L J : Type}
    (B : Model P V) (C : Model P W)
    (f : L → V → P.Binary) (g : L → W → P.Binary)
    (he : age K B f = age K C g) (θ : J → L) :
    age K B (f ∘ θ) = age K C (g ∘ θ) :=
  (age_natural K B f θ).trans
    ((congrArg (pullAge θ) he).trans (age_natural K C g θ).symm)

/-- Joint completion across an arbitrary finite gap. The restriction
to active labels preserves its age; all inactive future vertices
have zero relations to all new base vertices. Free amalgamation
of the old full glue and the new active glue proves the converse
inclusion. No extra assumption on the inactive old words is used. -/
theorem age_complete_gap (hh : Hereditary K) (hf : FreeClosed K)
    {L : Type} {m n : ℕ} (B : Model P (Fin n)) (hmn : m ≤ n)
    (f : L → Words P m) (g : L → Words P n) (S : Set L)
    (he : ∀ l, cut (P := P) hmn (g l) = f l)
    (ha : age K (B.finitePrefix hmn) (fun l : S => f l.val) =
      age K B (fun l : S => g l.val))
    (hz : ∀ l ∉ S, ∀ i : Fin n, m ≤ i.val → g l i = P.zero) :
    age K B g = age K (B.finitePrefix hmn) f := by
  classical
  apply Set.Subset.antisymm
  · exact age_subset_of_base_embedding K hh (B.finitePrefixEmb hmn) f g
      (fun l i => congrFun (he l) i)
  · intro t ht
    let D := t.model
    let φ := t.label
    let U : Set (Fin t.size) := {v | φ v ∈ S}
    let D₀ := D.restrict U
    let ψ : U → S := fun v => ⟨φ v.val,v.property⟩
    let oldFull := D.glue (B.finitePrefix hmn) (fun v => f (φ v))
    let oldActive := D₀.glue (B.finitePrefix hmn) (fun v => f (φ v.val))
    let newActive := D₀.glue B (fun v => g (φ v.val))
    let newFull := D.glue B (fun v => g (φ v))
    have hOld : K oldFull := ht
    have hOA : K oldActive := hh hOld
      ⟨Model.glueEmbedding (Model.Emb.inclusion D U)
        (Model.Emb.id (B.finitePrefix hmn)) (fun _ _ => rfl)⟩
    have hNA : K newActive :=
      ((age_eq_iff K hh (B.finitePrefix hmn) B _ _).mp ha D₀ ψ).mp hOA
    let e : Model.Emb oldFull newFull :=
      Model.glueEmbedding (Model.Emb.id D) (B.finitePrefixEmb hmn)
        (fun v i => congrFun (he (φ v)) i)
    let a : Model.Emb newActive newFull :=
      Model.glueEmbedding (Model.Emb.inclusion D U) (Model.Emb.id B)
        (fun _ _ => rfl)
    have hcover : newFull.FreeCover (Set.range e.toFun) (Set.range a.toFun) := by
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
            have hv : φ v ∉ S := by
              intro h
              exact hx.2 ⟨Sum.inl (⟨v,h⟩ : U),rfl⟩
            have hi : m ≤ i.val := by
              by_contra hn
              have hi' : i.val < m := Nat.lt_of_not_ge hn
              exact hy.2 ⟨Sum.inr (⟨i.val,hi'⟩ : Fin m),
                congrArg Sum.inr (Fin.ext rfl)⟩
            exact hz (φ v) hv i hi
    exact free_of_embedding_cover K hh hf e a hcover hOld hNA

/-- The direct completion operation in the literal Fin-word model. -/
def completeWords {m n : ℕ} (S : Set (Words P m))
    (g : S → Words P n) : Words P m → Words P n := by
  classical
  exact fun w => if h : w ∈ S then g ⟨w,h⟩ else padded (P := P) w

theorem completeWords_mem {m n : ℕ} (S : Set (Words P m))
    (g : S → Words P n) (w : Words P m) (hw : w ∈ S) :
    completeWords S g w = g ⟨w,hw⟩ := by
  classical
  unfold completeWords
  rw [dif_pos hw]

theorem completeWords_not_mem {m n : ℕ} (S : Set (Words P m))
    (g : S → Words P n) (w : Words P m) (hw : w ∉ S) :
    completeWords S g w = padded (P := P) w := by
  classical
  unfold completeWords
  rw [dif_neg hw]

theorem completeWords_cut {m n : ℕ} (hmn : m ≤ n)
    (S : Set (Words P m)) (g : S → Words P n)
    (he : ∀ x, cut (P := P) hmn (g x) = x.val)
    (w : Words P m) :
    cut (P := P) hmn (completeWords S g w) = w := by
  classical
  by_cases hw : w ∈ S
  · rw [completeWords_mem S g w hw]
    exact he ⟨w,hw⟩
  · rw [completeWords_not_mem S g w hw]
    funext i
    exact padded_old hmn w i

theorem completeWords_age (hh : Hereditary K) (hf : FreeClosed K)
    (A : GoodPresentation K) {m n : ℕ} (hmn : m ≤ n)
    (S : Set (Words P m)) (g : S → Words P n)
    (he : ∀ x, cut (P := P) hmn (g x) = x.val)
    (ha : age K (A.model.initialModel m) (fun x : S => x.val) =
      age K (A.model.initialModel n) g) :
    age K (A.model.initialModel n) (completeWords S g) =
      age K (A.model.initialModel m) (id : Words P m → Words P m) := by
  classical
  have hrestrict : (fun x : S => completeWords S g x.val) = g :=
    funext (fun x => completeWords_mem S g x.val x.property)
  have hactive : age K ((A.model.initialModel n).finitePrefix hmn)
      (fun x : S => x.val) =
      age K (A.model.initialModel n) (fun x : S => completeWords S g x.val) := by
    rw [hrestrict]
    exact ha
  exact age_complete_gap hh hf (A.model.initialModel n) hmn
    (id : Words P m → Words P m) (completeWords S g) S
    (completeWords_cut hmn S g he) hactive
    (fun w hw i hi => (congrFun (completeWords_not_mem S g w hw) i).trans
      (padded_new w i hi))

/-- The normalized coding word of every actual source vertex is
allowed over its initial model. -/
theorem actual_allowed (hh : Hereditary K) (A : GoodPresentation K) (m : ℕ) :
    Allowed (K := K) (A.model.initialModel m) (A.model.unary m) (A.model.coding m) := by
  let B := A.model.initialModel (m+1)
  let E := (singleton (B.unary (Fin.last m))).glue B.old (fun _ => lastCode B)
  let e : Model.Emb E B := {
    toFun := (addVertex m).symm
    injective := (addVertex m).symm.injective
    map_unary := by
      intro x
      cases x <;> rfl
    map_rel := by
      intro x y
      cases x with
      | inl x =>
        cases y with
        | inl y => exact B.diagonal _
        | inr j => rfl
      | inr i =>
        cases y with
        | inl y => exact B.reverse (Fin.last m) i.castSucc
        | inr j => rfl }
  exact hh (A.good (m+1)) ⟨e⟩

/-- Transfer admissibility of the next coding vertex using only the
single-vertex test; the full labelled-age equality is stronger. -/
theorem fullMap_allowed (hh : Hereditary K) (A B : GoodPresentation K)
    {m n : ℕ} (f : Words P m → Words P n)
    (ha : age K (A.model.initialModel m) (id : Words P m → Words P m) =
      age K (B.model.initialModel n) f) :
    Allowed (K := K) (B.model.initialModel n) (A.model.unary m)
      (f (A.model.coding m)) :=
  ((age_eq_iff K hh (A.model.initialModel m) (B.model.initialModel n)
    id f).mp ha (singleton (A.model.unary m))
    (fun _ : Unit => A.model.coding m)).mp (actual_allowed hh A m)

/-- A full-level age map need not yet meet the coding node.
Left-density produces an actual aged row extending this map by
common zero padding, at arbitrarily large target height. -/
theorem realize_fullMap (hh : Hereditary K) (hf : FreeClosed K)
    (A B : GoodPresentation K) (hD : LeftDense B)
    {m n : ℕ} (f : Words P m → Words P n)
    (hi : Function.Injective f)
    (ha : age K (A.model.initialModel m) (id : Words P m → Words P m) =
      age K (B.model.initialModel n) f) (bound : ℕ) :
    ∃ (r : AgedRow A B m) (hn : n ≤ r.height),
      bound ≤ r.height ∧ ∀ w, r.map w = padded (P := P) (f w) := by
  obtain ⟨H,hbound,hn,hu,hcode⟩ := hD n (A.model.unary m)
    (f (A.model.coding m)) (fullMap_allowed hh A B f ha) bound
  let g : Words P m → Words P H := fun w => padded (P := P) (f w)
  have hcut (w : Words P m) : cut (P := P) hn (g w) = f w := by
    funext i
    exact padded_old hn (f w) i
  let r : AgedRow A B m := {
    height := H
    map := g
    injective := by
      intro x y he
      apply hi
      exact (hcut x).symm.trans ((congrArg (cut (P := P) hn) he).trans (hcut y))
    age_eq := ha.trans (age_pad hh hf (B.model.initialModel H) hn
      (B.good H) f).symm
    coding_eq := hcode.symm
    unary_eq := hu.symm }
  exact ⟨r,hn,hbound,fun _ => rfl⟩

end
end AxiomatizedMilliken.Aged
