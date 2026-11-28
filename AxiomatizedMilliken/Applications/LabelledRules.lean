import AxiomatizedMilliken.Boring

/-!
# Labelled one-step axioms and hereditary rules

This is the descent from (B1)--(B3) in the manuscript to literal sets
of nonignored endpoints. The label types are finite, and endpoints
may repeat. The endpoint type is finite (in applications, the tagged
nodes of a fixed tree level).

The essential observation is that the map onto its range has a
section. Hence no information about repetitions of labels survives
the pullback axiom. Zero completion then deletes the ignored labels.
-/

namespace AxiomatizedMilliken.Applications
noncomputable section

structure LabelledRule (α : Type) [Finite α] (Z : Set α) where
  boring : ∀ {L : Type} [Finite L], (L → α) → Prop
  pullback : ∀ {L L' : Type} [Finite L] [Finite L']
    (f : L → α) (θ : L' → L), boring f → boring (f ∘ θ)
  empty_boring : boring (fun x : Empty => x.elim)
  complete : ∀ {L : Type} [Finite L] (f : L → α) (A : Set L),
    boring (fun x : A => f x.val) →
    (∀ l ∉ A, f l ∈ Z) → boring f

namespace LabelledRule
variable {α : Type} [Finite α] {Z : Set α} (R : LabelledRule α Z)

/-- Pullback along a surjection reflects boringness by choosing a
right inverse. No injectivity of the family is assumed. -/
theorem boring_pullback_iff {L L' : Type} [Finite L] [Finite L']
    (f : L → α) (θ : L' → L) (hθ : Function.Surjective θ) :
    R.boring (f ∘ θ) ↔ R.boring f := by
  constructor
  · intro hb
    let s : L → L' := fun l => Classical.choose (hθ l)
    have hs : (f ∘ θ) ∘ s = f := by
      funext l
      exact congrArg f (Classical.choose_spec (hθ l))
    have hh := R.pullback (f ∘ θ) s hb
    rw [hs] at hh
    exact hh
  · exact R.pullback f θ

theorem boring_range_iff {L : Type} [Finite L] (f : L → α) :
    R.boring f ↔ R.boring (fun x : Set.range f => x.val) := by
  let θ : L → Set.range f := fun l => ⟨f l,⟨l,rfl⟩⟩
  have hθ : Function.Surjective θ := by
    rintro ⟨x,⟨l,hl⟩⟩
    exact ⟨l,Subtype.ext hl⟩
  exact R.boring_pullback_iff (fun x : Set.range f => x.val) θ hθ

/-- The underlying hereditary family. Its values on sets that contain
ignored endpoints are irrelevant to the recovered rule. -/
def toBoringFamily : BoringFamily α where
  allowed := {X | R.boring (fun x : X => x.val)}
  empty_mem := by
    let θ : (∅ : Set α) → Empty := fun x => False.elim x.property
    have h := R.pullback (fun x : Empty => x.elim) θ R.empty_boring
    have he : (fun x : Empty => (x.elim : α)) ∘ θ =
        (fun x : (∅ : Set α) => x.val) := by
      funext x
      exact False.elim x.property
    rw [he] at h
    exact h
  downward := by
    intro X Y hXY hY
    let θ : X → Y := fun x => ⟨x.val,hXY x.property⟩
    exact R.pullback (fun y : Y => y.val) θ hY

theorem active_range {L : Type} [Finite L] (f : L → α) :
    Set.range (fun l : {l : L | f l ∉ Z} => f l.val) =
      Set.range f \ Z := by
  ext x
  constructor
  · rintro ⟨⟨l,hl⟩,rfl⟩
    exact ⟨⟨l,rfl⟩,hl⟩
  · rintro ⟨⟨l,rfl⟩,hl⟩
    exact ⟨⟨l,hl⟩,rfl⟩

/-- The recovered hereditary test is exactly the original labelled
test, not just a sufficient condition for it. -/
theorem boring_iff_set_boring {L : Type} [Finite L] (f : L → α) :
    R.boring f ↔ R.toBoringFamily.Boring Z (Set.range f) := by
  classical
  let A : Set L := {l | f l ∉ Z}
  let g : A → α := fun l => f l.val
  have he : Set.range g = Set.range f \ Z := active_range (Z := Z) f
  have htransport := congrArg (fun X : Set α => R.boring (fun x : X => x.val)) he
  constructor
  · intro hb
    have hg : R.boring g := R.pullback f (fun l : A => l.val) hb
    exact htransport.mp ((R.boring_range_iff g).mp hg)
  · intro hb
    change R.boring (fun x : (Set.range f \ Z : Set α) => x.val) at hb
    have hg := (R.boring_range_iff g).mpr (htransport.mpr hb)
    apply R.complete f A hg
    intro l hl
    by_contra hn
    exact hl hn

/-- Conversely, every hereditary endpoint rule gives all three
labelled one-step axioms, with ignored endpoints allowed freely. -/
def ofBoringFamily (B : BoringFamily α) (Z : Set α) :
    LabelledRule α Z where
  boring f := B.Boring Z (Set.range f)
  pullback f θ hf := B.boring_range_comp Z f θ hf
  empty_boring := by
    have he : Set.range (fun x : Empty => (x.elim : α)) = ∅ := by
      ext x
      constructor
      · rintro ⟨l,_⟩
        exact l.elim
      · intro h
        exact False.elim h
    change B.Boring Z (Set.range (fun x : Empty => (x.elim : α)))
    rw [he]
    exact B.boring_empty Z
  complete f A hA hZ := by
    let g : A → α := fun l => f l.val
    have hz : f '' Aᶜ ⊆ Z := by
      rintro _ ⟨l,hl,rfl⟩
      exact hZ l hl
    have h := B.boring_union_ignored hA hz
    apply B.boring_mono _ h
    rintro _ ⟨l,rfl⟩
    by_cases hl : l ∈ A
    · exact Or.inl ⟨(⟨l,hl⟩ : A),rfl⟩
    · exact Or.inr ⟨l,hl,rfl⟩

theorem recovered_family_iff (B : BoringFamily α) (X : Set α) :
    ((ofBoringFamily B Z).toBoringFamily).Boring Z X ↔ B.Boring Z X := by
  have he : Set.range (fun x : X => x.val) = X := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  have h := (ofBoringFamily B Z).boring_iff_set_boring (fun x : X => x.val)
  change B.Boring Z (Set.range (fun x : X => x.val)) ↔
    ((ofBoringFamily B Z).toBoringFamily).Boring Z (Set.range (fun x : X => x.val)) at h
  rw [he] at h
  exact h.symm

end LabelledRule
end
end AxiomatizedMilliken.Applications
