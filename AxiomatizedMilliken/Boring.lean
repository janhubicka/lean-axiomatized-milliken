import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic

/-!
# Hereditary boring extensions

The primitive data are hereditary families of nonzero endpoints. Sets,
rather than lists of labels, are used since repeating an endpoint cannot
change boringness. This module has no tree-specific assumptions.
-/

namespace AxiomatizedMilliken

universe u v w

structure BoringFamily (α : Type u) where
  allowed : Set (Set α)
  empty_mem : ∅ ∈ allowed
  downward : ∀ {X Y : Set α}, X ⊆ Y → Y ∈ allowed → X ∈ allowed

namespace BoringFamily

variable {α : Type u} (B : BoringFamily α)

/-- The ignored set contains zero endpoints and endpoints of independent
coordinates. Only its complement is tested by the hereditary rule. -/
def Boring (ignored X : Set α) : Prop :=
  X \ ignored ∈ B.allowed

theorem boring_mono {Z X Y : Set α} (hXY : X ⊆ Y)
    (hY : B.Boring Z Y) : B.Boring Z X := by
  apply B.downward _ hY
  intro x hx
  exact ⟨hXY hx.1, hx.2⟩

theorem boring_empty (Z : Set α) : B.Boring Z ∅ := by
  simpa [Boring] using B.empty_mem

theorem boring_of_subset_ignored {Z X : Set α}
    (hX : X ⊆ Z) : B.Boring Z X := by
  apply B.downward (Y := ∅) _ B.empty_mem
  intro x hx
  exact (hx.2 (hX hx.1)).elim

/-- Zero completion, the main structural axiom in the manuscript. -/
theorem boring_union_ignored {Z X Y : Set α}
    (hX : B.Boring Z X) (hY : Y ⊆ Z) :
    B.Boring Z (X ∪ Y) := by
  apply B.downward _ hX
  intro x hx
  rcases hx.1 with hxX | hxY
  · exact ⟨hxX, hx.2⟩
  · exact (hx.2 (hY hxY)).elim

theorem boring_union_ignored_iff {Z X Y : Set α}
    (hY : Y ⊆ Z) :
    B.Boring Z (X ∪ Y) ↔ B.Boring Z X :=
  ⟨B.boring_mono (fun _ hx => Or.inl hx),
    fun h => B.boring_union_ignored h hY⟩

/-- Pulling back a labelled family, including repetitions. -/
theorem boring_range_comp {L : Type v} {L' : Type w}
    (Z : Set α) (f : L → α) (θ : L' → L)
    (hf : B.Boring Z (Set.range f)) :
    B.Boring Z (Set.range (f ∘ θ)) := by
  apply B.boring_mono _ hf
  rintro x ⟨l, rfl⟩
  exact ⟨θ l, rfl⟩

theorem boring_range_comp_iff {L : Type v} {L' : Type w}
    (Z : Set α) (f : L → α) (θ : L' → L)
    (hs : Function.Surjective θ) :
    B.Boring Z (Set.range (f ∘ θ)) ↔ B.Boring Z (Set.range f) := by
  constructor
  · intro h
    apply B.boring_mono _ h
    rintro x ⟨l, rfl⟩
    obtain ⟨l', hl'⟩ := hs l
    exact ⟨l', by simp [Function.comp_def, hl']⟩
  · exact B.boring_range_comp Z f θ

/-- Evaluating a table family along every controller history yields a
hereditary rule on table endpoints. The spectator itself must be neutral. -/
def sections {V : Type v} {A : Type w}
    (Z : Set α) (ev : V → A → α) (spectator : V → α)
    (hs : ∀ v, B.Boring Z {spectator v}) : BoringFamily A where
  allowed := {X | ∀ v, B.Boring Z (ev v '' X ∪ {spectator v})}
  empty_mem := by
    intro v
    simpa only [Set.image_empty, Set.empty_union] using hs v
  downward := by
    intro X Y hXY hY v
    apply B.boring_mono _ (hY v)
    intro b hb
    rcases hb with hb | hb
    · obtain ⟨a, ha, rfl⟩ := hb
      exact Or.inl ⟨a, hXY ha, rfl⟩
    · exact Or.inr hb

/-- A zero table evaluates to an ignored endpoint in the original rule.
Consequently boringness of the whole table family is exactly the test of
all its evaluations, not merely of the coloured transversals. -/
theorem sections_boring_iff {V : Type v} {A : Type w}
    (Z : Set α) (Z' : Set A) (ev : V → A → α)
    (spectator : V → α) (hs : ∀ v, B.Boring Z {spectator v})
    (hz : ∀ v a, a ∈ Z' → ev v a ∈ Z) (X : Set A) :
    (B.sections Z ev spectator hs).Boring Z' X ↔
      ∀ v, B.Boring Z (ev v '' X ∪ {spectator v}) := by
  change (∀ v, B.Boring Z (ev v '' (X \ Z') ∪ {spectator v})) ↔ _
  constructor
  · intro h v
    apply B.downward _ (h v)
    intro b hb
    rcases hb.1 with hbX | hbS
    · obtain ⟨a, ha, rfl⟩ := hbX
      have ha' : a ∉ Z' := fun haZ => hb.2 (hz v a haZ)
      exact ⟨Or.inl ⟨a, ⟨ha, ha'⟩, rfl⟩, hb.2⟩
    · exact ⟨Or.inr hbS, hb.2⟩
  · intro h v
    apply B.boring_mono _ (h v)
    intro b hb
    rcases hb with hbX | hbS
    · obtain ⟨a, ha, rfl⟩ := hbX
      exact Or.inl ⟨a, ha.1, rfl⟩
    · exact Or.inr hbS

end BoringFamily
end AxiomatizedMilliken
