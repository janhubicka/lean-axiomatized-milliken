import AxiomatizedMilliken.Applications.PassingPatterns
import AxiomatizedMilliken.Applications.ShapeProfile
import AxiomatizedMilliken.Applications.WordTree

/-!
# Word-tree realization of the passing-pattern certificate

A word of length n is a function Fin n → α. The existing LevelTower
constructor supplies its rooted-tree order, ranks, and ancestor maps.
No second tree or strong-subtree definition is introduced.

The column calculus is instantiated on these actual levels, yielding a
sorted Certificate with the paper's passing-pattern values. The template
system below is used only for the tree and its neutral endpoints; its
unrestricted rule is replaced by Certificate.toSystem.
-/

namespace AxiomatizedMilliken.Applications.WordProfiles
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.SingleTree
noncomputable section

variable {α : Type} [Finite α] (zero : α)

/-- Columns of a labelled family of words. A set, not a multiset,
of columns suffices because existence of a pattern witness is all
that matters. -/
def columns {K : Type} {σ : K → Fin 1} {n : ℕ}
    (f : SortedFamily (forest zero) σ n) :
    Set (PassingPatterns.Column (α := α) K) :=
  Set.range (fun j : Fin n => fun k => (tower zero).decode (f k) j)

def lastColumn {K : Type} {σ : K → Fin 1} {n : ℕ}
    (f : SortedFamily (forest zero) σ (n+1)) :
    PassingPatterns.Column (α := α) K :=
  fun k => (tower zero).decode (f k) (Fin.last n)

theorem decode_truncate {K : Type} {σ : K → Fin 1} {n h : ℕ}
    (hn : n ≤ h) (f : SortedFamily (forest zero) σ h)
    (k : K) (j : Fin n) :
    (tower zero).decode (truncateFamily (forest zero) hn f k) j =
      (tower zero).decode (f k) (Fin.castLE hn j) := by
  have he := (tower zero).decode_ancestor hn (f k)
  exact congrFun he j

theorem columns_truncate_subset {K : Type} {σ : K → Fin 1} {n h : ℕ}
    (hn : n ≤ h) (f : SortedFamily (forest zero) σ h) :
    columns zero (truncateFamily (forest zero) hn f) ⊆ columns zero f := by
  rintro _ ⟨j,rfl⟩
  refine ⟨Fin.castLE hn j,?_⟩
  funext k
  exact (decode_truncate zero hn f k j).symm

/-- Split the column family into the preceding columns and the
last letter column. This makes the masked-replay lemma applicable. -/
theorem columns_succ {K : Type} {σ : K → Fin 1} {n : ℕ}
    (f : SortedFamily (forest zero) σ (n+1)) :
    columns zero f =
      insert (lastColumn zero f)
        (columns zero (truncateFamily (forest zero) (Nat.le_succ n) f)) := by
  ext c
  constructor
  · rintro ⟨j,rfl⟩
    cases j using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast j =>
        right
        refine ⟨j,?_⟩
        funext k
        exact decode_truncate zero (Nat.le_succ n) f k j
  · rintro (hc | ⟨j,hj⟩)
    · exact ⟨Fin.last n,hc.symm⟩
    · refine ⟨j.castSucc,?_⟩
      exact (funext (fun k => (decode_truncate zero (Nat.le_succ n) f k j).symm)).trans hj

theorem columns_pullback {K K' : Type} {σ : K → Fin 1} {n : ℕ}
    (f : SortedFamily (forest zero) σ n) (θ : K' → K) :
    columns zero (σ := σ ∘ θ) (fun k => f (θ k)) =
      PassingPatterns.pullColumns θ (columns zero f) := by
  ext c
  constructor
  · rintro ⟨j,rfl⟩
    exact ⟨fun k => (tower zero).decode (f k) j,⟨j,rfl⟩,rfl⟩
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨j,rfl⟩

theorem lastColumn_pullback {K K' : Type} {σ : K → Fin 1} {n : ℕ}
    (f : SortedFamily (forest zero) σ (n+1)) (θ : K' → K) :
    lastColumn zero (σ := σ ∘ θ) (fun k => f (θ k)) =
      lastColumn zero f ∘ θ := rfl

abbrev Value (K : Type) := OrderDual (Set (PassingPatterns.Pattern zero K))

/-- Actual passing-pattern certificate on the full word tree.
The four axioms are consequences of the independent column calculus. -/
def certificate : Certificate (forest zero) (template zero).ignored where
  Value := fun {K} _ => Value zero K
  order := fun _ => inferInstance
  value := by
    intro K _ σ n f
    exact PassingPatterns.profile zero (columns zero f)
  pull := fun _ θ P => PassingPatterns.pullProfile zero θ P
  pull_id := by
    intro K σ P
    exact PassingPatterns.pullProfile_id zero P
  pull_comp := by
    intro K K' K'' σ θ ψ P
    exact PassingPatterns.pullProfile_comp zero θ ψ P
  pull_mono := by
    intro K K' σ θ
    intro P Q h
    exact PassingPatterns.pullProfile_mono zero θ h
  natural := by
    intro K K' _ _ σ θ n f
    change PassingPatterns.profile zero
      (columns zero (σ := σ ∘ θ) (fun k => f (θ k))) = _
    rw [columns_pullback zero f θ]
    exact PassingPatterns.profile_pullback zero θ (columns zero f)
  monotone := by
    intro K _ σ n h hn f
    exact PassingPatterns.profile_mono zero (columns_truncate_subset zero hn f)
  empty_constant := by
    intro σ n
    exact PassingPatterns.empty_labels zero _ _
  zero_complete := by
    intro K _ σ n f A hA hz
    let θ : A → K := fun l => l.val
    let g := truncateFamily (forest zero) (Nat.le_succ n) f
    let fA : SortedFamily (forest zero) (σ ∘ θ) (n+1) := fun l => f (θ l)
    let gA := truncateFamily (forest zero) (Nat.le_succ n) fA
    -- Restricting labels commutes definitionally with truncating words.
    -- State the resulting column identity explicitly on the restricted
    -- family, rather than ask rw to find it under two different lambdas.
    have hold : columns zero gA =
        PassingPatterns.pullColumns θ (columns zero g) :=
      columns_pullback zero g θ
    have hlast : lastColumn zero fA = (fun l : A => lastColumn zero f l.val) :=
      rfl
    have hnew : columns zero fA =
        insert (fun l : A => lastColumn zero f l.val)
          (PassingPatterns.pullColumns θ (columns zero g)) := by
      calc
        columns zero fA = insert (lastColumn zero fA) (columns zero gA) :=
          columns_succ zero fA
        _ = _ := by rw [hlast,hold]
    change PassingPatterns.profile zero (columns zero fA) =
      PassingPatterns.profile zero (columns zero gA) at hA
    have ha := (congrArg (PassingPatterns.profile zero) hnew).symm.trans
      (hA.trans (congrArg (PassingPatterns.profile zero) hold))
    change PassingPatterns.profile zero (columns zero f) =
      PassingPatterns.profile zero (columns zero g)
    rw [columns_succ zero f]
    apply PassingPatterns.zero_completion zero (columns zero g) (lastColumn zero f) A ha
    intro l hl
    exact ignored_last_zero zero (tagFamily (forest zero) f l) (hz l hl)

abbrev system := Certificate.toSystem (template zero) (certificate zero)

/-- The exact one-step rule on word families: the new column is
all zero or a zero-restriction of one old column. -/
theorem step_iff_masked_replay {K : Type} [Finite K]
    {σ : K → Fin 1} {n : ℕ} (f : SortedFamily (forest zero) σ (n+1)) :
    (system zero).BoringStep n (Set.range (tagFamily (forest zero) f)) ↔
      (∀ k, lastColumn zero f k = zero) ∨
        ∃ b ∈ columns zero (truncateFamily (forest zero) (Nat.le_succ n) f),
          ∀ k, lastColumn zero f k = zero ∨ lastColumn zero f k = b k := by
  rw [Certificate.step_of_family (template zero) (certificate zero) f]
  change PassingPatterns.profile zero (columns zero f) =
      PassingPatterns.profile zero
        (columns zero (truncateFamily (forest zero) (Nat.le_succ n) f)) ↔ _
  rw [columns_succ zero f]
  exact PassingPatterns.boring_column_iff zero _ _

end
end AxiomatizedMilliken.Applications.WordProfiles
