import AxiomatizedMilliken.Applications.PassingPatterns
import AxiomatizedMilliken.Applications.ShapeProfile
import AxiomatizedMilliken.LevelTower
import Mathlib.Data.Fin.Tuple.Basic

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

abbrev Word (n : ℕ) := Fin n → α

def tower : LevelTower where
  Level := Word (α := α)
  finite := fun _ => inferInstance
  root := Fin.elim0
  root_unique := by
    intro w
    funext i
    exact Fin.elim0 i
  truncate h w := fun i => w (Fin.castLE h i)
  truncate_self := by
    intro n w
    funext i
    rfl
  truncate_comp := by
    intro l m n hl hm w
    funext i
    rfl
  zero w := Fin.snoc w zero
  truncate_zero := by
    intro n w
    funext i
    change Fin.snoc w zero i.castSucc = w i
    exact Fin.snoc_castSucc _ _ _

abbrev forest : Forest 1 where
  tree := fun _ => (tower zero).ambient
  zero := fun _ => (tower zero).zeroNode
  zero_child := fun _ => (tower zero).zeroNode_child

abbrev template : System 1 where
  forest := forest zero
  profiled := Finset.univ
  rule := fun _ => {
    allowed := Set.univ
    empty_mem := Set.mem_univ _
    downward := fun _ _ => Set.mem_univ _ }

abbrev tree := (tower zero).ambient

def appendNode (x : tree zero) (a : α) : tree zero :=
  ⟨x.rank+1, Fin.snoc x.data a⟩

theorem appendNode_covBy (x : tree zero) (a : α) :
    x ⋖ appendNode zero x a := by
  apply ((tower zero).covBy_iff _ _).mpr
  refine ⟨?_,rfl⟩
  apply ((tower zero).le_def _ _).mpr
  refine ⟨Nat.le_succ _,?_⟩
  funext i
  change Fin.snoc x.data a i.castSucc = x.data i
  exact Fin.snoc_castSucc _ _ _

theorem appendNode_injective (x : tree zero) :
    Function.Injective (appendNode zero x) := by
  intro a b h
  have he : (⟨appendNode zero x a,(tower zero).level_eq_rank _⟩ :
      AtLevel (tree zero) (x.rank+1)) =
    ⟨appendNode zero x b,(tower zero).level_eq_rank _⟩ := Subtype.ext h
  have hw := congrArg ((tower zero).decode) he
  change Fin.snoc x.data a = Fin.snoc x.data b at hw
  have hl := congrFun hw (Fin.last x.rank)
  simpa only [Fin.snoc_last] using hl

theorem appendNode_surjective_child (x : tree zero) (y : tree zero)
    (hy : x ⋖ y) : ∃ a, appendNode zero x a = y := by
  obtain ⟨hxy,hr⟩ := ((tower zero).covBy_iff _ _).mp hy
  rcases x with ⟨n,w⟩
  rcases y with ⟨m,v⟩
  change m = n+1 at hr
  subst m
  obtain ⟨_,he⟩ := ((tower zero).le_def _ _).mp hxy
  have hinit : Fin.init v = w := by
    exact he
  refine ⟨v (Fin.last n),?_⟩
  have hw : Fin.snoc w (v (Fin.last n)) = v := by
    rw [← hinit,Fin.snoc_init_self]
  exact congrArg (fun z : Word (α := α) (n+1) =>
    (⟨n+1,z⟩ : (tower zero).Node)) hw

/-- Literal alphabet labelling of the actual children. -/
def labelling : Shape.Labelling (tree zero) α where
  child x := Equiv.ofBijective
    (fun a => (⟨appendNode zero x a,appendNode_covBy zero x a⟩ :
      ChildIndex (tree zero) x)) (by
      constructor
      · intro a b h
        exact appendNode_injective zero x (congrArg Subtype.val h)
      · intro y
        obtain ⟨a,ha⟩ := appendNode_surjective_child zero x y.val y.property
        exact ⟨a,Subtype.ext ha⟩)

theorem labelling_childValue (x : tree zero) (a : α) :
    (labelling zero).childValue x a = appendNode zero x a := rfl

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

theorem zeroStep_last (i : Fin 1) {n : ℕ}
    (x : AtLevel ((forest zero).tree i) n) :
    (tower zero).decode ((forest zero).zeroStep i x) (Fin.last n) = zero := by
  let w := (tower zero).decode x
  have he : (tower zero).encode w = x := (tower zero).encode_decode x
  have hs : (forest zero).zeroStep i x = (tower zero).encode (Fin.snoc w zero) := by
    rw [← he]
    rfl
  rw [hs,(tower zero).decode_encode]
  exact Fin.snoc_last _ _

/-- Ignored endpoints in the single constrained word tree are
exactly zero children, and hence their last letter is zero. -/
theorem ignored_last_zero {n : ℕ} (x : (forest zero).Node (n+1))
    (hx : x ∈ (template zero).ignored n) :
    (tower zero).decode x.2 (Fin.last n) = zero := by
  rcases x with ⟨i,x⟩
  rcases hx with hi | ⟨y,hy⟩
  · exact (hi (Finset.mem_univ _)).elim
  · have he : (forest zero).zeroStep i y = x := Subtype.ext hy
    rw [← he]
    exact zeroStep_last zero i y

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
  pull_id := fun _ _ => PassingPatterns.pullProfile_id zero _
  pull_comp := fun _ θ ψ P => PassingPatterns.pullProfile_comp zero θ ψ P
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
    let g := truncateFamily (forest zero) (Nat.le_succ n) f
    change PassingPatterns.profile zero
      (columns zero (σ := σ ∘ (fun l : A => l.val)) (fun l : A => f l.val)) =
      PassingPatterns.profile zero
        (columns zero (σ := σ ∘ (fun l : A => l.val))
          (fun l : A => g l.val)) at hA
    have ha := hA
    rw [columns_succ zero (fun l : A => f l.val),
      columns_pullback zero g (fun l : A => l.val)] at ha
    change PassingPatterns.profile zero
      (insert (fun l : A => lastColumn zero f l.val)
        (PassingPatterns.pullColumns (fun l : A => l.val) (columns zero g))) =
      PassingPatterns.profile zero
        (PassingPatterns.pullColumns (fun l : A => l.val) (columns zero g)) at ha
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
