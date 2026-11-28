import Mathlib.Data.Set.Countable
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

/-!
# Countable coding synchronization

For each key (the distinguished eventually-zero branch) there is an
unbounded set of permitted coding times. Each countable family of tests
has a finite colouring on those times, eventually defined. Choose
one limiting colour for every test, with simultaneous agreement on
each finite family sharing the key.

Nested unbounded reservoirs suffice. There is no need to select a
diagonal subsequence: each finite family only asks for one late time.
This lemma is independent of all relational structures, age maps
and tree partition theorems.
-/

namespace AxiomatizedMilliken.Aged.Synchronization
noncomputable section

def Unbounded (A : Set ℕ) : Prop :=
  ∀ B : ℕ, ∃ n ∈ A, B ≤ n

/-- The finite pigeonhole principle on unbounded subsets of ℕ. -/
theorem unbounded_colour (q : ℕ) {A : Set ℕ} (hA : Unbounded A)
    (c : ℕ → Fin (q+1)) :
    ∃ i : Fin (q+1), Unbounded {n | n ∈ A ∧ c n = i} := by
  classical
  by_contra h
  have hb : ∀ i : Fin (q+1), ∃ B : ℕ, ∀ n ∈ A, c n = i → n < B := by
    intro i
    by_contra hn
    apply h
    refine ⟨i,?_⟩
    intro B
    by_contra hB
    apply hn
    refine ⟨B,fun n hnA hci => ?_⟩
    exact lt_of_not_ge (fun hle => hB ⟨n,⟨hnA,hci⟩,hle⟩)
  choose B hB using hb
  obtain ⟨n,hn,hlarge⟩ := hA (Finset.univ.sup B)
  have hle : B (c n) ≤ Finset.univ.sup B :=
    Finset.le_sup (f := B) (Finset.mem_univ (c n))
  exact (not_lt_of_ge (hle.trans hlarge)) (hB (c n) n hn rfl)

structure Reservoir where
  carrier : Set ℕ
  large : Unbounded carrier

def chosenColour (R : Reservoir) {q : ℕ} (c : ℕ → Fin (q+1)) : Fin (q+1) :=
  Classical.choose (unbounded_colour q R.large c)

def cut (R : Reservoir) {q : ℕ} (c : ℕ → Fin (q+1)) : Reservoir where
  carrier := {n | n ∈ R.carrier ∧ c n = chosenColour R c}
  large := Classical.choose_spec (unbounded_colour q R.large c)

theorem cut_subset (R : Reservoir) {q : ℕ} (c : ℕ → Fin (q+1)) :
    (cut R c).carrier ⊆ R.carrier :=
  fun _ hn => hn.1

def stages {q : ℕ} (R : Reservoir) (C : ℕ → ℕ → Fin (q+1)) : ℕ → Reservoir
  | 0 => R
  | k+1 => cut (stages R C k) (C k)

theorem stages_nested {q : ℕ} (R : Reservoir) (C : ℕ → ℕ → Fin (q+1))
    {i j : ℕ} (hij : i ≤ j) :
    (stages R C j).carrier ⊆ (stages R C i).carrier := by
  induction j generalizing i with
  | zero =>
      have he : i = 0 := Nat.eq_zero_of_le_zero hij
      subst i
      exact Set.Subset.rfl
  | succ j ih =>
      by_cases he : i = j+1
      · subst i
        exact Set.Subset.rfl
      · have hle : i ≤ j := by omega
        exact (cut_subset (stages R C j) (C j)).trans (ih hle)

def limitColour {q : ℕ} (R : Reservoir) (C : ℕ → ℕ → Fin (q+1))
    (k : ℕ) : Fin (q+1) :=
  chosenColour (stages R C k) (C k)

theorem agreement_at {q : ℕ} (R : Reservoir) (C : ℕ → ℕ → Fin (q+1))
    {k j n : ℕ} (hkj : k < j) (hn : n ∈ (stages R C j).carrier) :
    C k n = limitColour R C k := by
  have hh := stages_nested R C (Nat.succ_le_of_lt hkj) hn
  change n ∈ (stages R C k).carrier ∧ C k n = limitColour R C k at hh
  exact hh.2

/-- For a countable set of total colour tests, assign limiting colours
which agree simultaneously with the original tests on any chosen
finite family, arbitrarily late in the original reservoir. -/
theorem countable_agreement {X : Type} [Countable X] (q : ℕ)
    (A : Set ℕ) (hA : Unbounded A) (colour : X → ℕ → Fin (q+1)) :
    ∃ κ : X → Fin (q+1),
      ∀ (J : Type) [Finite J] (f : J → X) (B : ℕ),
        ∃ n ∈ A, B ≤ n ∧ ∀ j, colour (f j) n = κ (f j) := by
  classical
  obtain ⟨e,he⟩ := Countable.exists_injective_nat X
  let C : ℕ → ℕ → Fin (q+1) := fun k n =>
    if hk : ∃ x, e x = k then colour (Classical.choose hk) n else 0
  have hC (x : X) (n : ℕ) : C (e x) n = colour x n := by
    unfold C
    let hx : ∃ y, e y = e x := ⟨x,rfl⟩
    rw [dif_pos hx]
    rw [he (Classical.choose_spec hx)]
  let R : Reservoir := ⟨A,hA⟩
  refine ⟨fun x => limitColour R C (e x),?_⟩
  intro J _ f B
  letI : Fintype J := Fintype.ofFinite J
  let k : ℕ := Finset.univ.sup (fun j : J => e (f j) + 1)
  obtain ⟨n,hn,hB⟩ := (stages R C k).large B
  refine ⟨n,stages_nested R C (Nat.zero_le k) hn,hB,?_⟩
  intro j
  have hle : e (f j) + 1 ≤ k :=
    Finset.le_sup (f := fun j : J => e (f j)+1) (Finset.mem_univ j)
  exact (hC (f j) n).symm.trans (agreement_at R C (by omega) hn)

/-- Countable keyed tests with eventual domains. The conclusion is
stronger than the monochromatic-family version: the respective
limiting colours agree simultaneously, even if they are different.
The key type need not be countable; only the test type does.

For the coding application, take X to consist of tuples of infinite
zero rays, key to be their distinguished ray, times to be the coding
times of that ray with the prescribed unary colour, and valid to mean
that the corresponding finite prefix lies in the colouring domain.
-/
theorem keyed_agreement {X Z : Type} [Countable X] (q : ℕ)
    (key : X → Z) (times : Z → Set ℕ) (large : ∀ z, Unbounded (times z))
    (valid : X → ℕ → Prop) (colour : X → ℕ → Fin (q+1))
    (eventuallyValid : ∀ x, ∃ b, ∀ n, b ≤ n → n ∈ times (key x) → valid x n) :
    ∃ κ : X → Fin (q+1),
      ∀ (J : Type) [Finite J] (f : J → X) (z : Z),
        (∀ j, key (f j) = z) → ∀ B : ℕ,
          ∃ n ∈ times z, B ≤ n ∧ ∀ j, valid (f j) n ∧
            colour (f j) n = κ (f j) := by
  classical
  have h (z : Z) := countable_agreement (X := {x : X // key x = z}) q
    (times z) (large z) (fun x n => colour x.val n)
  let κz (z : Z) : {x : X // key x = z} → Fin (q+1) :=
    Classical.choose (h z)
  refine ⟨fun x => κz (key x) ⟨x,rfl⟩,?_⟩
  intro J _ f z hz B
  letI : Fintype J := Fintype.ofFinite J
  choose b hb using eventuallyValid
  let fz : J → {x : X // key x = z} := fun j => ⟨f j,hz j⟩
  let B' := max B (Finset.univ.sup (fun j : J => b (f j)))
  obtain ⟨n,hn,hB',hc⟩ := Classical.choose_spec (h z) J fz B'
  refine ⟨n,hn,(le_max_left _ _).trans hB',?_⟩
  intro j
  have hbj : b (f j) ≤ Finset.univ.sup (fun j : J => b (f j)) :=
    Finset.le_sup (f := fun j : J => b (f j)) (Finset.mem_univ j)
  have hv : valid (f j) n :=
    hb (f j) n (hbj.trans ((le_max_right _ _).trans hB'))
      ((hz j).symm ▸ hn)
  refine ⟨hv,?_⟩
  have hc' : colour (f j) n = κz z ⟨f j,hz j⟩ := hc j
  have htransport (x : X) (y : Z) (hy : key x = y) :
      κz y ⟨x,hy⟩ = κz (key x) ⟨x,rfl⟩ := by
    subst y
    rfl
  exact hc'.trans (htransport (f j) z (hz j))

/-- A colouring originally defined only for valid tests can be
extended arbitrarily off its domain. The resulting agreement theorem
uses only times at which every test is valid. -/
def totalize {X : Type} {q : ℕ} (valid : X → ℕ → Prop)
    (colour : ∀ x n, valid x n → Fin (q+1)) (x : X) (n : ℕ) : Fin (q+1) := by
  classical
  exact if h : valid x n then colour x n h else 0

theorem totalize_of_valid {X : Type} {q : ℕ} (valid : X → ℕ → Prop)
    (colour : ∀ x n, valid x n → Fin (q+1)) (x : X) (n : ℕ) (h : valid x n) :
    totalize valid colour x n = colour x n h := by
  classical
  unfold totalize
  rw [dif_pos h]

end
end AxiomatizedMilliken.Aged.Synchronization
