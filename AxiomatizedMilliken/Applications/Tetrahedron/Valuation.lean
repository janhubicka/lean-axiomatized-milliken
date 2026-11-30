import AxiomatizedMilliken.Applications.PassingRamsey

/-!
# Guarded valuation matrices

The elementary interpretation lemmas for the new tetrahedron-free
application. Work on literal finite triangular matrices, with a
totalized bit accessor. The ordered edge predicates take the
level of the earliest vertex: the guard does not inspect its
matrix. The padding proof is an induced equivalence on all
increasing triples, not merely positive preservation.

The stronger monomorphic almost-tetrahedron interpretation is
included as a separate endpoint. No Ramsey theorem for that
stronger class is asserted.
-/
namespace AxiomatizedMilliken.Applications.Tetrahedron
noncomputable section

abbrev Matrix (n : ℕ) := (j : Fin n) → Fin j.val → Bool
abbrev Bits := ℕ → ℕ → ℕ → Bool
abbrev Vertex := Sigma Matrix

def bit {n : ℕ} (P : Matrix n) (j a : ℕ) : Bool :=
  if hj : j < n then
    if ha : a < j then P ⟨j,hj⟩ ⟨a,ha⟩ else false
  else false

theorem finite_level (n : ℕ) : Finite (Matrix n) := inferInstance

/-- Only triples at strictly increasing levels can be edges. -/
def Edge (i : ℕ) {j k : ℕ} (Q : Matrix j) (R : Matrix k) : Prop :=
  i < j ∧ j < k ∧ bit R j i = true ∧
  ¬ ∃ a < i, bit Q i a = true ∧ bit R i a = true ∧ bit R j a = true

def TetraFree (H : Bits) : Prop :=
  ∀ a i j k : ℕ, a < i → i < j → j < k →
    ¬ (H a i j = true ∧ H a i k = true ∧ H a j k = true ∧ H i j k = true)

theorem edge_tetrahedron_free (a : ℕ) {i j k : ℕ}
    (P : Matrix i) (Q : Matrix j) (R : Matrix k) :
    ¬ (Edge a P Q ∧ Edge a P R ∧ Edge a Q R ∧ Edge i Q R) := by
  rintro ⟨h₁,h₂,h₃,h₄⟩
  exact h₄.2.2.2 ⟨a,h₁.1,h₁.2.2.1,h₂.2.2.1,h₃.2.2.1⟩

/-- The extra guard for the stronger three-edge omission. -/
def TwoOfThree (x y z : Bool) : Prop :=
  (x = true ∧ y = true) ∨ (x = true ∧ z = true) ∨ (y = true ∧ z = true)

def ThreeOfFour (p q r s : Prop) : Prop :=
  (p ∧ q ∧ r) ∨ (p ∧ q ∧ s) ∨ (p ∧ r ∧ s) ∨ (q ∧ r ∧ s)

def MonoFree (H : Bits) : Prop :=
  ∀ a i j k : ℕ, a < i → i < j → j < k →
    ¬ ThreeOfFour (H a i j = true) (H a i k = true)
      (H a j k = true) (H i j k = true)

def MonoEdge (i : ℕ) {j k : ℕ} (Q : Matrix j) (R : Matrix k) : Prop :=
  i < j ∧ j < k ∧ bit R j i = true ∧
    (¬ ∃ a < i, TwoOfThree (bit Q i a) (bit R i a) (bit R j a)) ∧
    (¬ ∃ b, i < b ∧ b < j ∧ bit Q b i = true ∧ bit R b i = true)

theorem edge_mono_free (a : ℕ) {i j k : ℕ}
    (P : Matrix i) (Q : Matrix j) (R : Matrix k) :
    ¬ ThreeOfFour (MonoEdge a P Q) (MonoEdge a P R)
      (MonoEdge a Q R) (MonoEdge i Q R) := by
  intro h
  rcases h with h | h | h | h
  · rcases h with ⟨h₁,h₂,h₃⟩
    exact h₃.2.2.2.2 ⟨i,h₁.1,h₁.2.1,h₁.2.2.1,h₂.2.2.1⟩
  · rcases h with ⟨h₁,h₂,h₄⟩
    exact h₄.2.2.2.1 ⟨a,h₁.1,Or.inl ⟨h₁.2.2.1,h₂.2.2.1⟩⟩
  · rcases h with ⟨h₁,h₃,h₄⟩
    exact h₄.2.2.2.1 ⟨a,h₁.1,Or.inr (Or.inl ⟨h₁.2.2.1,h₃.2.2.1⟩)⟩
  · rcases h with ⟨h₂,h₃,h₄⟩
    exact h₄.2.2.2.1 ⟨a,h₂.1,Or.inr (Or.inr ⟨h₂.2.2.1,h₃.2.2.1⟩)⟩

/-- Nonzero rows are odd; each bit is duplicated in consecutive
columns, and the final even column is zero. -/
def padded (H : Bits) (x : ℕ) : Matrix (2*x+1) :=
  fun j a => if j.val % 2 = 1 ∧ a.val / 2 < j.val / 2
    then H (a.val / 2) (j.val / 2) x else false

theorem padded_bit (H : Bits) {x b a : ℕ}
    (hb : b < 2*x+1) (ha : a < b) :
    bit (padded H x) b a =
      if b % 2 = 1 ∧ a / 2 < b / 2
      then H (a / 2) (b / 2) x else false := by
  simp [bit,padded,hb,ha]

theorem padded_coding_bit (H : Bits) {x y a : ℕ}
    (hy : y < x) (ha : a < 2*y+1) :
    bit (padded H x) (2*y+1) a =
      if a/2 < y then H (a/2) y x else false := by
  rw [padded_bit H (show 2*y+1 < 2*x+1 by omega) ha]
  have ho : (2*y+1)%2 = 1 := by omega
  have hd : (2*y+1)/2 = y := by omega
  simp [ho,hd]

theorem padded_pass (H : Bits) {i j k : ℕ}
    (hij : i < j) (hjk : j < k) :
    bit (padded H k) (2*j+1) (2*i+1) = H i j k := by
  rw [padded_coding_bit H hjk (show 2*i+1 < 2*j+1 by omega)]
  have hd : (2*i+1)/2 = i := by omega
  rw [hd,if_pos hij]

theorem padded_even_row (H : Bits) {x b a : ℕ}
    (hb : b < 2*x+1) (ha : a < b) (he : b%2 = 0) :
    bit (padded H x) b a = false := by
  rw [padded_bit H hb ha]
  simp [he]

theorem padded_duplicate (H : Bits) {x y z : ℕ}
    (hzy : z < y) (hyx : y < x) :
    bit (padded H x) (2*y+1) (2*z) =
      bit (padded H x) (2*y+1) (2*z+1) := by
  rw [padded_coding_bit H hyx (show 2*z < 2*y+1 by omega),
    padded_coding_bit H hyx (show 2*z+1 < 2*y+1 by omega)]
  have h₀ : (2*z)/2 = z := by omega
  have h₁ : (2*z+1)/2 = z := by omega
  rw [h₀,h₁]

theorem padded_final_zero (H : Bits) {x y : ℕ} (hy : y < x) :
    bit (padded H x) (2*y+1) (2*y) = false := by
  rw [padded_coding_bit H hy (show 2*y < 2*y+1 by omega)]
  have hd : (2*y)/2 = y := by omega
  simp [hd]

def paddedVertex (H : Bits) (x : ℕ) : Vertex := ⟨2*x+1,padded H x⟩

theorem paddedVertex_injective (H : Bits) :
    Function.Injective (paddedVertex H) := by
  intro x y h
  have he := congrArg Sigma.fst h
  change 2*x+1 = 2*y+1 at he
  omega

/-- The guard blocks no intended positive edge; a failed guard
would exhibit precisely the forbidden four-set in H. -/
theorem padded_edge_iff (H : Bits) (hH : TetraFree H)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    Edge (2*i+1) (padded H j) (padded H k) ↔ H i j k = true := by
  constructor
  · intro h
    exact (padded_pass H hij hjk).symm.trans h.2.2.1
  · intro h
    refine ⟨by omega,by omega,(padded_pass H hij hjk).trans h,?_⟩
    rintro ⟨a,ha,h₁,h₂,h₃⟩
    rw [padded_coding_bit H hij ha] at h₁
    rw [padded_coding_bit H (hij.trans hjk) ha] at h₂
    rw [padded_coding_bit H hjk (show a < 2*j+1 by omega)] at h₃
    by_cases ht : a/2 < i
    · simp only [if_pos ht] at h₁ h₂
      simp only [if_pos (ht.trans hij)] at h₃
      exact hH (a/2) i j k ht hij hjk ⟨h₁,h₂,h₃,h⟩
    · simp [ht] at h₁

theorem padded_mono_edge_iff (H : Bits) (hH : MonoFree H)
    {i j k : ℕ} (hij : i < j) (hjk : j < k) :
    MonoEdge (2*i+1) (padded H j) (padded H k) ↔ H i j k = true := by
  constructor
  · intro h
    exact (padded_pass H hij hjk).symm.trans h.2.2.1
  · intro h
    refine ⟨by omega,by omega,(padded_pass H hij hjk).trans h,?_,?_⟩
    · rintro ⟨a,ha,hw⟩
      rw [padded_coding_bit H hij ha,
        padded_coding_bit H (hij.trans hjk) ha,
        padded_coding_bit H hjk (show a < 2*j+1 by omega)] at hw
      by_cases ht : a/2 < i
      · simp only [if_pos ht,if_pos (ht.trans hij)] at hw
        rcases hw with hw | hw | hw
        · exact hH (a/2) i j k ht hij hjk (Or.inr (Or.inl ⟨hw.1,hw.2,h⟩))
        · exact hH (a/2) i j k ht hij hjk (Or.inr (Or.inr (Or.inl ⟨hw.1,hw.2,h⟩)))
        · exact hH (a/2) i j k ht hij hjk (Or.inr (Or.inr (Or.inr ⟨hw.1,hw.2,h⟩)))
      · simp [TwoOfThree,ht] at hw
    · rintro ⟨b,hb₁,hb₂,h₁,h₂⟩
      rw [padded_bit H hb₂ hb₁] at h₁
      rw [padded_bit H (show b < 2*k+1 by omega) hb₁] at h₂
      have hd : (2*i+1)/2 = i := by omega
      rw [hd] at h₁ h₂
      by_cases ht : b%2 = 1 ∧ i < b/2
      · simp only [if_pos ht] at h₁ h₂
        have hmid : b/2 < j := by
          have ho := ht.1
          omega
        exact hH i (b/2) j k ht.2 hmid hjk (Or.inl ⟨h₁,h₂,h⟩)
      · simp [ht] at h₁

/-- The already checked full positive passing-pattern profile
preserves the guard tests, including repeated labels. This
permits reuse of the existing word-tree certificate with a
slightly larger (all nonempty supports) envelope bound. -/
theorem common_ones_of_profile {K J : Type} [Nonempty J]
    {C D : Set (K → Bool)}
    (he : PassingPatterns.profile false C = PassingPatterns.profile false D)
    (l : J → K) :
    (∃ c ∈ C, ∀ j, c (l j) = true) ↔
      (∃ c ∈ D, ∀ j, c (l j) = true) := by
  classical
  let p : PassingPatterns.Pattern false K :=
    Set.range (fun j : J => (l j, (⟨true,by decide⟩ : {a : Bool // a ≠ false})))
  have hp : p ≠ ∅ := by
    intro h
    obtain ⟨j⟩ := ‹Nonempty J›
    have hm : (l j, (⟨true,by decide⟩ : {a : Bool // a ≠ false})) ∈ p :=
      ⟨j,rfl⟩
    rw [h] at hm
    exact hm
  have hiff (X : Set (K → Bool)) :
      p ∈ PassingPatterns.profile false X ↔
        ∃ c ∈ X, ∀ j, c (l j) = true := by
    constructor
    · rintro (hz | ⟨c,hc,hfit⟩)
      · exact (hp hz).elim
      · refine ⟨c,hc,?_⟩
        intro j
        exact hfit (l j,⟨true,by decide⟩) ⟨j,rfl⟩
    · rintro ⟨c,hc,hfit⟩
      right
      refine ⟨c,hc,?_⟩
      rintro _ ⟨j,rfl⟩
      exact hfit j
  rw [← hiff C,← hiff D,he]

end
end AxiomatizedMilliken.Applications.Tetrahedron
