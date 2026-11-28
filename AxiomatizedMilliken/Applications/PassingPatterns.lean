import AxiomatizedMilliken.Applications.ShapeProfile

/-!
# The column calculus for passing-pattern profiles

A pattern is a set of requirements (label, nonzero letter). This
avoids dependent partial-function domains. Inconsistent requirements
are never realized, so on finite label sets the realizable patterns
are exactly the partial functions used in the manuscript.

The entire profile records which patterns are realized by some old
column, always including the empty pattern. Adding a column is
boring exactly when its nonzero support agrees with an old column,
or is empty. Pullback along a label map takes the image of the set
of requirements. The mandatory successor step copies the parent
columns and adds the same new letter column on both sides.
-/

namespace AxiomatizedMilliken.Applications.PassingPatterns
noncomputable section

variable {α : Type} (zero : α)

abbrev Pattern (K : Type) := Set (K × {a : α // a ≠ zero})
abbrev Column (K : Type) := K → α

/-- Realization tests every nonzero requirement, imposing no
condition on the remaining labels. -/
def Fits {K : Type} (p : Pattern zero K) (c : Column (α := α) K) : Prop :=
  ∀ x ∈ p, c x.1 = x.2.val

def profile {K : Type} (C : Set (Column (α := α) K)) :
    Set (Pattern zero K) :=
  {p | p = ∅ ∨ ∃ c ∈ C, Fits zero p c}

def support {K : Type} (c : Column (α := α) K) : Pattern zero K :=
  {x | c x.1 = x.2.val}

theorem fits_iff_subset_support {K : Type} (p : Pattern zero K)
    (c : Column (α := α) K) :
    Fits zero p c ↔ p ⊆ support zero c := Iff.rfl

theorem support_realized {K : Type} (c : Column (α := α) K) :
    Fits zero (support zero c) c :=
  fun _ h => h

theorem support_eq_empty_iff {K : Type} (c : Column (α := α) K) :
    support zero c = ∅ ↔ ∀ k, c k = zero := by
  constructor
  · intro h k
    by_contra hn
    have hm : (⟨k,⟨c k,hn⟩⟩ : K × {a : α // a ≠ zero}) ∈ support zero c := rfl
    rw [h] at hm
    exact hm
  · intro h
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    rintro ⟨k,a⟩ hk
    exact a.property (hk.symm.trans (h k))

/-- A later column may be a zero-masked replay of an earlier
column; its zero entries impose no requirements. -/
theorem support_subset_iff {K : Type} (c b : Column (α := α) K) :
    support zero c ⊆ support zero b ↔
      ∀ k, c k = zero ∨ c k = b k := by
  classical
  constructor
  · intro h k
    by_cases hk : c k = zero
    · exact Or.inl hk
    · exact Or.inr ((h (show (⟨k,⟨c k,hk⟩⟩ : K × {a : α // a ≠ zero})
        ∈ support zero c from rfl)).symm)
  · intro h
    rintro ⟨k,a⟩ ha
    rcases h k with hz | he
    · exact (a.property (ha.symm.trans hz)).elim
    · exact he.symm.trans ha

theorem profile_mono {K : Type} {C D : Set (Column (α := α) K)}
    (h : C ⊆ D) : profile zero C ⊆ profile zero D := by
  intro p hp
  rcases hp with hp | ⟨c,hc,hfit⟩
  · exact Or.inl hp
  · exact Or.inr ⟨c,h hc,hfit⟩

/-- A nonempty profile pattern always determines a genuine partial
function: two requirements at one label cannot disagree. -/
theorem realized_functional {K : Type} {C : Set (Column (α := α) K)}
    {p : Pattern zero K} (hp : p ∈ profile zero C)
    {k : K} {a b : {a : α // a ≠ zero}} (ha : (k,a) ∈ p) (hb : (k,b) ∈ p) :
    a = b := by
  rcases hp with he | ⟨c,hc,hfit⟩
  · rw [he] at ha
    exact ha.elim
  · apply Subtype.ext
    exact (hfit (k,a) ha).symm.trans (hfit (k,b) hb)

theorem profile_insert {K : Type} (C : Set (Column (α := α) K))
    (c : Column (α := α) K) (p : Pattern zero K) :
    p ∈ profile zero (insert c C) ↔
      p ∈ profile zero C ∨ Fits zero p c := by
  constructor
  · intro hp
    rcases hp with he | ⟨b,hb,hfit⟩
    · exact Or.inl (Or.inl he)
    · rcases hb with he | hb
      · subst b
        exact Or.inr hfit
      · exact Or.inl (Or.inr ⟨b,hb,hfit⟩)
  · rintro (hp | hfit)
    · exact profile_mono zero (fun _ hb => Or.inr hb) hp
    · exact Or.inr ⟨c,Or.inl rfl,hfit⟩

/-- The maximal nonzero requirement of the new column suffices
to test whether *all* its patterns were already realized. -/
theorem insert_eq_iff_support {K : Type} (C : Set (Column (α := α) K))
    (c : Column (α := α) K) :
    profile zero (insert c C) = profile zero C ↔
      support zero c ∈ profile zero C := by
  constructor
  · intro he
    have hnew := (profile_insert zero C c (support zero c)).mpr
      (Or.inr (support_realized zero c))
    rwa [he] at hnew
  · intro hp
    apply Set.Subset.antisymm _ (profile_mono zero (fun _ hb => Or.inr hb))
    intro p hnew
    rcases (profile_insert zero C c p).mp hnew with hold | hfit
    · exact hold
    · have hsub := (fits_iff_subset_support zero p c).mp hfit
      rcases hp with he | ⟨b,hb,hfits⟩
      · left
        apply Set.Subset.antisymm
        · rw [← he]
          exact hsub
        · exact Set.empty_subset _
      · exact Or.inr ⟨b,hb,fun x hx => hfits x (hsub hx)⟩

/-- Exact column characterization in the passing-pattern example. -/
theorem boring_column_iff {K : Type} (C : Set (Column (α := α) K))
    (c : Column (α := α) K) :
    profile zero (insert c C) = profile zero C ↔
      (∀ k, c k = zero) ∨ ∃ b ∈ C, ∀ k, c k = zero ∨ c k = b k := by
  rw [insert_eq_iff_support]
  constructor
  · intro h
    rcases h with he | ⟨b,hb,hfits⟩
    · exact Or.inl ((support_eq_empty_iff zero c).mp he)
    · exact Or.inr ⟨b,hb,(support_subset_iff zero c b).mp
        ((fits_iff_subset_support zero (support zero c) b).mp hfits)⟩
  · rintro (hz | ⟨b,hb,hreplay⟩)
    · exact Or.inl ((support_eq_empty_iff zero c).mpr hz)
    · exact Or.inr ⟨b,hb,(fits_iff_subset_support zero (support zero c) b).mpr
        ((support_subset_iff zero c b).mpr hreplay)⟩

/-- Pullback of a requirement set along a label map. This may
identify labels. Contradictory requirements in the resulting
image cannot be realized, exactly as in the partial-map formula. -/
def pushPattern {K K' : Type} (θ : K' → K) (p : Pattern zero K') :
    Pattern zero K :=
  (fun x : K' × {a : α // a ≠ zero} => (θ x.1,x.2)) '' p

def pullProfile {K K' : Type} (θ : K' → K) (P : Set (Pattern zero K)) :
    Set (Pattern zero K') :=
  {p | pushPattern zero θ p ∈ P}

def pullColumns {K K' : Type} (θ : K' → K)
    (C : Set (Column (α := α) K)) : Set (Column (α := α) K') :=
  (fun c => c ∘ θ) '' C

theorem push_empty_iff {K K' : Type} (θ : K' → K) (p : Pattern zero K') :
    pushPattern zero θ p = ∅ ↔ p = ∅ := by
  constructor
  · intro h
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    intro x hx
    have hm : (θ x.1,x.2) ∈ pushPattern zero θ p := ⟨x,hx,rfl⟩
    rw [h] at hm
    exact hm
  · intro h
    rw [h]
    exact Set.image_empty

theorem fits_pull_iff {K K' : Type} (θ : K' → K)
    (p : Pattern zero K') (c : Column (α := α) K) :
    Fits zero p (c ∘ θ) ↔ Fits zero (pushPattern zero θ p) c := by
  constructor
  · intro h
    rintro _ ⟨x,hx,rfl⟩
    exact h x hx
  · intro h x hx
    exact h (θ x.1,x.2) ⟨x,hx,rfl⟩

/-- P1 for passing patterns, including repeated labels. -/
theorem profile_pullback {K K' : Type} (θ : K' → K)
    (C : Set (Column (α := α) K)) :
    profile zero (pullColumns θ C) = pullProfile zero θ (profile zero C) := by
  ext p
  constructor
  · intro hp
    change pushPattern zero θ p ∈ profile zero C
    rcases hp with he | ⟨b,hb,hfit⟩
    · exact Or.inl ((push_empty_iff zero θ p).mpr he)
    · obtain ⟨c,hc,rfl⟩ := hb
      exact Or.inr ⟨c,hc,(fits_pull_iff zero θ p c).mp hfit⟩
  · intro hp
    change pushPattern zero θ p ∈ profile zero C at hp
    rcases hp with he | ⟨c,hc,hfit⟩
    · exact Or.inl ((push_empty_iff zero θ p).mp he)
    · exact Or.inr ⟨c ∘ θ,⟨c,hc,rfl⟩,(fits_pull_iff zero θ p c).mpr hfit⟩

theorem pullProfile_id {K : Type} (P : Set (Pattern zero K)) :
    pullProfile zero id P = P := by
  ext p
  have he : pushPattern zero id p = p := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  change pushPattern zero id p ∈ P ↔ p ∈ P
  rw [he]

theorem pullProfile_comp {K K' K'' : Type} (θ : K' → K)
    (ψ : K'' → K') (P : Set (Pattern zero K)) :
    pullProfile zero ψ (pullProfile zero θ P) =
      pullProfile zero (θ ∘ ψ) P := by
  ext p
  change pushPattern zero θ (pushPattern zero ψ p) ∈ P ↔
    pushPattern zero (θ ∘ ψ) p ∈ P
  unfold pushPattern
  rw [Set.image_image] <;> rfl

theorem pullProfile_mono {K K' : Type} (θ : K' → K)
    {P Q : Set (Pattern zero K)} (h : P ⊆ Q) :
    pullProfile zero θ P ⊆ pullProfile zero θ Q :=
  fun _ hp => h hp

/-- P3 on the empty label type. Every requirement set is empty. -/
theorem empty_labels (C D : Set (Column (α := α) Empty)) :
    profile zero C = profile zero D := by
  ext p
  have hp : p = ∅ := by
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    rintro ⟨k,a⟩
    exact k.elim
  exact ⟨fun _ => Or.inl hp,fun _ => Or.inl hp⟩

/-- P4: zero completion of a boring active subfamily. The new
column is zero off that subfamily, so a masked replay there
is a masked replay on all labels. -/
theorem zero_completion {K : Type}
    (C : Set (Column (α := α) K)) (c : Column (α := α) K)
    (A : Set K)
    (ha : profile zero (insert (fun x : A => c x.val)
      (pullColumns (fun x : A => x.val) C)) =
      profile zero (pullColumns (fun x : A => x.val) C))
    (hz : ∀ x ∉ A, c x = zero) :
    profile zero (insert c C) = profile zero C := by
  classical
  apply (boring_column_iff zero C c).mpr
  rcases (boring_column_iff zero _ _).mp ha with hzero | ⟨b,hb,hreplay⟩
  · left
    intro x
    by_cases hx : x ∈ A
    · exact hzero ⟨x,hx⟩
    · exact hz x hx
  · obtain ⟨b',hb',rfl⟩ := hb
    right
    refine ⟨b',hb',?_⟩
    intro x
    by_cases hx : x ∈ A
    · exact hreplay ⟨x,hx⟩
    · exact Or.inl (hz x hx)

/-- The mandatory successor column may be added to either of
two equal profiles after pulling back along the parent map.
This is the full-level preservation induction step, independent
of the concrete word-tree implementation. -/
theorem append_preserves {K K' : Type}
    {C D : Set (Column (α := α) K)}
    (he : profile zero C = profile zero D)
    (θ : K' → K) (c : Column (α := α) K') :
    profile zero (insert c (pullColumns θ C)) =
      profile zero (insert c (pullColumns θ D)) := by
  have hp : profile zero (pullColumns θ C) = profile zero (pullColumns θ D) := by
    rw [profile_pullback,profile_pullback,he]
  ext p
  rw [profile_insert,profile_insert,hp]

end
end AxiomatizedMilliken.Applications.PassingPatterns
