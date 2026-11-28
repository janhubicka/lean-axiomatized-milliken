import AxiomatizedMilliken.EndpointLift

/-!
# Count profiles for hereditary boring systems

This is the converse direction of the manuscript's profile
representation lemma. For each labelled subfamily count the earlier
interesting steps, ordered by reverse coordinatewise numerical order.
Labels may repeat endpoints, and the pullback operation is precomposition
of a family and image of a label subset.

We use tagged nodes for a family, so the sort of each label is its
coordinate tag. Ancestors preserve that tag. The proofs do not need
finiteness of the label type: the paper's finite label sets are a special
case and give finitely many coordinates. The counts themselves are finite.

This application is staged separately from the 43-obligation core.
-/

namespace AxiomatizedMilliken.Applications.ProfileCount
open Milliken Milliken.GeneralTree
noncomputable section

variable {d : ℕ} (S : System d)

def BadAt {h : ℕ} (X : Set (S.forest.Node h)) (t : ℕ) : Prop :=
  ∃ ht : t < h,
    ¬ S.BoringStep t (S.forest.ancestor (Nat.succ_le_of_lt ht) '' X)

def badSteps {h : ℕ} (X : Set (S.forest.Node h)) : Finset ℕ := by
  classical
  exact (Finset.range h).filter (BadAt S X)

theorem mem_badSteps {h : ℕ} (X : Set (S.forest.Node h)) (t : ℕ) :
    t ∈ badSteps S X ↔ BadAt S X t := by
  classical
  unfold badSteps
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact And.right
  · intro hb
    obtain ⟨ht,hb'⟩ := hb
    exact ⟨ht,⟨ht,hb'⟩⟩

/-- Truncation keeps exactly the old interesting steps below the
truncation level. This is independent of the choice of labels. -/
theorem badSteps_trunc {n h : ℕ} (hn : n ≤ h)
    (X : Set (S.forest.Node h)) :
    badSteps S (S.forest.ancestor hn '' X) =
      (badSteps S X).filter (fun t => t < n) := by
  classical
  ext t
  simp only [Finset.mem_filter, mem_badSteps]
  constructor
  · rintro ⟨ht,hbad⟩
    refine ⟨⟨ht.trans_le hn,?_⟩,ht⟩
    have he := S.forest.ancestor_image_comp (Nat.succ_le_of_lt ht) hn X
    exact fun hb => hbad ((congrArg (S.BoringStep t) he).mpr hb)
  · rintro ⟨⟨ht,hbad⟩,htn⟩
    refine ⟨htn,?_⟩
    have he := S.forest.ancestor_image_comp (Nat.succ_le_of_lt htn) hn X
    exact fun hb => hbad ((congrArg (S.BoringStep t) he).mp hb)

def count {h : ℕ} (X : Set (S.forest.Node h)) : ℕ :=
  (badSteps S X).card

theorem badSteps_trunc_subset {n h : ℕ} (hn : n ≤ h)
    (X : Set (S.forest.Node h)) :
    badSteps S (S.forest.ancestor hn '' X) ⊆ badSteps S X := by
  rw [badSteps_trunc S hn X]
  exact Finset.filter_subset _ _

theorem count_mono {n h : ℕ} (hn : n ≤ h)
    (X : Set (S.forest.Node h)) :
    count S (S.forest.ancestor hn '' X) ≤ count S X :=
  Finset.card_le_card (badSteps_trunc_subset S hn X)

/-- Equality of counts is exactly boringness of the intervening
interval, rather than equality only on a chosen finite list of tests. -/
theorem count_eq_iff_interval {n h : ℕ} (hn : n ≤ h)
    (X : Set (S.forest.Node h)) :
    count S (S.forest.ancestor hn '' X) = count S X ↔
      S.BoringInterval n X := by
  classical
  constructor
  · intro hc t ht hnt
    have he := Finset.eq_of_subset_of_card_le
      (badSteps_trunc_subset S hn X) (le_of_eq hc.symm)
    by_contra hb
    have hnew : t ∈ badSteps S X := (mem_badSteps S X t).mpr ⟨ht,hb⟩
    have hold : t ∈ badSteps S (S.forest.ancestor hn '' X) := by
      rw [he]
      exact hnew
    obtain ⟨htn,_⟩ := (mem_badSteps S _ t).mp hold
    omega
  · intro hb
    apply congrArg Finset.card
    rw [badSteps_trunc S hn X]
    apply Finset.Subset.antisymm
    · exact Finset.filter_subset _ _
    · intro t ht
      apply Finset.mem_filter.mpr
      refine ⟨ht,?_⟩
      obtain ⟨hth,hbad⟩ := (mem_badSteps S X t).mp ht
      by_contra htn
      exact hbad (hb t hth (Nat.le_of_not_gt htn))

/-- Profile coordinates are indexed by all label subsets. A finite
label type gives the finite-dimensional vector of the manuscript. -/
def profile {L : Type*} {h : ℕ} (F : L → S.forest.Node h) :
    Set L → ℕ :=
  fun A => count S (F '' A)

def truncate {L : Type*} {n h : ℕ} (hn : n ≤ h)
    (F : L → S.forest.Node h) : L → S.forest.Node n :=
  fun l => S.forest.ancestor hn (F l)

theorem truncate_image {L : Type*} {n h : ℕ} (hn : n ≤ h)
    (F : L → S.forest.Node h) (A : Set L) :
    truncate S hn F '' A = S.forest.ancestor hn '' (F '' A) := by
  rw [Set.image_image] <;> rfl

/-- P1, for arbitrary label maps (in particular sort-preserving maps
with repetitions). -/
theorem profile_pullback {L L' : Type*} {h : ℕ}
    (F : L → S.forest.Node h) (θ : L' → L) (A : Set L') :
    profile S (F ∘ θ) A = profile S F (θ '' A) := by
  unfold profile
  rw [Set.image_image] <;> rfl

/-- P2 in the numerical coordinates: the profile order is reverse
coordinatewise order. -/
theorem profile_mono {L : Type*} {n h : ℕ} (hn : n ≤ h)
    (F : L → S.forest.Node h) (A : Set L) :
    profile S (truncate S hn F) A ≤ profile S F A := by
  unfold profile
  rw [truncate_image S hn F A]
  exact count_mono S hn _

/-- P3, in fact the empty-subfamily coordinate is always zero. -/
theorem profile_empty {L : Type*} {h : ℕ} (F : L → S.forest.Node h) :
    profile S F ∅ = 0 := by
  classical
  have he : badSteps S (∅ : Set (S.forest.Node h)) = ∅ := by
    ext t
    constructor
    · intro ht
      obtain ⟨hth,hbad⟩ := (mem_badSteps S _ t).mp ht
      rw [Set.image_empty] at hbad
      exact (hbad ((S.rule t).boring_empty (S.ignored t))).elim
    · intro ht
      simp at ht
  unfold profile count
  rw [Set.image_empty,he,Finset.card_empty]

/-- Equality of the whole count profile and joint boringness agree.
The forward implication uses the coordinate indexed by all labels;
the reverse implication uses heredity for every smaller subfamily. -/
theorem profile_eq_iff_interval {L : Type*} {n h : ℕ}
    (hn : n ≤ h) (F : L → S.forest.Node h) :
    profile S (truncate S hn F) = profile S F ↔
      S.BoringInterval n (F '' Set.univ) := by
  constructor
  · intro he
    have hc := congrFun he (Set.univ : Set L)
    change count S (truncate S hn F '' Set.univ) =
      count S (F '' Set.univ) at hc
    rw [truncate_image S hn] at hc
    exact (count_eq_iff_interval S hn _).mp hc
  · intro hb
    funext A
    change count S (truncate S hn F '' A) = count S (F '' A)
    rw [truncate_image S hn]
    apply (count_eq_iff_interval S hn _).mpr
    apply S.interval_mono _ hb
    exact Set.image_mono (Set.subset_univ A)

/-- An arbitrary chosen subfamily can be represented by its subtype
of labels, with the same set of tagged endpoints. -/
theorem subtype_image_univ {L : Type*} {h : ℕ}
    (F : L → S.forest.Node h) (A : Set L) :
    (fun l : A => F l.val) '' Set.univ = F '' A := by
  ext y
  constructor
  · rintro ⟨l,_,rfl⟩
    exact ⟨l.val,l.property,rfl⟩
  · rintro ⟨l,hl,rfl⟩
    exact ⟨⟨l,hl⟩,Set.mem_univ _,rfl⟩

theorem interval_succ_iff {n : ℕ} (X : Set (S.forest.Node (n+1))) :
    S.BoringInterval n X ↔ S.BoringStep n X := by
  have he : S.forest.ancestor (le_refl (n+1)) '' X = X := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      rwa [S.forest.ancestor_eq_self]
    · intro hx
      exact ⟨x,hx,S.forest.ancestor_eq_self x⟩
  constructor
  · intro hb
    have h := hb n (Nat.lt_succ_self n) le_rfl
    rw [he] at h
    exact h
  · intro hb t ht hn
    have htn : t = n := by omega
    subst t
    rw [he]
    exact hb

/-- P4: equality on the active subfamily suffices when all other
labels use ignored endpoints (in particular zero children). -/
theorem profile_zero_completion {L : Type*} {n : ℕ}
    (F : L → S.forest.Node (n+1)) (A : Set L)
    (hA : profile S (truncate S (Nat.le_succ n) (fun l : A => F l.val)) =
      profile S (fun l : A => F l.val))
    (hz : ∀ l ∉ A, F l ∈ S.ignored n) :
    profile S (truncate S (Nat.le_succ n) F) = profile S F := by
  have hb := (profile_eq_iff_interval S (Nat.le_succ n) _).mp hA
  rw [subtype_image_univ S F A] at hb
  have hbA := (interval_succ_iff S _).mp hb
  have hZ : F '' Aᶜ ⊆ S.ignored n := by
    rintro _ ⟨l,hl,rfl⟩
    exact hz l hl
  have hfull := (S.rule n).boring_union_ignored hbA hZ
  have he : F '' A ∪ F '' Aᶜ = F '' Set.univ := by
    rw [← Set.image_union,Set.union_compl_self]
  apply (profile_eq_iff_interval S (Nat.le_succ n) F).mpr
  apply (interval_succ_iff S _).mpr
  exact (congrArg (S.BoringStep n) he).mp hfull

end
end AxiomatizedMilliken.Applications.ProfileCount
