import AxiomatizedMilliken.FiniteCompletion
import Milliken.GeneralTree.Coherence

/-!
# Safety of finite prefixes is intrinsic to their carriers

Use the ordinary finite-approximation API of lean-milliken for
the finite geometry. Boringness of a prefix is exactly safety
of its root and internal skipped intervals. No assumption about
the continuation after its final level is made.

This is the interface needed for the relative one-step theorem,
height induction, and the eventual restriction of the abstract
Ellentuck space.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace SingleTree

variable (S : System 1)

/-- A finite part of an ordinary strong tree has no constraints on
the tail beyond the indicated prefix. -/
def SafePrefix (R : StrongSubtree (T S)) (k : ℕ) : Prop :=
  (0 < k → S.BoringInterval 0 (levelCarrier S R.carrier (R.levels 0))) ∧
    ∀ j : ℕ, j + 1 < k →
      S.BoringInterval (R.levels j + 1)
        (levelCarrier S R.carrier (R.levels (j+1)))

theorem safePrefix_zero (R : StrongSubtree (T S)) : SafePrefix S R 0 := by
  constructor <;> intros <;> omega

theorem safePrefix_mono (R : StrongSubtree (T S)) {j k : ℕ}
    (hjk : j ≤ k) (h : SafePrefix S R k) : SafePrefix S R j :=
  ⟨fun hj => h.1 (hj.trans_le hjk), fun i hi => h.2 i (hi.trans_le hjk)⟩

theorem prefix_frontier_eq (R : StrongSubtree (T S)) (k j : ℕ) (hj : j < k) :
    levelCarrier S (R.initialPart k) (R.levels j) =
      levelCarrier S R.carrier (R.levels j) := by
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx.1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx, j, hj, x.property⟩, rfl⟩

/-- Recover every selected source frontier from a common prefix. -/
theorem prefix_sourceLevel_eq {R Q : StrongSubtree (T S)} {k j : ℕ}
    (he : R.initialPart k = Q.initialPart k) (hj : j < k) :
    R.sourceLevel j = Q.sourceLevel j := by
  have hr : r k R = r k Q := FiniteApprox.ext_carrier he
  have hh := r_coherent_le R Q k hr (j+1) (Nat.succ_le_of_lt hj)
  calc
    R.sourceLevel j = maxLevel (r (j+1) R) := (maxLevel_r_succ R j).symm
    _ = maxLevel (r (j+1) Q) := congrArg maxLevel hh
    _ = Q.sourceLevel j := maxLevel_r_succ Q j

theorem prefix_height_eq {R Q : StrongSubtree (T S)} {k j : ℕ}
    (he : R.initialPart k = Q.initialPart k) (hj : j < k) :
    R.levels j = Q.levels j := by
  obtain ⟨x, hx⟩ := R.sourceLevel_nonempty j
  have hQ : x ∈ Q.sourceLevel j :=
    (congrArg (fun X : Set (T S) => x ∈ X) (prefix_sourceLevel_eq S he hj)).mp hx
  exact hx.2.symm.trans hQ.2

/-- The full level carrier can be compared at a common old height
even when the two strong families have different later levels. -/
theorem prefix_levelCarrier_eq {R Q : StrongSubtree (T S)} {k j : ℕ}
    (he : R.initialPart k = Q.initialPart k) (hj : j < k) :
    levelCarrier S R.carrier (R.levels j) =
      levelCarrier S Q.carrier (R.levels j) := by
  have hl := prefix_height_eq S he hj
  have hf := prefix_sourceLevel_eq S he hj
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hmem : x.val ∈ Q.sourceLevel j :=
      (congrArg (fun X : Set (T S) => x.val ∈ X) hf).mp ⟨hx, x.property⟩
    exact ⟨x, hmem.1, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    have hmem : x.val ∈ R.sourceLevel j :=
      (congrArg (fun X : Set (T S) => x.val ∈ X) hf).mpr
        ⟨hx, x.property.trans hl⟩
    exact ⟨x, hmem.1, rfl⟩

/-- Safety is invariant under equality of the finite carrier. -/
theorem safePrefix_congr {R Q : StrongSubtree (T S)} {k : ℕ}
    (he : R.initialPart k = Q.initialPart k) :
    SafePrefix S R k ↔ SafePrefix S Q k := by
  have aux : ∀ (A B : StrongSubtree (T S)), A.initialPart k = B.initialPart k →
      SafePrefix S A k → SafePrefix S B k := by
    intro A B hAB h
    constructor
    · intro hk
      have hl := prefix_height_eq S hAB hk
      have hh := h.1 hk
      rw [prefix_levelCarrier_eq S hAB hk] at hh
      exact (show ∀ l : ℕ, A.levels 0 = l →
        S.BoringInterval 0 (levelCarrier S B.carrier (A.levels 0)) →
        S.BoringInterval 0 (levelCarrier S B.carrier l) from by
          intro l he hh
          subst l
          exact hh) _ hl hh
    · intro j hj
      have hj' : j < k := by omega
      have hl := prefix_height_eq S hAB hj'
      have hl' := prefix_height_eq S hAB hj
      have hh := h.2 j hj
      rw [prefix_levelCarrier_eq S hAB hj] at hh
      have aux' : ∀ m n : ℕ, A.levels j = m → A.levels (j+1) = n →
          S.BoringInterval (A.levels j + 1) (levelCarrier S B.carrier (A.levels (j+1))) →
          S.BoringInterval (m+1) (levelCarrier S B.carrier n) := by
        intro m n hm hn h
        subst m
        subst n
        exact h
      exact aux' _ _ hl hl' hh
  exact ⟨aux R Q he, aux Q R he.symm⟩

theorem safePrefix_of_safe (R : S.SafeStrong) (k : ℕ) :
    SafePrefix S (R.strong 0) k := by
  constructor
  · intro _
    have h := R.root_boring
    change S.BoringInterval 0 (S.selectedNodes R.strong (R.levels 0)) at h
    have he : S.selectedNodes R.strong (R.levels 0) =
        levelCarrier S (R.strong 0).carrier (R.levels 0) := by
      ext z
      rcases z with ⟨i,x⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      constructor
      · intro hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, he⟩
        exact (eq_of_heq (Sigma.mk.inj he).2 : y = x) ▸ hy
    rw [he] at h
    simpa only [R.synchronized 0] using h
  · intro j hj
    have h := R.gaps_boring j
    have he : S.selectedNodes R.strong (R.levels (j+1)) =
        levelCarrier S (R.strong 0).carrier (R.levels (j+1)) := by
      ext z
      rcases z with ⟨i,x⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      constructor
      · intro hx
        exact ⟨x, hx, rfl⟩
      · rintro ⟨y, hy, he⟩
        exact (eq_of_heq (Sigma.mk.inj he).2 : y = x) ▸ hy
    rw [he] at h
    simpa only [R.synchronized 0] using h

/-- Safety of the intrinsic finite approximation of an ordinary
strong tree is characterized by the actual finite root and gaps. -/
theorem finiteBoring_iff_prefix (R : StrongSubtree (T S)) (k : ℕ) :
    FiniteBoring S ((r k R).toIntrinsic) ↔ SafePrefix S R k := by
  constructor
  · intro h
    let a : FiniteBoringApprox S k := ⟨(r k R).toIntrinsic, h⟩
    obtain ⟨Q, hQ⟩ := exists_safe_realization S a
    have he : (Q.strong 0).initialPart k = R.initialPart k := hQ
    exact (safePrefix_congr S he).mp (safePrefix_of_safe S Q k)
  · intro h
    let W := intrinsicWitnessOfStrong R k
    refine ⟨W, rfl, ?_, ?_⟩
    · intro hk
      change S.BoringInterval 0 (levelCarrier S (R.initialPart k) (R.levels 0))
      rw [prefix_frontier_eq S R k 0 hk]
      exact h.1 hk
    · intro j hj
      change S.BoringInterval (R.levels j + 1)
        (levelCarrier S (R.initialPart k) (R.levels (j+1)))
      rw [prefix_frontier_eq S R k (j+1) hj]
      exact h.2 j hj

/-- Extending a positive stem by one selected level adds exactly
one whole-frontier boringness test. -/
theorem safePrefix_succ_iff (R : StrongSubtree (T S)) {k : ℕ} (hk : 0 < k) :
    SafePrefix S R (k+1) ↔
      SafePrefix S R k ∧ S.BoringInterval (R.levels (k-1)+1)
        (levelCarrier S R.carrier (R.levels k)) := by
  constructor
  · intro h
    refine ⟨safePrefix_mono S R (Nat.le_succ k) h, ?_⟩
    have he : k-1+1 = k := by omega
    have hh := h.2 (k-1) (by omega)
    rw [he] at hh
    exact hh
  · rintro ⟨h, hgap⟩
    refine ⟨fun _ => h.1 hk, ?_⟩
    intro j hj
    by_cases hlt : j+1 < k
    · exact h.2 j hlt
    · have he : j = k-1 := by omega
      subst j
      have he' : k-1+1 = k := by omega
      rw [he']
      exact hgap

/-- A coloured safe extension of the finite prefix of a safe family
is identified by the carrier, not by a chosen infinite witness. -/
def fromPrefix (R : StrongSubtree (T S)) (k : ℕ) (h : SafePrefix S R k) :
    FiniteBoringApprox S k :=
  ⟨(r k R).toIntrinsic, (finiteBoring_iff_prefix S R k).mpr h⟩

@[simp] theorem fromPrefix_carrier (R : StrongSubtree (T S)) (k : ℕ)
    (h : SafePrefix S R k) :
    (fromPrefix S R k h).val.carrier = R.initialPart k := rfl

theorem finiteBoringApprox_ext {k : ℕ} {a b : FiniteBoringApprox S k}
    (he : a.val.carrier = b.val.carrier) : a = b :=
  Subtype.ext (IntrinsicFiniteApprox.ext_carrier he)

end SingleTree
end
end AxiomatizedMilliken
