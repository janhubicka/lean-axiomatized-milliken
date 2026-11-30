import AxiomatizedMilliken.Aged.FiniteActions

/-!
# Finite-height induction from the relative aged pigeonhole principle

This module isolates the final combinatorial assembly. It assumes
the relative pigeonhole property as an explicit theorem hypothesis,
not as an axiom. The remaining A501 proof will discharge it using
aged dense matrices and coding synchronization.

At stage N decide every prefix whose maximum image height is N.
The finite decisions are made by right composition with maps fixing
through N. The protected tail factorization ensures the decisions
survive the limit. The induction is on the number of source levels.
-/

namespace AxiomatizedMilliken.Aged
open AgedEmbedding
noncomputable section

variable {P : Palette} {K : ModelClass P}
variable (A B : GoodPresentation K)

def RelativeProperty : Prop :=
  ∀ (k q : ℕ) (f : AgedPrefix A B k)
    (χ : AgedPrefix A B (k+1) → Fin (q+1)),
    ∃ (h : AgedEmbedding B B) (c : Fin (q+1)),
      (0 < k → h.FixedThrough f.maxHeight) ∧
      ∀ g : AgedPrefix A B (k+1),
        g.restrict (Nat.le_succ k) = f → χ (g.post h) = c

def FiniteHeightProperty : Prop :=
  ∀ (k q : ℕ) (χ : AgedPrefix A B k → Fin (q+1)),
    ∃ (h : AgedEmbedding B B) (c : Fin (q+1)),
      ∀ g : AgedPrefix A B k, χ (g.post h) = c

variable {A B}
variable {k q : ℕ} (χ : AgedPrefix A B (k+1) → Fin (q+1))

def Decides (H : AgedEmbedding B B) (f : AgedPrefix A B k) : Prop :=
  ∃ c : Fin (q+1), ∀ g : AgedPrefix A B (k+1),
    g.restrict (Nat.le_succ k) = f → χ (g.post H) = c

/-- A decision survives right composition by a map fixing the
image of the relevant prefix. -/
theorem decides_post {H U : AgedEmbedding B B} {f : AgedPrefix A B k}
    (hdec : Decides χ H f) (hfix : f.post U = f) :
    Decides χ (H.comp U) f := by
  obtain ⟨c,hc⟩ := hdec
  refine ⟨c,?_⟩
  intro g hg
  have he : (g.post U).restrict (Nat.le_succ k) = f := by
    rw [AgedPrefix.post_restrict,hg,hfix]
  rw [← AgedPrefix.post_assoc]
  exact hc (g.post U) he

/-- Simultaneous finite decision at a common protected height. -/
theorem decide_finset (hrel : RelativeProperty A B) (hk : 0 < k)
    (N : ℕ) (H : AgedEmbedding B B) (F : Finset (AgedPrefix A B k))
    (hF : ∀ f ∈ F, f.maxHeight = N) :
    ∃ U : AgedEmbedding B B, U.FixedThrough N ∧
      ∀ f ∈ F, Decides χ (H.comp U) f := by
  classical
  induction F using Finset.induction_on generalizing H with
  | empty =>
      exact ⟨identity B,identity_fixed B N,by simp⟩
  | @insert f F hnot ih =>
      have hheight : f.maxHeight = N := hF f (Finset.mem_insert_self _ _)
      have hF' : ∀ g ∈ F, g.maxHeight = N :=
        fun g hg => hF g (Finset.mem_insert_of_mem hg)
      obtain ⟨U,hU,hdec⟩ := ih H hF'
      obtain ⟨V,c,hV,hc⟩ := hrel k q f (fun g => χ (g.post (H.comp U)))
      have hVN : V.FixedThrough N := hheight ▸ hV hk
      refine ⟨U.comp V,fixed_comp hU hVN,?_⟩
      intro g hg
      rcases Finset.mem_insert.mp hg with he | hg
      · subst g
        refine ⟨c,?_⟩
        intro a ha
        have h := hc a ha
        rw [AgedPrefix.post_assoc,comp_assoc] at h
        exact h
      · rw [← comp_assoc]
        exact decides_post χ (hdec g hg)
          (AgedPrefix.post_fixed g V (le_of_eq (hF' g hg)) hVN)

/-- Process all bounded prefixes whose last (maximum) image level
equals the current protected stage. No extension-nonemptiness
assumption is needed to choose a colour for a vacuous fiber. -/
theorem decide_stage (hrel : RelativeProperty A B) (hk : 0 < k)
    (N : ℕ) (H : AgedEmbedding B B) :
    ∃ U : AgedEmbedding B B, U.FixedThrough N ∧
      ∀ f : AgedPrefix A B k, f.maxHeight = N → Decides χ (H.comp U) f := by
  classical
  let S : Set (AgedPrefix A B k) := {f | f.maxHeight = N}
  have hS : S.Finite := AgedPrefix.exactHeight_finite N
  let F := hS.toFinset
  have hmem (f : AgedPrefix A B k) : f ∈ F ↔ f ∈ S :=
    Set.Finite.mem_toFinset hS
  have hF : ∀ f ∈ F, f.maxHeight = N := fun f hf => (hmem f).mp hf
  obtain ⟨U,hU,hdec⟩ := decide_finset χ hrel hk N H F hF
  refine ⟨U,hU,?_⟩
  intro f hf
  exact hdec f ((hmem f).mpr hf)

/-- The finite-stage decisions survive in a single aged map.
This is the exact place where protected tail factorization is used. -/
theorem decide_all (hrel : RelativeProperty A B) (hk : 0 < k) :
    ∃ H : AgedEmbedding B B, ∀ f : AgedPrefix A B k, Decides χ H f := by
  classical
  choose step hstep using (fun N (H : AgedEmbedding B B) => decide_stage χ hrel hk N H)
  let H : ℕ → AgedEmbedding B B := Nat.rec (identity B)
    (fun N prev => prev.comp (step N prev))
  let h : ℕ → AgedEmbedding B B := fun N => step N (H N)
  have hp (N : ℕ) : (h N).FixedThrough N := (hstep N (H N)).1
  have hprod (N : ℕ) : products h 0 N = H N := by
    induction N with
    | zero => rfl
    | succ N ih =>
        change (products h 0 N).comp (h (0+N)) = (H N).comp (h N)
        rw [Nat.zero_add,ih]
  refine ⟨fusionLimit h hp,?_⟩
  intro f
  let N := f.maxHeight
  have hd : Decides χ (H (N+1)) f := (hstep N (H N)).2 f rfl
  obtain ⟨U,hU,he⟩ := fusion_tail h hp (N+1)
  rw [he,hprod]
  exact decides_post χ hd
    (AgedPrefix.post_fixed f U (show f.maxHeight ≤ N+1 from Nat.le_succ N) hU)

/-- The full finite-height induction, conditional only on the
actual relative aged pigeonhole statement on intrinsic prefixes. -/
theorem finiteHeight_of_relative (hrel : RelativeProperty A B) :
    FiniteHeightProperty A B := by
  classical
  intro k
  induction k with
  | zero =>
      intro q χ
      let e := AgedPrefix.empty A B
      refine ⟨identity B,χ e,?_⟩
      intro g
      exact congrArg χ (AgedPrefix.empty_unique _ _)
  | succ k ih =>
      intro q χ
      by_cases hk : k = 0
      · subst k
        let f := AgedPrefix.empty A B
        obtain ⟨H,c,_,hc⟩ := hrel 0 q f χ
        exact ⟨H,c,fun g => hc g (AgedPrefix.empty_unique _ _)⟩
      · obtain ⟨H,hH⟩ := decide_all χ hrel (Nat.pos_of_ne_zero hk)
        let κ : AgedPrefix A B k → Fin (q+1) := fun f => Classical.choose (hH f)
        have hκ (g : AgedPrefix A B (k+1)) :
            χ (g.post H) = κ (g.restrict (Nat.le_succ k)) :=
          Classical.choose_spec (hH (g.restrict (Nat.le_succ k))) g rfl
        obtain ⟨U,c,hU⟩ := ih q κ
        refine ⟨H.comp U,c,?_⟩
        intro g
        rw [← AgedPrefix.post_assoc,hκ,AgedPrefix.post_restrict]
        exact hU _

end
end AxiomatizedMilliken.Aged
