import AxiomatizedMilliken.Aged.ImmediateSuccessor
import AxiomatizedMilliken.Applications.ProfileRepresentation
import AxiomatizedMilliken.Applications.WordTree
import AxiomatizedMilliken.ZeroPath
import AxiomatizedMilliken.ConeSystem

/-!
# The actual age certificate on the word tree

The ambient model is on ℕ and all its finite prefixes belong to
the hereditary free-amalgamation class. Left-density is not needed
for this module: it enters later at the coding-node synchronization.
The profile is the set of canonical labelled tests whose glue with
the actual finite base belongs to the class.

P4 uses the direct free-amalgamation proof. The profile interval
theorem then applies verbatim, including the cone and joint-frontier
interpretation, with no new partition theorem.
-/

namespace AxiomatizedMilliken.Aged
open Model
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.Applications
open AxiomatizedMilliken.Applications.WordProfiles
noncomputable section

variable {P : Palette} (K : ModelClass P)

namespace Model

def prefixEmbedding (B : Model P ℕ) {n h : ℕ} (hn : n ≤ h) :
    Emb (B.initialModel n) (B.initialModel h) where
  toFun := Fin.castLE hn
  injective := by
    intro x y he
    exact Fin.ext (congrArg (fun z : Fin h => z.val) he)
  map_unary _ := rfl
  map_rel _ _ := rfl

end Model

structure GoodPresentation (K : ModelClass P) where
  model : Model P ℕ
  good : ∀ n, K (model.initialModel n)

namespace GoodPresentation

variable {K} (B : GoodPresentation K)

abbrev Tree := WordProfiles.tree P.zero

def words {L : Type} {σ : L → Fin 1} {n : ℕ}
    (f : SortedFamily (forest P.zero) σ n) :
    L → Fin n → P.Binary :=
  fun l => (tower P.zero).decode (f l)

theorem words_truncate {L : Type} {σ : L → Fin 1} {n h : ℕ}
    (hn : n ≤ h) (f : SortedFamily (forest P.zero) σ h) :
    words (truncateFamily (forest P.zero) hn f) =
      fun l i => words f l (Fin.castLE hn i) := by
  funext l i
  exact congrFun ((tower P.zero).decode_ancestor hn (f l)) i

theorem words_truncate_succ {L : Type} {σ : L → Fin 1} {n : ℕ}
    (f : SortedFamily (forest P.zero) σ (n+1)) :
    words (truncateFamily (forest P.zero) (Nat.le_succ n) f) =
      fun l => Fin.init (words f l) :=
  words_truncate (Nat.le_succ n) f

def profile {L : Type} {σ : L → Fin 1} {n : ℕ}
    (f : SortedFamily (forest P.zero) σ n) : Set (Test P L) :=
  age K (B.model.initialModel n) (words f)

theorem profile_natural {L L' : Type} {σ : L → Fin 1} {n : ℕ}
    (f : SortedFamily (forest P.zero) σ n) (θ : L' → L) :
    B.profile (σ := σ ∘ θ) (fun l => f (θ l)) =
      pullAge θ (B.profile f) :=
  age_natural K (B.model.initialModel n) (words f) θ

theorem profile_mono (hh : Hereditary K) {L : Type} {σ : L → Fin 1}
    {n h : ℕ} (hn : n ≤ h) (f : SortedFamily (forest P.zero) σ h) :
    B.profile f ⊆ B.profile (truncateFamily (forest P.zero) hn f) := by
  unfold profile
  rw [words_truncate]
  exact age_subset_of_base_embedding K hh (B.model.prefixEmbedding hn)
    _ _ (fun _ _ => rfl)

theorem profile_empty_constant (hh : Hereditary K)
    (σ : Empty → Fin 1) (n : ℕ) :
    B.profile (σ := σ) (n := n) (fun l => l.elim) =
      B.profile (σ := σ) (n := 0) (fun l => l.elim) :=
  age_empty_constant K hh _ _ (B.good n) (B.good 0) _ _

theorem profile_zero_complete (hh : Hereditary K) (hf : FreeClosed K)
    {L : Type} {σ : L → Fin 1} {n : ℕ}
    (f : SortedFamily (forest P.zero) σ (n+1)) (H : Set L)
    (ha : B.profile (σ := σ ∘ (fun l : H => l.val)) (fun l : H => f l.val) =
      B.profile (truncateFamily (forest P.zero) (Nat.le_succ n)
        (σ := σ ∘ (fun l : H => l.val)) (fun l : H => f l.val)))
    (hz : ∀ l ∉ H,
      tagFamily (forest P.zero) f l ∈ (template P.zero).ignored n) :
    B.profile f = B.profile (truncateFamily (forest P.zero) (Nat.le_succ n) f) := by
  unfold profile at ha ⊢
  rw [words_truncate_succ] at ha ⊢
  have hactive : age K (B.model.initialModel (n+1)) (fun l : H => words f l.val) =
      age K (B.model.initialModel (n+1)).old (fun l : H => Fin.init (words f l.val)) :=
    ha
  exact age_zero_completion K hh hf (B.model.initialModel (n+1)) (words f) H
    hactive (fun l hl => ignored_last_zero P.zero (tagFamily (forest P.zero) f l) (hz l hl))

/-- No hypothetical profile axioms remain: this is the literal
labelled age of the actual finite-prefix model. -/
def certificate (hh : Hereditary K) (hf : FreeClosed K) :
    Certificate (forest P.zero) (template P.zero).ignored where
  Value := fun {L} _ => Set (Test P L)
  order := fun _ => inferInstance
  value := by
    intro L _ σ n f
    exact B.profile f
  pull := fun _ θ U => pullAge θ U
  pull_id := by
    intro L σ U
    exact pullAge_id U
  pull_comp := by
    intro L L' L'' σ θ ψ U
    exact pullAge_comp θ ψ U
  pull_mono := by
    intro L L' σ θ
    exact pullAge_mono θ
  natural := by
    intro L L' _ _ σ θ n f
    exact B.profile_natural f θ
  monotone := by
    intro L _ σ n h hn f
    exact B.profile_mono hh hn f
  empty_constant := by
    intro σ n
    exact B.profile_empty_constant hh σ n
  zero_complete := by
    intro L _ σ n f H ha hz
    exact B.profile_zero_complete hh hf f H ha hz

abbrev ageSystem (hh : Hereditary K) (hf : FreeClosed K) :=
  Certificate.toSystem (template P.zero) (B.certificate hh hf)

/-- The exact joint-interval equivalence, on the actual tagged
word-tree endpoints. -/
theorem interval_iff_age (hh : Hereditary K) (hf : FreeClosed K)
    {L : Type} [Finite L] {σ : L → Fin 1} {n h : ℕ}
    (hn : n ≤ h) (f : SortedFamily (forest P.zero) σ h) :
    (B.ageSystem hh hf).BoringInterval n (Set.range (tagFamily (forest P.zero) f)) ↔
      B.profile f = B.profile (truncateFamily (forest P.zero) hn f) :=
  Certificate.interval_iff_value (template P.zero) (B.certificate hh hf) hn f

/-- For any pair of level families related by extension, equality
of labelled ages is precisely boringness of their joint interval. -/
theorem extension_iff_age (hh : Hereditary K) (hf : FreeClosed K)
    {L : Type} [Finite L] {σ : L → Fin 1} {n h : ℕ}
    (hn : n ≤ h) (f : SortedFamily (forest P.zero) σ n)
    (g : SortedFamily (forest P.zero) σ h)
    (he : ∀ l, (f l).val ≤ (g l).val) :
    (B.ageSystem hh hf).BoringInterval n (Set.range (tagFamily (forest P.zero) g)) ↔
      B.profile g = B.profile f := by
  have ht : truncateFamily (forest P.zero) hn g = f := by
    funext l
    exact AtLevel.ancestor_eq_of_le _ hn _ _ (he l)
  exact (B.interval_iff_age hh hf hn g).trans
    ⟨fun hp => hp.trans (congrArg (B.profile (σ := σ) (n := n)) ht),
      fun hp => hp.trans (congrArg (B.profile (σ := σ) (n := n)) ht).symm⟩

/-- Zero extensions are age maps on every finite labelled family,
without making any assumption about the age of that family. -/
theorem zero_extension_age (hh : Hereditary K) (hf : FreeClosed K)
    {L : Type} [Finite L] {σ : L → Fin 1} {n h : ℕ}
    (hn : n ≤ h) (f : SortedFamily (forest P.zero) σ n) :
    B.profile (σ := σ) (fun l => (forest P.zero).zeroTo (σ l) hn (f l)) =
      B.profile f := by
  let S := B.ageSystem hh hf
  let g : SortedFamily (forest P.zero) σ h :=
    fun l => (forest P.zero).zeroTo (σ l) hn (f l)
  apply (B.extension_iff_age hh hf hn f g
    (fun l => (forest P.zero).zeroTo_le (σ l) hn (f l))).mp
  intro t ht hnt
  apply (S.rule t).boring_of_subset_ignored
  rintro x ⟨_,⟨l,rfl⟩,rfl⟩
  exact S.zeroTo_ancestor_ignored (σ l) hn hnt ht (f l)

/-- The root tuple of a localized system has its prescribed age
if and only if the decoded cone cell is admissible. The cone tags
are dropped only after preserving the full joint endpoint set. -/
theorem cone_admissible_iff_age (hh : Hereditary K) (hf : FreeClosed K)
    {e m n : ℕ} (roots : Fin e → (forest P.zero).Node m)
    (x : (Cone.forest (forest P.zero) roots).Tuple n) :
    (Cone.system (B.ageSystem hh hf) roots).Admissible x ↔
      B.profile (σ := fun j => (roots j).1)
        (fun j => (Cone.decode (forest P.zero) (roots j) (x j)).val) =
      B.profile (σ := fun j => (roots j).1) (fun j => (roots j).2) := by
  have he (j : Fin e) : (roots j).2.val ≤
      (Cone.decode (forest P.zero) (roots j) (x j)).val.val :=
    (Cone.decode (forest P.zero) (roots j) (x j)).property
  exact (Cone.admissible_iff (B.ageSystem hh hf) roots x).trans
    (B.extension_iff_age hh hf (Nat.le_add_right m n)
      (σ := fun j => (roots j).1) (fun j => (roots j).2)
      (fun j => (Cone.decode (forest P.zero) (roots j) (x j)).val) he)

end GoodPresentation
end
end AxiomatizedMilliken.Aged
