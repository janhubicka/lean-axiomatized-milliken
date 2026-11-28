import AxiomatizedMilliken.Applications.LabelledRules
import AxiomatizedMilliken.Applications.ProfileCount

/-!
# Sorted profile certificates

The value type may depend on the entire sort map. Pullback is along
arbitrary label maps with the induced sort map, including repetitions.
Writing sort maps as composites avoids dependent equality transports.
A certificate can use infinite profile value types; only labels and
individual tree levels are finite.

The four assumptions (P1)--(P4), plus the coherent monotone pullback
maps, are the manuscript's profile data. The ignored endpoints consist
of the independent coordinates and the distinguished zero children.
For an ordinary sorted profile on the constrained coordinates one
simply uses all coordinates as constrained (or forgets independent
labels).
-/

namespace AxiomatizedMilliken.Applications
open Milliken Milliken.GeneralTree
noncomputable section

abbrev SortedFamily {d : ℕ} (F : Forest d) {L : Type}
    (σ : L → Fin d) (h : ℕ) :=
  (l : L) → AtLevel (F.tree (σ l)) h

def truncateFamily {d : ℕ} (F : Forest d) {L : Type}
    {σ : L → Fin d} {n h : ℕ} (hn : n ≤ h) (f : SortedFamily F σ h) :
    SortedFamily F σ n :=
  fun l => AtLevel.ancestor (F.tree (σ l)) hn (f l)

def tagFamily {d : ℕ} (F : Forest d) {L : Type} {σ : L → Fin d}
    {h : ℕ} (f : SortedFamily F σ h) : L → F.Node h :=
  fun l => ⟨σ l,f l⟩

structure Certificate {d : ℕ} (F : Forest d)
    (ignored : (n : ℕ) → Set (F.Node (n+1))) where
  Value : {L : Type} → (L → Fin d) → Type
  order : ∀ {L : Type} (σ : L → Fin d), PartialOrder (Value σ)
  value : ∀ {L : Type} [Finite L] (σ : L → Fin d) {h : ℕ},
    SortedFamily F σ h → Value σ
  pull : ∀ {L L' : Type} (σ : L → Fin d) (θ : L' → L),
    Value σ → Value (σ ∘ θ)
  pull_id : ∀ {L : Type} (σ : L → Fin d) (v : Value σ),
    pull σ id v = v
  pull_comp : ∀ {L L' L'' : Type} (σ : L → Fin d) (θ : L' → L)
    (ψ : L'' → L') (v : Value σ),
    pull (σ ∘ θ) ψ (pull σ θ v) = pull σ (θ ∘ ψ) v
  pull_mono : ∀ {L L' : Type} (σ : L → Fin d) (θ : L' → L),
    letI := order σ
    letI := order (σ ∘ θ)
    Monotone (pull σ θ)
  natural : ∀ {L L' : Type} [Finite L] [Finite L']
    (σ : L → Fin d) (θ : L' → L) {h : ℕ} (f : SortedFamily F σ h),
    value (σ ∘ θ) (fun l => f (θ l)) = pull σ θ (value σ f)
  monotone : ∀ {L : Type} [Finite L] (σ : L → Fin d)
    {n h : ℕ} (hn : n ≤ h) (f : SortedFamily F σ h),
    letI := order σ
    value σ f ≤ value σ (truncateFamily F hn f)
  empty_constant : ∀ (σ : Empty → Fin d) (n : ℕ),
    value σ (h := n) (fun l => l.elim) =
      value σ (h := 0) (fun l => l.elim)
  zero_complete : ∀ {L : Type} [Finite L] (σ : L → Fin d)
    {n : ℕ} (f : SortedFamily F σ (n+1)) (A : Set L),
    value (σ ∘ (fun l : A => l.val)) (fun l : A => f l.val) =
      value (σ ∘ (fun l : A => l.val))
        (truncateFamily F (Nat.le_succ n) (fun l : A => f l.val)) →
    (∀ l ∉ A, tagFamily F f l ∈ ignored n) →
    value σ f = value σ (truncateFamily F (Nat.le_succ n) f)

namespace Certificate

variable {d : ℕ} {F : Forest d} {Z : (n : ℕ) → Set (F.Node (n+1))}
  (P : Certificate F Z)

def step {L : Type} [Finite L] (n : ℕ) (f : L → F.Node (n+1)) : Prop :=
  P.value (fun l => (f l).1) (fun l => (f l).2) =
    P.value (fun l => (f l).1)
      (truncateFamily F (Nat.le_succ n) (fun l => (f l).2))

/-- P1, P3 and P4 induce exactly B1, B2 and B3. -/
def labelledRule (n : ℕ) : LabelledRule (F.Node (n+1)) (Z n) where
  boring := P.step n
  pullback f θ hf := by
    let σ := fun l => (f l).1
    let g := fun l => (f l).2
    change P.value σ g = P.value σ (truncateFamily F (Nat.le_succ n) g) at hf
    change P.value (σ ∘ θ) (fun l => g (θ l)) =
      P.value (σ ∘ θ) (fun l => truncateFamily F (Nat.le_succ n) g (θ l))
    rw [P.natural σ θ g, P.natural σ θ (truncateFamily F (Nat.le_succ n) g),hf]
  empty_boring := by
    let σ : Empty → Fin d := fun l => ((l.elim : F.Node (n+1))).1
    have h₁ := P.empty_constant σ (n+1)
    have h₂ := P.empty_constant σ n
    have he (k : ℕ) (g : SortedFamily F σ k) :
        g = (fun l => l.elim) := by
      funext l
      exact l.elim
    change P.value σ (fun l : Empty => ((l.elim : F.Node (n+1))).2) =
      P.value σ (truncateFamily F (Nat.le_succ n)
        (fun l : Empty => ((l.elim : F.Node (n+1))).2))
    have he₁ := he (n+1) (fun l : Empty => ((l.elim : F.Node (n+1))).2)
    have he₂ := he n (truncateFamily F (Nat.le_succ n)
      (fun l : Empty => ((l.elim : F.Node (n+1))).2))
    exact (congrArg (P.value σ) he₁).trans
      ((h₁.trans h₂.symm).trans (congrArg (P.value σ) he₂).symm)
  complete f A hf hz := by
    let σ := fun l => (f l).1
    let g := fun l => (f l).2
    exact P.zero_complete σ g A hf hz

/-- Profile equality at a retained one-step family is equivalent
to the hereditary endpoint test obtained from the certificate. -/
theorem step_iff_rule {L : Type} [Finite L]
    (n : ℕ) (f : L → F.Node (n+1)) :
    P.step n f ↔ (P.labelledRule n).toBoringFamily.Boring (Z n) (Set.range f) :=
  (P.labelledRule n).boring_iff_set_boring f

/-- The exact system obtained from a certificate on the tagged
forest and its neutral endpoints. The original rule is irrelevant;
only the forest and profiled coordinates of the template are used. -/
abbrev toSystem (S : System d) (P' : Certificate S.forest S.ignored) : System d where
  forest := S.forest
  profiled := S.profiled
  rule n := (P'.labelledRule n).toBoringFamily

theorem system_step_iff (S : System d) (P' : Certificate S.forest S.ignored)
    {L : Type} [Finite L] (n : ℕ) (f : L → S.forest.Node (n+1)) :
    (toSystem S P').BoringStep n (Set.range f) ↔ P'.step n f :=
  (P'.step_iff_rule n f).symm

end Certificate
end
end AxiomatizedMilliken.Applications
