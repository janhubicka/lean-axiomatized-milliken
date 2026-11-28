import AxiomatizedMilliken.Applications.ProfileCertificate

/-!
# Exact profile representation, in both directions

The general certificate implies an entire-interval test, not just
one-step preservation. Conversely the count profiles are a genuine
instance of the certificate interface: value types are reverse-ordered
vectors, and the image-of-subset pullbacks are coherent and monotone.

The recovered boring system has exactly the original boring steps
and intervals. Thus a profile certificate can be used in the core
Ramsey theorems without replacing their full-frontier conditions.
-/

namespace AxiomatizedMilliken.Applications
open Milliken Milliken.GeneralTree
noncomputable section

theorem truncateFamily_self {d : ℕ} (F : Forest d) {L : Type}
    {σ : L → Fin d} {h : ℕ} (f : SortedFamily F σ h) :
    truncateFamily F (le_refl h) f = f := by
  funext l
  exact AtLevel.ancestor_self _ _

theorem truncateFamily_comp {d : ℕ} (F : Forest d) {L : Type}
    {σ : L → Fin d} {a b h : ℕ} (hab : a ≤ b) (hbh : b ≤ h)
    (f : SortedFamily F σ h) :
    truncateFamily F hab (truncateFamily F hbh f) =
      truncateFamily F (hab.trans hbh) f := by
  funext l
  exact AtLevel.ancestor_comp _ hab hbh (f l)

theorem tag_range_truncate {d : ℕ} (F : Forest d) {L : Type}
    {σ : L → Fin d} {n h : ℕ} (hn : n ≤ h)
    (f : SortedFamily F σ h) :
    Set.range (tagFamily F (truncateFamily F hn f)) =
      F.ancestor hn '' Set.range (tagFamily F f) := by
  ext x
  constructor
  · rintro ⟨l,rfl⟩
    exact ⟨tagFamily F f l,⟨l,rfl⟩,rfl⟩
  · rintro ⟨_,⟨l,rfl⟩,rfl⟩
    exact ⟨l,rfl⟩

namespace Certificate
variable {d : ℕ} (S : System d) (P : Certificate S.forest S.ignored)

theorem step_of_family {L : Type} [Finite L] {σ : L → Fin d}
    {n : ℕ} (f : SortedFamily S.forest σ (n+1)) :
    (toSystem S P).BoringStep n (Set.range (tagFamily S.forest f)) ↔
      P.value σ f = P.value σ (truncateFamily S.forest (Nat.le_succ n) f) :=
  system_step_iff S P n (tagFamily S.forest f)

/-- The exact full-family interval equivalence of the manuscript.
The proof is a monotonicity sandwich in one fixed profile poset:
equal extreme values force all intermediate values equal. The other
direction concatenates the consecutive equalities. -/
theorem interval_iff_value {L : Type} [Finite L] {σ : L → Fin d}
    {n h : ℕ} (hn : n ≤ h) (f : SortedFamily S.forest σ h) :
    (toSystem S P).BoringInterval n (Set.range (tagFamily S.forest f)) ↔
      P.value σ f = P.value σ (truncateFamily S.forest hn f) := by
  letI : PartialOrder (P.Value σ) := P.order σ
  let v := fun (j : ℕ) (hj : j ≤ h) =>
    P.value σ (truncateFamily S.forest hj f)
  have v_end : v h le_rfl = P.value σ f := by
    unfold v
    rw [truncateFamily_self]
  have v_mono {a b : ℕ} (hab : a ≤ b) (hbh : b ≤ h) :
      v b hbh ≤ v a (hab.trans hbh) := by
    have he := P.monotone σ hab (truncateFamily S.forest hbh f)
    rw [truncateFamily_comp] at he
    exact he
  have adj (t : ℕ) (ht : t < h) :
      (toSystem S P).BoringStep t
        (S.forest.ancestor (Nat.succ_le_of_lt ht) ''
          Set.range (tagFamily S.forest f)) ↔
        v (t+1) (Nat.succ_le_of_lt ht) = v t ht.le := by
    let g := truncateFamily S.forest (Nat.succ_le_of_lt ht) f
    have htag := tag_range_truncate S.forest (Nat.succ_le_of_lt ht) f
    have hstep := step_of_family S P g
    have htr : truncateFamily S.forest (Nat.le_succ t) g =
        truncateFamily S.forest ht.le f :=
      truncateFamily_comp S.forest (Nat.le_succ t) (Nat.succ_le_of_lt ht) f
    have hv : P.value σ (truncateFamily S.forest (Nat.le_succ t) g) =
        v t ht.le := congrArg (P.value σ) htr
    have hrule : (toSystem S P).BoringStep t
        (Set.range (tagFamily S.forest g)) =
        (toSystem S P).BoringStep t
          (S.forest.ancestor (Nat.succ_le_of_lt ht) ''
            Set.range (tagFamily S.forest f)) :=
      congrArg (fun X : Set (S.forest.Node (t+1)) =>
        (toSystem S P).BoringStep t X) htag
    exact (Iff.of_eq hrule.symm).trans (hstep.trans
      ⟨fun he => he.trans hv,fun he => he.trans hv.symm⟩)
  constructor
  · intro hb
    have hadj : ∀ (t : ℕ) (ht : t < h), n ≤ t →
        v (t+1) (Nat.succ_le_of_lt ht) = v t ht.le :=
      fun t ht hnt => (adj t ht).mp (hb t ht hnt)
    have chain : ∀ j : ℕ, ∀ hj : j ≤ h, n ≤ j → v j hj = v n hn := by
      intro j
      induction j with
      | zero =>
          intro hj hnj
          have he : n = 0 := by omega
          subst n
          rfl
      | succ j ih =>
          intro hj hnj
          by_cases he : n = j+1
          · subst n
            rfl
          · have hnj' : n ≤ j := by omega
            exact (hadj j (by omega) hnj').trans
              (ih (by omega) hnj')
    exact v_end.symm.trans (chain h le_rfl hn)
  · intro he t ht hnt
    apply (adj t ht).mpr
    have hends : v h le_rfl = v n hn := v_end.trans he
    have hn' : n ≤ t := hnt
    have hupper : v t ht.le ≤ v n hn := v_mono hn' ht.le
    have hlower : v h le_rfl ≤ v (t+1) (Nat.succ_le_of_lt ht) :=
      v_mono (Nat.succ_le_of_lt ht) le_rfl
    exact le_antisymm (v_mono (Nat.le_succ t) (Nat.succ_le_of_lt ht))
      (hupper.trans (hends.symm.le.trans hlower))

end Certificate

namespace ProfileCount

variable {d : ℕ} (S : System d)

/-- The reverse order records the manuscript convention that a profile
decreases as further interesting steps are accumulated. -/
abbrev CountValue (L : Type) := OrderDual (Set L → ℕ)

def pullCounts {L L' : Type} (θ : L' → L) (v : CountValue L) :
    CountValue L' := fun A => v (θ '' A)

/-- The count construction is a literal sorted certificate, with all
four profile axioms and all pullback laws. -/
def certificate : Certificate S.forest S.ignored where
  Value := fun {L} _ => CountValue L
  order := fun _ => inferInstance
  value := by
    intro K _ σ h f
    exact profile S (tagFamily S.forest f)
  pull := fun _ θ v => pullCounts θ v
  pull_id := by
    intro L σ v
    funext A
    change v (id '' A) = v A
    rw [Set.image_id]
  pull_comp := by
    intro L L' L'' σ θ ψ v
    funext A
    change v (θ '' (ψ '' A)) = v ((θ ∘ ψ) '' A)
    rw [Set.image_image] <;> rfl
  pull_mono := by
    intro L L' σ θ
    intro v w hvw A
    exact hvw (θ '' A)
  natural := by
    intro L L' _ _ σ θ h f
    funext A
    change profile S (tagFamily S.forest f ∘ θ) A =
      profile S (tagFamily S.forest f) (θ '' A)
    exact profile_pullback S (tagFamily S.forest f) θ A
  monotone := by
    intro L _ σ n h hn f
    intro A
    exact profile_mono S hn (tagFamily S.forest f) A
  empty_constant := by
    intro σ n
    funext A
    have he : A = ∅ := by
      ext x
      exact x.elim
    subst A
    exact (profile_empty S _).trans (profile_empty S _).symm
  zero_complete := by
    intro L _ σ n f A hA hz
    change profile S (tagFamily S.forest f) =
      profile S (truncate S (Nat.le_succ n) (tagFamily S.forest f))
    exact (profile_zero_completion S (tagFamily S.forest f) A hA.symm hz).symm

/-- The certificate-induced hereditary rule has exactly the original
boring steps, on every set of tagged endpoints, including the empty
set and sets involving independent coordinates. -/
theorem recovered_step_iff (n : ℕ) (X : Set (S.forest.Node (n+1))) :
    (Certificate.toSystem S (certificate S)).BoringStep n X ↔
      S.BoringStep n X := by
  let f : X → S.forest.Node (n+1) := fun x => x.val
  have hr : Set.range f = X := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x,hx⟩,rfl⟩
  have hu : f '' Set.univ = X := by
    rw [Set.image_univ,hr]
  have hstep := Certificate.system_step_iff S (certificate S) n f
  change (Certificate.toSystem S (certificate S)).BoringStep n (Set.range f) ↔
    profile S f = profile S (truncate S (Nat.le_succ n) f) at hstep
  have hrule : (Certificate.toSystem S (certificate S)).BoringStep n
      (Set.range f) = (Certificate.toSystem S (certificate S)).BoringStep n X :=
    congrArg (fun Y : Set (S.forest.Node (n+1)) =>
      (Certificate.toSystem S (certificate S)).BoringStep n Y) hr
  have he := (Iff.of_eq hrule.symm).trans hstep
  have hp : profile S (truncate S (Nat.le_succ n) f) = profile S f ↔
      S.BoringStep n X := by
    rw [profile_eq_iff_interval S (Nat.le_succ n) f,hu]
    exact interval_succ_iff S X
  exact he.trans (Iff.intro (fun h => hp.mp h.symm) (fun h => (hp.mpr h).symm))

theorem recovered_interval_iff {n h : ℕ} (X : Set (S.forest.Node h)) :
    (Certificate.toSystem S (certificate S)).BoringInterval n X ↔
      S.BoringInterval n X := by
  constructor
  · intro hb t ht hn
    exact (recovered_step_iff S t _).mp (hb t ht hn)
  · intro hb t ht hn
    exact (recovered_step_iff S t _).mpr (hb t ht hn)

end ProfileCount
end
end AxiomatizedMilliken.Applications
