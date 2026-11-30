import AxiomatizedMilliken.Aged.FiniteSource

/-!
# Scope audit endpoints for the aged appendix

The manuscript uses ordinary left-density and explicitly derives
arbitrarily late coding realization. The formalization uses the
cofinal form internally, so we expose their equivalence.

We also record nonvacuity of the finite extension fibres, and the
relative theorem directly for an arbitrary finite source model,
using the intrinsic finite-source embedding type.
-/

namespace AxiomatizedMilliken.Aged
open Model
noncomputable section

variable {P : Palette} {K : ModelClass P}

/-- Ordinary left-density, with just one realization after the
given initial segment. -/
def OrdinaryLeftDense (B : GoodPresentation K) : Prop :=
  ∀ (m : ℕ) (u : P.Unary) (w : Words P m),
    Allowed (K := K) (B.model.initialModel m) u w →
      ∃ n : ℕ, m ≤ n ∧ B.model.unary n = u ∧ B.model.coding n = padded w

theorem padded_comp {m l n : ℕ} (hml : m ≤ l) (w : Words P m) :
    padded (n := n) (padded (n := l) w) = padded (n := n) w := by
  funext i
  by_cases hi : i.val < m
  · have hj : i.val < l := hi.trans_le hml
    simp [padded, hi, hj]
  · by_cases hj : i.val < l <;> simp [padded, hi, hj]

theorem leftDense_iff_ordinary (hh : Hereditary K) (hf : FreeClosed K)
    (B : GoodPresentation K) : LeftDense B ↔ OrdinaryLeftDense B := by
  constructor
  · intro h m u w ha
    obtain ⟨n,_,hm,hu,hc⟩ := h m u w ha m
    exact ⟨n,hm,hu,hc⟩
  · intro h m u w ha b
    let l := max m b
    have hml : m ≤ l := le_max_left _ _
    have ha' : Allowed (K := K) (B.model.initialModel l) u
        (padded (n := l) w) :=
      allowed_pad hh hf (B.model.initialModel l) hml (B.good l) u w ha
    obtain ⟨n,hn,hu,hc⟩ := h l u (padded (n := l) w) ha'
    exact ⟨n,(le_max_right m b).trans hn,hml.trans hn,hu,
      hc.trans (padded_comp hml w)⟩

variable {A B : GoodPresentation K}

/-- Every finite aged stem has extensions at arbitrarily late
last-row heights. This is the nonvacuity needed by the manuscript's
one-level extension criterion and finite-height theorem. -/
theorem exists_aged_extension (hh : Hereditary K) (hf : FreeClosed K)
    (hD : LeftDense B) {k : ℕ} (f : AgedPrefix A B k) (b : ℕ) :
    ∃ g : AgedPrefix A B (k+1),
      g.restrict (Nat.le_succ k) = f ∧
      b ≤ (g.row k (Nat.lt_succ_self k)).height := by
  let S := extensionStem hh f
  obtain ⟨r,hr,hb,he⟩ := realize_fullMap hh hf A B hD S.full.map
    S.full.injective S.full.age_eq b
  have hc : ∀ w, cut hr (r.map w) = S.full.map w := by
    intro w
    rw [he w]
    exact funext (padded_old hr (S.full.map w))
  have happ : f.CanAppend r := (S.criterion r).mpr ⟨hr,hc⟩
  let g := f.snoc r happ
  refine ⟨g,f.snoc_restrict r happ,?_⟩
  change b ≤ ((f.snoc r happ).row k (Nat.lt_succ_self k)).height
  rw [AgedPrefix.snoc_last]
  exact hb

theorem nonempty_agedPrefix (hh : Hereditary K) (hf : FreeClosed K)
    (hD : LeftDense B) (k : ℕ) : Nonempty (AgedPrefix A B k) := by
  induction k with
  | zero => exact ⟨AgedPrefix.empty A B⟩
  | succ k ih =>
      obtain ⟨f⟩ := ih
      obtain ⟨g,_,_⟩ := exists_aged_extension hh hf hD f 0
      exact ⟨g⟩

/-- Any given finite aged stem extends to a full aged embedding
of an arbitrary good countable source. Use only the one-row
extension lemma and coherence of the selected finite prefixes. -/
theorem extend_agedPrefix (hh : Hereditary K) (hf : FreeClosed K)
    (hD : LeftDense B) {k : ℕ} (f : AgedPrefix A B k) :
    ∃ H : AgedEmbedding A B, H.restrict k = f := by
  classical
  have hex (n : ℕ) (g : AgedPrefix A B n) :
      ∃ g' : AgedPrefix A B (n+1), g'.restrict (Nat.le_succ n) = g := by
    obtain ⟨g',he,_⟩ := exists_aged_extension hh hf hD g 0
    exact ⟨g',he⟩
  choose next hnext using hex
  let G : (n : ℕ) → AgedPrefix A B (k+n) :=
    Nat.rec f (fun n g => next (k+n) g)
  have hstep (n : ℕ) : (G (n+1)).restrict (Nat.le_succ (k+n)) = G n :=
    hnext (k+n) (G n)
  have hbase (m : ℕ) : (G m).restrict (Nat.le_add_right k m) = f := by
    induction m with
    | zero =>
        apply AgedPrefix.ext_rows
        intro j hj
        rfl
    | succ m ih =>
        apply AgedPrefix.ext_rows
        intro j hj
        have e := congrArg (fun a : AgedPrefix A B (k+m) =>
          a.row j (hj.trans_le (Nat.le_add_right k m))) (hstep m)
        have e' := congrArg (fun a : AgedPrefix A B k => a.row j hj) ih
        exact e.trans e'
  let H : AgedEmbedding A B := {
    row := fun n => (G (n+1)).row n (by omega)
    adjacent := by
      intro n
      have hr : (G (n+2)).row n (by omega) =
          (G (n+1)).row n (by omega) :=
        congrArg (fun a : AgedPrefix A B (k+(n+1)) =>
          a.row n (by omega)) (hstep (n+1))
      rw [← hr]
      exact (G (n+2)).adjacent n (by omega) }
  refine ⟨H,?_⟩
  apply AgedPrefix.ext_rows
  intro n hn
  have he := congrArg (fun a : AgedPrefix A B k => a.row n hn) (hbase (n+1))
  change (G (n+1)).row n (by omega) = f.row n hn
  exact he

theorem nonempty_agedEmbedding (hh : Hereditary K) (hf : FreeClosed K)
    (hD : LeftDense B) : Nonempty (AgedEmbedding A B) := by
  obtain ⟨H,_⟩ := extend_agedPrefix hh hf hD (AgedPrefix.empty A B)
  exact ⟨H⟩

namespace FiniteSourceEmb

variable {k : ℕ} {D : Model P (Fin (k+1))}

/-- Restrict an intrinsic finite-source embedding by deleting the
last source vertex. All row data are unchanged; the source bases
and coding words agree definitionally on the old indices. -/
def restrictOld (g : FiniteSourceEmb D B) : FiniteSourceEmb D.old B where
  row i := {
    height := (g.row i.castSucc).height
    map := (g.row i.castSucc).map
    injective := (g.row i.castSucc).injective
    age_eq := (g.row i.castSucc).age_eq
    coding_eq := (g.row i.castSucc).coding_eq
    unary_eq := (g.row i.castSucc).unary_eq }
  adjacent n hn := g.adjacent n (by omega)

theorem toPrefix_restrictOld (hD : A.model.initialModel (k+1) = D)
    (g : FiniteSourceEmb D B) :
    toPrefix (congrArg (fun M : Model P (Fin (k+1)) => M.old) hD) g.restrictOld =
      (toPrefix hD g).restrict (Nat.le_succ k) := by
  apply AgedPrefix.ext_rows
  intro n hn
  rfl

end FiniteSourceEmb

/-- The relative theorem directly on a finite source of size k+1
and a given aged stem on its first k vertices. The fixation
conclusion covers every target level below the immediate-successor
height, and is vacuous when k=0. -/
theorem relativeAged_finite_source (hh : Hereditary K) (hf : FreeClosed K)
    (B : GoodPresentation K) (hB : LeftDense B)
    {k : ℕ} (D : Model P (Fin (k+1))) (hD : K D)
    (f : FiniteSourceEmb D.old B) (q : ℕ)
    (χ : FiniteSourceEmb D B → Fin (q+1)) :
    ∃ (H : AgedEmbedding B B) (c : Fin (q+1)),
      (∀ (i : Fin k) (j : ℕ), j ≤ (f.row i).height →
        H.row j = AgedRow.identity B j) ∧
      ∀ g : FiniteSourceEmb D B, g.restrictOld = f → χ (g.post H) = c := by
  obtain ⟨A,hA⟩ := finite_source_completion hh hf B D hD
  have hOld : A.model.initialModel k = D.old := congrArg (fun M : Model P (Fin (k+1)) => M.old) hA
  let E := FiniteSourceEmb.equivPrefix (B := B) hA
  let E₀ := FiniteSourceEmb.equivPrefix (B := B) hOld
  obtain ⟨H,c,hfix,hc⟩ := relativeAged (A := A) (B := B) hh hf hB
    k q (E₀ f) (fun g => χ (E.symm g))
  refine ⟨H,c,?_,?_⟩
  · intro i j hj
    have hb : (f.row i).height ≤ (E₀ f).maxHeight :=
      (E₀ f).height_le_max i.isLt
    exact hfix (show 0 < k from Nat.zero_lt_of_lt i.isLt) j (hj.trans hb)
  · intro g hg
    have hrestrict : (E g).restrict (Nat.le_succ k) = E₀ f := by
      calc
        (E g).restrict (Nat.le_succ k) = E₀ g.restrictOld :=
          (FiniteSourceEmb.toPrefix_restrictOld hA g).symm
        _ = E₀ f := congrArg E₀ hg
    have he : E (g.post H) = (E g).post H :=
      FiniteSourceEmb.toPrefix_post hA g H
    exact (congrArg χ (E.symm_apply_apply (g.post H))).symm.trans
      ((congrArg (fun a => χ (E.symm a)) he).trans (hc (E g) hrestrict))

theorem nonempty_finiteSourceEmb (hh : Hereditary K) (hf : FreeClosed K)
    (B : GoodPresentation K) (hB : LeftDense B)
    {k : ℕ} (D : Model P (Fin k)) (hD : K D) :
    Nonempty (FiniteSourceEmb D B) := by
  obtain ⟨A,hA⟩ := finite_source_completion hh hf B D hD
  obtain ⟨g⟩ := nonempty_agedPrefix (A := A) hh hf hB k
  exact ⟨(FiniteSourceEmb.equivPrefix (B := B) hA).symm g⟩

end
end AxiomatizedMilliken.Aged
