import AxiomatizedMilliken.Aged.RelativeStage

/-!
# Assemble the local relative stages into an aged embedding

The initial map is the refined tuple on its distinct roots,
completed by zeros on the rest of the level. Subsequent maps are
the literal immediate-successor maps of the previous coded row.

The recursion stores a row, its refined-cone invariant, and its
colour decision. Joining it to identity rows below the starting
level produces an actual aged self-embedding. No infinite
continuation or Ramsey conclusion is assumed in the state type.
-/

namespace AxiomatizedMilliken.Aged.RelativeStage
open CodingSynchronization
noncomputable section

variable {P : Palette} {K : ModelClass P}
variable (B : GoodPresentation K)
variable {e ell : ℕ} (W : Fin e → Words P ell)

/-- The refined root tuple extends to the whole initial level by
zero completion. Distinct roots make the value on the range
well-defined. -/
theorem initial_fullMap (hh : Hereditary K) (hf : FreeClosed K)
    (hi : Function.Injective W) {R : ℕ} (hR : ell ≤ R)
    (eta : Fin e → Words P R)
    (he : ∀ j, cut hR (eta j) = W j)
    (ha : age K (B.model.initialModel R) eta = age K (B.model.initialModel ell) W) :
    ∃ f : FullMap B B ell, ∃ h : ell ≤ f.height,
      (∀ w, cut h (f.map w) = w) ∧ ConeInvariant B W le_rfl eta f := by
  classical
  let S := Set.range W
  let pick : S → Fin e := fun w => Classical.choose w.property
  have hp (w : S) : W (pick w) = w.val := Classical.choose_spec w.property
  let g : S → Words P R := eta ∘ pick
  have hcut (w : S) : cut hR (g w) = w.val := (he (pick w)).trans (hp w)
  have hage : age K (B.model.initialModel ell) (fun w : S => w.val) =
      age K (B.model.initialModel R) g := by
    have h := age_family_pullback (B.model.initialModel R)
      (B.model.initialModel ell) eta W ha pick
    have hval : W ∘ pick = (fun w : S => w.val) := funext hp
    exact (congrArg (age K (B.model.initialModel ell)) hval).symm.trans h.symm
  let F : Words P ell → Words P R := completeWords S g
  have hF (w : Words P ell) : cut hR (F w) = w :=
    completeWords_cut hR S g hcut w
  let f : FullMap B B ell := {
    height := R
    map := F
    injective := by
      intro x y h
      exact (hF x).symm.trans ((congrArg (cut hR) h).trans (hF y))
    age_eq := (completeWords_age hh hf B hR S g hcut hage).symm }
  refine ⟨f,hR,hF,⟨le_rfl,?_⟩⟩
  intro j w hw
  change w = W j at hw
  subst w
  let v : S := ⟨W j,⟨j,rfl⟩⟩
  have hv : pick v = j := hi (hp v)
  exact (completeWords_mem S g (W j) v.property).trans (congrArg eta hv)

/-- Immediate-successor maps are full preliminary age maps. -/
def successorFullMap (hh : Hereditary K) {n : ℕ} (r : AgedRow B B n) :
    FullMap B B (n+1) where
  height := r.height+1
  map := successorMap r.map
  injective := successorMap_injective r.map r.injective
  age_eq := r.successor_age_eq hh

theorem successorFullMap_invariant (hh : Hereditary K) {n R : ℕ}
    (hn : ell ≤ n) (eta : Fin e → Words P R)
    (r : AgedRow B B n) (hr : RowInvariant B W hn eta r) :
    ConeInvariant B W (hn.trans (Nat.le_succ n)) eta (successorFullMap B hh r) := by
  obtain ⟨hR,hcone⟩ := hr
  refine ⟨hR.trans (Nat.le_succ r.height),?_⟩
  intro j w hw
  have hw' : cut hn (Fin.init w) = W j := hw
  calc
    cut (hR.trans (Nat.le_succ r.height)) ((successorFullMap B hh r).map w) =
        cut hR (Fin.init (successorMap r.map w)) :=
      (cut_comp hR (Nat.le_succ r.height) (successorMap r.map w)).symm
    _ = cut hR (r.map (Fin.init w)) := congrArg (cut hR) (successorMap_init r.map w)
    _ = eta j := hcone j (Fin.init w) hw'

/-- Any row extending the immediate-successor preliminary map
is compatible with the preceding row. -/
theorem successor_compatible (hh : Hereditary K) {n : ℕ}
    (r : AgedRow B B n) (s : AgedRow B B (n+1))
    (h : (successorFullMap B hh r).height ≤ s.height)
    (he : ∀ w, cut h (s.map w) = (successorFullMap B hh r).map w) :
    r.Compatible s := ⟨h,he⟩

variable (d : Fin e) (u : P.Unary)

/-- Assemble the row decisions for the coded-tuple colouring.
The map is literally identity on every earlier source level. -/
theorem coded_pigeonhole (hh : Hereditary K) (hf : FreeClosed K)
    (hD : LeftDense B) (hi : Function.Injective W)
    (hW : Allowed (K := K) (B.model.initialModel ell) u (W d))
    (q : ℕ) (χ : Tuple P e → Fin (q+1)) :
    ∃ (h : AgedEmbedding B B) (c : Fin (q+1)),
      (∀ n < ell, h.row n = AgedRow.identity B n) ∧
      ∀ n (x : Fin e → Words P n), Coded B W d u ⟨n,x⟩ →
        χ ⟨(h.row n).height,(h.row n).map ∘ x⟩ = c := by
  classical
  obtain ⟨κ,_,hSync⟩ := synchronize B W d u hh hf hD hW q χ
  obtain ⟨R,hR,eta,c,he,ha,hMat⟩ :=
    exists_matrix B W hh hf hi (totalColour B W κ)
  obtain ⟨f,hfheight,hfid,hInv⟩ := initial_fullMap B W hh hf hi hR eta he ha
  obtain ⟨r0,hfr,hre,hrInv,hrDec⟩ :=
    decide_row B W d u hh hf hD χ κ hSync hR le_rfl eta he c hMat f hInv
  let State (n : ℕ) :=
    {r : AgedRow B B (ell+n) //
      RowInvariant B W (Nat.le_add_right ell n) eta r ∧ RowDecision B W d u χ c r}
  let s0 : State 0 := ⟨r0,hrInv,hrDec⟩
  have advance (n : ℕ) (s : State n) :
      ∃ t : State (n+1), s.val.Compatible t.val := by
    let F := successorFullMap B hh s.val
    have hF := successorFullMap_invariant B W hh (Nat.le_add_right ell n) eta s.val s.property.1
    obtain ⟨r,hhr,hhre,hri,hrd⟩ :=
      decide_row B W d u hh hf hD χ κ hSync hR
        (Nat.le_add_right ell (n+1)) eta he c hMat F hF
    exact ⟨⟨r,hri,hrd⟩,successor_compatible B hh s.val r hhr hhre⟩
  choose next hnext using advance
  let seq : (n : ℕ) → State n := Nat.rec s0 next
  have hseq (n : ℕ) : (seq n).val.Compatible (seq (n+1)).val :=
    hnext n (seq n)
  let row (n : ℕ) : AgedRow B B n :=
    if h : ell ≤ n then
      (show ell+(n-ell) = n by omega) ▸ (seq (n-ell)).val
    else AgedRow.identity B n
  have row_before (n : ℕ) (hn : n < ell) :
      row n = AgedRow.identity B n := by
    dsimp only [row]
    rw [dif_neg (Nat.not_le_of_lt hn)]
  have transport (a b : ℕ) (e : a = b) (he : ell+a = ell+b) :
      (he ▸ (seq a).val : AgedRow B B (ell+b)) = (seq b).val := by
    subst b
    rfl
  have row_tail (n : ℕ) : row (ell+n) = (seq n).val := by
    dsimp only [row]
    rw [dif_pos (Nat.le_add_right ell n)]
    exact transport (ell+n-ell) n (by omega) _
  have h0 : row ell = r0 := by
    exact row_tail 0
  have hroot : ∀ w, cut (hfheight.trans hfr) (r0.map w) = w := by
    intro w
    exact (cut_comp hfheight hfr (r0.map w)).symm.trans
      ((congrArg (cut hfheight) (hre w)).trans (hfid w))
  let h : AgedEmbedding B B := {
    row := row
    adjacent := by
      intro n
      by_cases hn : n+1 < ell
      · rw [row_before n (by omega),row_before (n+1) hn]
        exact AgedRow.identity_compatible B n
      · by_cases hlt : n < ell
        · have heq : ell = n+1 := by omega
          have hr : row (n+1) = heq ▸ r0 := by
            subst ell
            exact h0
          rw [row_before n hlt,hr]
          subst ell
          refine ⟨hfheight.trans hfr,?_⟩
          intro w
          exact (hroot w).trans (Fin.snoc_init_self w).symm
        · have hle : ell ≤ n := by omega
          obtain ⟨j,hj⟩ : ∃ j : ℕ, n = ell+j := ⟨n-ell,by omega⟩
          subst n
          change (row (ell+j)).Compatible (row (ell+(j+1)))
          rw [row_tail j,row_tail (j+1)]
          exact hseq j }
  refine ⟨h,c,fun n hn => row_before n hn,?_⟩
  intro n x hx
  have hn : ell ≤ n := by
    obtain ⟨hbound,_⟩ := hx.1.1
    exact hbound
  obtain ⟨j,hj⟩ : ∃ j : ℕ, n = ell+j := ⟨n-ell,by omega⟩
  subst n
  change χ ⟨(row (ell+j)).height,(row (ell+j)).map ∘ x⟩ = c
  rw [row_tail j]
  exact (seq j).property.2 x hx

end
end AxiomatizedMilliken.Aged.RelativeStage
