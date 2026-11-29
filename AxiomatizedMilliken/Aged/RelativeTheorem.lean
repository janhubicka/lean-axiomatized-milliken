import AxiomatizedMilliken.Aged.RelativeConstruction

/-!
# Relative aged pigeonhole and the finite-height endpoint

For a finite aged stem, its immediate-successor map is a full age
map (the empty stem uses the unique empty word). Enumerate this
word level by Fin e. The last row of an extension gives an eligible
coded tuple. The last-row code is injective on a fixed stem fibre.
Consequently a colouring of the fibre extends to a total tuple
colouring; we do not need surjectivity to transport the pigeonhole
conclusion. Fixation below the stem's immediate-successor height
ensures that postcomposition remains in the original fibre.

The finite-height theorem is then the already isolated protected
fusion induction, with its relative hypothesis discharged.
-/

namespace AxiomatizedMilliken.Aged
open RelativeStage CodingSynchronization
noncomputable section

variable {P : Palette} {K : ModelClass P}
variable {A B : GoodPresentation K}

namespace AgedPrefix

theorem height_mono {k : ℕ} (f : AgedPrefix A B k)
    {i j : ℕ} (hij : i ≤ j) (hj : j < k) :
    (f.row i (hij.trans_lt hj)).height ≤ (f.row j hj).height := by
  induction j generalizing i with
  | zero =>
    have he : i = 0 := Nat.eq_zero_of_le_zero hij
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases he : i = j+1
    · subst i
      exact le_rfl
    · have hle : i ≤ j := by omega
      have hj' : j < k := by omega
      exact (ih hle hj').trans (f.adjacent j hj).height_lt.le

end AgedPrefix

/-- A genuine immediate-successor stem, with its exact
one-row extension criterion. -/
structure ExtensionStem {k : ℕ} (f : AgedPrefix A B k) where
  full : FullMap B A k
  protects : ∀ i (hi : i < k), (f.row i hi).height < full.height
  criterion : ∀ r : AgedRow A B k, f.CanAppend r ↔
    ∃ h : full.height ≤ r.height, ∀ w, cut h (r.map w) = full.map w

def extensionStem (hh : Hereditary K) {k : ℕ} (f : AgedPrefix A B k) :
    ExtensionStem f := by
  cases k with
  | zero =>
    have hb : A.model.initialModel 0 = B.model.initialModel 0 := by
      apply Model.eq_of_colours
      · funext i
        exact Fin.elim0 i
      · funext i
        exact Fin.elim0 i
    refine {
      full := {
        height := 0
        map := id
        injective := fun _ _ h => h
        age_eq := congrArg (fun D => age K D (id : Words P 0 → Words P 0)) hb }
      protects := fun i hi => (Nat.not_lt_zero i hi).elim
      criterion := ?_ }
    intro r
    constructor
    · intro _
      refine ⟨Nat.zero_le _,?_⟩
      intro w
      funext i
      exact Fin.elim0 i
    · intro _
      trivial
  | succ k =>
    let r := f.row k (Nat.lt_succ_self k)
    refine {
      full := {
        height := r.height+1
        map := successorMap r.map
        injective := successorMap_injective r.map r.injective
        age_eq := r.successor_age_eq hh }
      protects := ?_
      criterion := ?_ }
    · intro i hi
      exact Nat.lt_succ_of_le (f.height_mono (Nat.le_of_lt_succ hi)
        (Nat.lt_succ_self k))
    · intro s
      rfl

namespace ExtensionStem

variable {k : ℕ} {f : AgedPrefix A B k} (S : ExtensionStem f)

theorem height_bound (hk : 0 < k) : f.maxHeight < S.full.height := by
  have hpos : 0 < S.full.height :=
    (Nat.zero_le _).trans_lt (S.protects 0 hk)
  have hsup : f.maxHeight ≤ S.full.height - 1 := by
    unfold AgedPrefix.maxHeight
    apply Finset.sup_le
    intro i _
    have hi := S.protects i.val i.isLt
    omega
  omega

end ExtensionStem

/-- The actual last-row tuple, with the source level enumerated
by a finite index set. -/
def lastTuple {k e : ℕ} (E : Fin e ≃ Words P k)
    (g : AgedPrefix A B (k+1)) : Tuple P e :=
  let r := g.row k (Nat.lt_succ_self k)
  ⟨r.height,r.map ∘ E⟩

theorem row_eq_of_tuple {k e : ℕ} (E : Fin e ≃ Words P k)
    (r s : AgedRow A B k)
    (he : (⟨r.height,r.map ∘ E⟩ : Tuple P e) = ⟨s.height,s.map ∘ E⟩) :
    r = s := by
  have hheight : r.height = s.height := congrArg Sigma.fst he
  cases r with
  | mk h a hi ha hc hu =>
    cases s with
    | mk h' b hj hb hd hv =>
      change h = h' at hheight
      subst h'
      have he' : a ∘ E = b ∘ E := eq_of_heq (Sigma.mk.inj he).2
      have hab : a = b := by
        funext w
        obtain ⟨i,rfl⟩ := E.surjective w
        exact congrFun he' i
      subst b
      rfl

theorem lastTuple_inj_on_fibre {k e : ℕ} (E : Fin e ≃ Words P k)
    (f : AgedPrefix A B k) {g h : AgedPrefix A B (k+1)}
    (hg : g.restrict (Nat.le_succ k) = f)
    (hh : h.restrict (Nat.le_succ k) = f)
    (he : lastTuple E g = lastTuple E h) : g = h := by
  apply AgedPrefix.ext_rows
  intro i hi
  by_cases hik : i < k
  · exact (congrArg (fun a : AgedPrefix A B k => a.row i hik) hg).trans
      (congrArg (fun a : AgedPrefix A B k => a.row i hik) hh).symm
  · have heq : i = k := by omega
    subst i
    exact row_eq_of_tuple E _ _ he

/-- Totalize the original fibre colouring using the injective
last-row code, avoiding a separate surjectivity argument. -/
def fibreColour {k e q : ℕ} (E : Fin e ≃ Words P k)
    (f : AgedPrefix A B k) (χ : AgedPrefix A B (k+1) → Fin (q+1)) :
    Tuple P e → Fin (q+1) := by
  classical
  exact fun t => if h : ∃ g : AgedPrefix A B (k+1),
    g.restrict (Nat.le_succ k) = f ∧ lastTuple E g = t
    then χ (Classical.choose h) else 0

theorem fibreColour_eq {k e q : ℕ} (E : Fin e ≃ Words P k)
    (f : AgedPrefix A B k) (χ : AgedPrefix A B (k+1) → Fin (q+1))
    (g : AgedPrefix A B (k+1)) (hg : g.restrict (Nat.le_succ k) = f) :
    fibreColour E f χ (lastTuple E g) = χ g := by
  classical
  let h : ∃ a : AgedPrefix A B (k+1),
    a.restrict (Nat.le_succ k) = f ∧ lastTuple E a = lastTuple E g :=
    ⟨g,hg,rfl⟩
  unfold fibreColour
  rw [dif_pos h]
  exact congrArg χ (lastTuple_inj_on_fibre E f
    (Classical.choose_spec h).1 hg (Classical.choose_spec h).2)

theorem lastTuple_coded {k e : ℕ} (E : Fin e ≃ Words P k)
    (f : AgedPrefix A B k) (S : ExtensionStem f)
    (g : AgedPrefix A B (k+1)) (hg : g.restrict (Nat.le_succ k) = f) :
    Coded B (S.full.map ∘ E) (E.symm (A.model.coding k)) (A.model.unary k)
      (lastTuple E g) := by
  let r := g.row k (Nat.lt_succ_self k)
  have happ : f.CanAppend r :=
    (f.extension_iff r).mpr ⟨g,hg,rfl⟩
  obtain ⟨h,he⟩ := (S.criterion r).mp happ
  have hage : age K (B.model.initialModel r.height) r.map =
      age K (B.model.initialModel S.full.height) S.full.map :=
    r.age_eq.symm.trans S.full.age_eq
  refine ⟨⟨⟨h,fun i => he (E i)⟩,?_⟩,?_,r.unary_eq.symm⟩
  · exact age_family_pullback _ _ r.map S.full.map hage E
  · change r.map (E (E.symm (A.model.coding k))) = B.model.coding r.height
    rw [E.apply_symm_apply]
    exact r.coding_eq

/-- Actual relative aged pigeonhole for finite prefixes of any
good source presentation. The target is assumed left-dense, as
in the manuscript. No remaining Ramsey hypothesis. -/
theorem relativeAged (hh : Hereditary K) (hf : FreeClosed K)
    (hD : LeftDense B) : RelativeProperty A B := by
  classical
  intro k q f χ
  let S := extensionStem hh f
  letI : Fintype (Words P k) := Fintype.ofFinite _
  let e := Fintype.card (Words P k)
  let E : Fin e ≃ Words P k := (Fintype.equivFin (Words P k)).symm
  let W : Fin e → Words P S.full.height := S.full.map ∘ E
  let d := E.symm (A.model.coding k)
  have hi : Function.Injective W := S.full.injective.comp E.injective
  have hW : Allowed (K := K) (B.model.initialModel S.full.height)
      (A.model.unary k) (W d) := by
    have h := fullMap_allowed hh A B S.full.map S.full.age_eq
    change Allowed (K := K) (B.model.initialModel S.full.height)
      (A.model.unary k) (S.full.map (E (E.symm (A.model.coding k))))
    rw [E.apply_symm_apply]
    exact h
  obtain ⟨H,c,hfix,hcol⟩ := coded_pigeonhole B W d (A.model.unary k)
    hh hf hD hi hW q (fibreColour E f χ)
  have hfpost : f.post H = f := by
    apply AgedPrefix.ext_rows
    intro i hi'
    change (f.row i hi').comp (H.row (f.row i hi').height) = f.row i hi'
    rw [hfix _ (S.protects i hi')]
    exact AgedEmbedding.row_comp_id_target (f.row i hi')
  refine ⟨H,c,fun hk j hj => hfix j (hj.trans_lt (S.height_bound hk)),?_⟩
  intro g hg
  have hg' : (g.post H).restrict (Nat.le_succ k) = f := by
    rw [AgedPrefix.post_restrict,hg,hfpost]
  have ht := lastTuple_coded E f S g hg
  let r := g.row k (Nat.lt_succ_self k)
  have hc := hcol r.height (r.map ∘ E) ht
  change fibreColour E f χ (lastTuple E (g.post H)) = c at hc
  exact (fibreColour_eq E f χ (g.post H) hg').symm.trans hc

/-- Finite-height aged Milliken on the intrinsic finite prefixes.
Its proof is the actual relative theorem followed by the protected
fusion induction, not a conditional theorem. -/
theorem agedMilliken (hh : Hereditary K) (hf : FreeClosed K)
    (hD : LeftDense B) : FiniteHeightProperty A B :=
  finiteHeight_of_relative (A := A) (B := B) (relativeAged hh hf hD)

end
end AxiomatizedMilliken.Aged
