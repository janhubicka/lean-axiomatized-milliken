import AxiomatizedMilliken.Aged.WordDenseMatrix
import AxiomatizedMilliken.Aged.MillikenAssembly

/-!
# One stage of the relative aged pigeonhole construction

A preliminary full-level age map sends the descendants of each
specified source cone into its refined cone. A full-level dense
matrix followed by simultaneous coding synchronization gives an
actual next row, deciding every coded tuple at that source level.
If that finite fibre is empty, realize the preliminary map by
left-density alone. In both cases the row extends the preliminary
map on the *entire* level, and retains the refined cone invariant.

The only combinatorial inputs are the previously stated literal
word dense-matrix theorem and the coding synchronization theorem.
-/

namespace AxiomatizedMilliken.Aged.RelativeStage
open CodingSynchronization
noncomputable section

variable {P : Palette} {K : ModelClass P}
variable (B : GoodPresentation K)
variable {e ell : ℕ} (W : Fin e → Words P ell)
variable (d : Fin e) (u : P.Unary)

abbrev Tuple (P : Palette) (e : ℕ) := ZeroRays.FiniteTuple (Fin e) P.Binary

/-- The absolute-level form of the matrix conclusion. We keep
this interface separate from the relative cone heights in the
generic tree theorem. -/
def Matrix {q : ℕ} (κ : Tuple (P := P) (e := e) → Fin (q+1))
    {R : ℕ} (eta : Fin e → Words P R) (c : Fin (q+1)) : Prop :=
  ∀ (M : ℕ) (hRM : R ≤ M),
    ∃ (H : ℕ) (hMH : M ≤ H) (g : Words P M → Words P H),
      M < H ∧ (∀ w, cut hMH (g w) = w) ∧
      age K (B.model.initialModel H) g =
        age K (B.model.initialModel M) (id : Words P M → Words P M) ∧
      ∀ x : Fin e → Words P M,
        (∀ j, cut hRM (x j) = eta j) →
        age K (B.model.initialModel M) x = age K (B.model.initialModel ell) W →
        κ ⟨H,g ∘ x⟩ = c

theorem exists_matrix {q : ℕ} (hh : Hereditary K) (hf : FreeClosed K)
    (hi : Function.Injective W)
    (κ : Tuple (P := P) (e := e) → Fin (q+1)) :
    ∃ (R : ℕ) (hR : ell ≤ R) (eta : Fin e → Words P R) (c : Fin (q+1)),
      (∀ j, cut hR (eta j) = W j) ∧
      age K (B.model.initialModel R) eta = age K (B.model.initialModel ell) W ∧
      Matrix B W κ eta c := by
  obtain ⟨r,eta,c,he,ha,hd⟩ := wordDenseMatrix B hh hf W hi q κ
  refine ⟨ell+r,Nat.le_add_right ell r,eta,c,he,ha,?_⟩
  intro M hRM
  obtain ⟨n,hn⟩ : ∃ n : ℕ, M = ell+n := ⟨M-ell,by omega⟩
  subst M
  have hrn : r ≤ n := by omega
  obtain ⟨H,hH,g,hcut,hage,hcol⟩ := hd n (n+1) hrn (Nat.lt_succ_self n)
  exact ⟨ell+H,Nat.add_le_add_left (Nat.le_of_lt hH) ell,g,
    Nat.add_lt_add_left hH ell,hcut,hage,hcol⟩

/-- Whole-level preliminary maps carry only the full labelled age.
Their target heights may already lie strictly above the previous
coding node. -/
structure FullMap (A : GoodPresentation K) (n : ℕ) where
  height : ℕ
  map : Words P n → Words P height
  injective : Function.Injective map
  age_eq : age K (A.model.initialModel n) (id : Words P n → Words P n) =
    age K (B.model.initialModel height) map

namespace FullMap

variable {B} {A : GoodPresentation K} {n : ℕ}

/-- A preliminary map becomes an actual row after a common zero
padding to a coding time of its distinguished word. -/
def codedRow (hh : Hereditary K) (hf : FreeClosed K)
    (f : FullMap B A n) {H : ℕ} (hH : f.height ≤ H)
    (hu : B.model.unary H = A.model.unary n)
    (hc : B.model.coding H = padded (n := H) (f.map (A.model.coding n))) :
    AgedRow A B n where
  height := H
  map := fun w => padded (n := H) (f.map w)
  injective := by
    intro x y he
    apply f.injective
    have hx : cut hH (padded (n := H) (f.map x)) = f.map x :=
      funext (padded_old hH (f.map x))
    have hy : cut hH (padded (n := H) (f.map y)) = f.map y :=
      funext (padded_old hH (f.map y))
    exact hx.symm.trans ((congrArg (cut hH) he).trans hy)
  age_eq := f.age_eq.trans
    (age_pad hh hf (B.model.initialModel H) hH (B.good H) f.map).symm
  coding_eq := hc.symm
  unary_eq := hu.symm

theorem codedRow_cut (hh : Hereditary K) (hf : FreeClosed K)
    (f : FullMap B A n) {H : ℕ} (hH : f.height ≤ H)
    (hu : B.model.unary H = A.model.unary n)
    (hc : B.model.coding H = padded (n := H) (f.map (A.model.coding n)))
    (w : Words P n) :
    cut hH ((f.codedRow hh hf hH hu hc).map w) = f.map w :=
  funext (padded_old hH (f.map w))

/-- Composition of a full preliminary age map with a whole-level
extension supplied by a matrix. -/
def extend (f : FullMap B A n) {H : ℕ} (hH : f.height ≤ H)
    (g : Words P f.height → Words P H)
    (hg : ∀ w, cut hH (g w) = w)
    (ha : age K (B.model.initialModel H) g =
      age K (B.model.initialModel f.height) (id : Words P f.height → Words P f.height)) :
    FullMap B A n where
  height := H
  map := g ∘ f.map
  injective := by
    intro x y h
    exact f.injective ((hg (f.map x)).symm.trans
      ((congrArg (cut hH) h).trans (hg (f.map y))))
  age_eq := f.age_eq.trans
    (age_family_pullback (B.model.initialModel H) (B.model.initialModel f.height)
      g id ha f.map).symm

end FullMap

/-- The invariant on a preliminary map at source level n.
Every descendant of an original root is already in the refined
cone. The target lower bound is retained as explicit data. -/
def ConeInvariant {n R : ℕ} (hn : ell ≤ n)
    (eta : Fin e → Words P R) (f : FullMap B B n) : Prop :=
  ∃ hR : R ≤ f.height, ∀ j w, cut hn w = W j →
    cut hR (f.map w) = eta j

def RowInvariant {n R : ℕ} (hn : ell ≤ n)
    (eta : Fin e → Words P R) (r : AgedRow B B n) : Prop :=
  ∃ hR : R ≤ r.height, ∀ j w, cut hn w = W j →
    cut hR (r.map w) = eta j

def RowDecision {q : ℕ} (χ : Tuple (P := P) (e := e) → Fin (q+1))
    (c : Fin (q+1)) {n : ℕ} (r : AgedRow B B n) : Prop :=
  ∀ x : Fin e → Words P n, Coded B W d u ⟨n,x⟩ →
    χ ⟨r.height,r.map ∘ x⟩ = c

theorem rowInvariant_of_cut {n R : ℕ} (hn : ell ≤ n)
    (eta : Fin e → Words P R) (f : FullMap B B n)
    (r : AgedRow B B n) (hfr : f.height ≤ r.height)
    (he : ∀ w, cut hfr (r.map w) = f.map w)
    (hInv : ConeInvariant B W hn eta f) :
    RowInvariant B W hn eta r := by
  obtain ⟨hR,h⟩ := hInv
  refine ⟨hR.trans hfr,?_⟩
  intro j w hw
  calc
    cut (hR.trans hfr) (r.map w) = cut hR (cut hfr (r.map w)) :=
      (cut_comp hR hfr _).symm
    _ = cut hR (f.map w) := congrArg (cut hR) (he w)
    _ = eta j := h j w hw

def totalColour {q : ℕ}
    (κ : {t : Tuple (P := P) (e := e) // Eligible B W t} → Fin (q+1)) :
    Tuple (P := P) (e := e) → Fin (q+1) := by
  classical
  exact fun t => if ht : Eligible B W t then κ ⟨t,ht⟩ else 0

/-- At a single source level, build a coding-preserving row
extending the entire preliminary age map. Every eligible original
tuple at this level receives the same colour in its image. -/
theorem decide_row {q : ℕ} (hh : Hereditary K) (hf : FreeClosed K)
    (hD : LeftDense B) (χ : Tuple (P := P) (e := e) → Fin (q+1))
    (κ : {t : Tuple (P := P) (e := e) // Eligible B W t} → Fin (q+1))
    (hSync : ∀ (m : ℕ) (J : Type) [Finite J] [Nonempty J]
      (f : J → Fin e → Words P m) (ht : ∀ j, Eligible B W ⟨m,f j⟩)
      (y : Words P m) (hy : ∀ j, f j d = y) (b : ℕ),
        ∃ N : ℕ, b ≤ N ∧ m ≤ N ∧ B.model.unary N = u ∧
          B.model.coding N = padded (n := N) y ∧
          ∀ j, Coded B W d u ⟨N,fun i => padded (n := N) (f j i)⟩ ∧
            χ ⟨N,fun i => padded (n := N) (f j i)⟩ = κ ⟨⟨m,f j⟩,ht j⟩)
    {R n : ℕ} (hR : ell ≤ R) (hn : ell ≤ n)
    (eta : Fin e → Words P R) (he : ∀ j, cut hR (eta j) = W j)
    (c : Fin (q+1))
    (hMat : Matrix B W (totalColour B W κ) eta c)
    (f : FullMap B B n) (hInv : ConeInvariant B W hn eta f) :
    ∃ (r : AgedRow B B n) (hfr : f.height ≤ r.height),
      (∀ w, cut hfr (r.map w) = f.map w) ∧
      RowInvariant B W hn eta r ∧ RowDecision B W d u χ c r := by
  classical
  let J := {x : Fin e → Words P n // Coded B W d u ⟨n,x⟩}
  letI : Finite J := inferInstance
  by_cases hJ : Nonempty J
  · letI : Nonempty J := hJ
    let x : J → Fin e → Words P n := Subtype.val
    let j0 : J := Classical.choice hJ
    have hu : B.model.unary n = u := j0.property.2.2
    obtain ⟨hM,hcones⟩ := hInv
    obtain ⟨H,hMH,g,hstrict,hcut,hage,hcolour⟩ := hMat f.height hM
    let F := f.extend hMH g hcut hage
    have hF (w : Words P n) : cut hMH (F.map w) = f.map w :=
      hcut (f.map w)
    let z : J → Fin e → Words P H := fun j => F.map ∘ x j
    have hxage (j : J) : age K (B.model.initialModel n) (x j) =
        age K (B.model.initialModel ell) W := j.property.1.2
    have hxcone (j : J) (i : Fin e) : cut hn (x j i) = W i := by
      obtain ⟨_,hh⟩ := j.property.1.1
      exact hh i
    have hfage (j : J) : age K (B.model.initialModel f.height) (f.map ∘ x j) =
        age K (B.model.initialModel ell) W :=
      (age_family_pullback _ _ id f.map f.age_eq (x j)).symm.trans (hxage j)
    have hzage (j : J) : age K (B.model.initialModel H) (z j) =
        age K (B.model.initialModel ell) W :=
      (age_family_pullback _ _ id F.map F.age_eq (x j)).symm.trans (hxage j)
    have hzcone (j : J) (i : Fin e) :
        cut ((hR.trans hM).trans hMH) (z j i) = W i := by
      calc
        cut ((hR.trans hM).trans hMH) (z j i) =
            cut hR (cut hM (cut hMH (F.map (x j i)))) :=
          (cut_comp (hR.trans hM) hMH _).symm.trans
            (cut_comp hR hM _).symm
        _ = cut hR (cut hM (f.map (x j i))) :=
          congrArg (fun w => cut hR (cut hM w)) (hF (x j i))
        _ = cut hR (eta i) := congrArg (cut hR) (hcones i _ (hxcone j i))
        _ = W i := he i
    have hz (j : J) : Eligible B W ⟨H,z j⟩ :=
      ⟨⟨(hR.trans hM).trans hMH,hzcone j⟩,hzage j⟩
    have hc (j : J) : κ ⟨⟨H,z j⟩,hz j⟩ = c := by
      have h := hcolour (f.map ∘ x j) (fun i => hcones i _ (hxcone j i)) (hfage j)
      change totalColour B W κ ⟨H,z j⟩ = c at h
      unfold totalColour at h
      rw [dif_pos (hz j)] at h
      exact h
    let y := F.map (B.model.coding n)
    have hy (j : J) : z j d = y := congrArg F.map j.property.2.1
    obtain ⟨N,_,hHN,huN,hcode,hχ⟩ := hSync H J z hz y hy H
    let r := F.codedRow hh hf hHN (huN.trans hu.symm) hcode
    have hfr : f.height ≤ r.height := hMH.trans hHN
    have hre (w : Words P n) : cut hfr (r.map w) = f.map w := by
      calc
        cut hfr (r.map w) = cut hMH (cut hHN (r.map w)) :=
          (cut_comp hMH hHN _).symm
        _ = cut hMH (F.map w) :=
          congrArg (cut hMH) (F.codedRow_cut hh hf hHN (huN.trans hu.symm) hcode w)
        _ = f.map w := hF w
    refine ⟨r,hfr,hre,rowInvariant_of_cut B W hn eta f r hfr hre
      ⟨hM,hcones⟩,?_⟩
    intro a ha
    let j : J := ⟨a,ha⟩
    exact (hχ j).2.trans (hc j)
  · obtain ⟨r,hfr,_,he'⟩ := realize_fullMap hh hf B B hD f.map f.injective f.age_eq f.height
    have hre (w : Words P n) : cut hfr (r.map w) = f.map w := by
      rw [he' w]
      exact funext (padded_old hfr (f.map w))
    refine ⟨r,hfr,hre,rowInvariant_of_cut B W hn eta f r hfr hre hInv,?_⟩
    intro a ha
    exact (hJ ⟨⟨a,ha⟩⟩).elim

end
end AxiomatizedMilliken.Aged.RelativeStage
