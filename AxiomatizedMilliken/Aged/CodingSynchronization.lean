import AxiomatizedMilliken.Aged.LeftDenseLimit
import AxiomatizedMilliken.Aged.ZeroRays

/-!
# Actual coding synchronization on labelled-age tuples

Use a tuple of eventually-zero infinite rays as the test index.
Its distinguished ray is the key. Only keys realized by an
eligible tuple occur. Left-density and the singleton test give
unbounded coding times for each key. At sufficiently late times,
the entire tuple still has its prescribed age, by free amalgamation
with zero padding. The independently checked keyed_agreement
theorem supplies all simultaneous colour decisions.

The colouring is total on the sigma of finite word tuples;
only its restriction to coding tuples is used. This is equivalent
to the partial colouring in the manuscript by arbitrary extension.
-/

namespace AxiomatizedMilliken.Aged.CodingSynchronization
open Model
open Synchronization
noncomputable section

variable {P : Palette} {K : ModelClass P}
variable {I : Type} [Finite I]
variable (A : GoodPresentation K) {ell : ℕ} (W : I → Words P ell)
variable (d : I) (u : P.Unary)

def Eligible (t : ZeroRays.FiniteTuple I P.Binary) : Prop :=
  (∃ h : ell ≤ t.1, ∀ i, Aged.cut h (t.2 i) = W i) ∧
    age K (A.model.initialModel t.1) t.2 = age K (A.model.initialModel ell) W

def Coded (t : ZeroRays.FiniteTuple I P.Binary) : Prop :=
  Eligible A W t ∧ t.2 d = A.model.coding t.1 ∧ A.model.unary t.1 = u

/-- The singleton age test transfers admissibility of the
prescribed unary colour to the distinguished word of any
eligible tuple. -/
theorem eligible_allowed (hh : Hereditary K)
    (hW : Allowed (K := K) (A.model.initialModel ell) u (W d))
    (t : ZeroRays.FiniteTuple I P.Binary) (ht : Eligible A W t) :
    Allowed (K := K) (A.model.initialModel t.1) u (t.2 d) := by
  exact ((age_eq_iff K hh (A.model.initialModel t.1) (A.model.initialModel ell)
    t.2 W).mp ht.2 (singleton u) (fun _ : Unit => d)).mpr hW

/-- Every common zero extension stays in the same cone and has
exactly the prescribed labelled age. -/
theorem eligible_pad (hh : Hereditary K) (hf : FreeClosed K)
    {m n : ℕ} (hmn : m ≤ n) (f : I → Words P m)
    (ht : Eligible A W ⟨m,f⟩) :
    Eligible A W ⟨n,fun i => padded (n := n) (f i)⟩ := by
  obtain ⟨⟨hl,he⟩,ha⟩ := ht
  have hp (i : I) : Aged.cut hmn (padded (n := n) (f i)) = f i := by
    funext j
    exact padded_old hmn (f i) j
  refine ⟨⟨hl.trans hmn,?_⟩,?_⟩
  · intro i
    calc
      Aged.cut (hl.trans hmn) (padded (n := n) (f i)) =
          Aged.cut hl (Aged.cut hmn (padded (n := n) (f i))) :=
        (Aged.cut_comp hl hmn _).symm
      _ = Aged.cut hl (f i) := congrArg (Aged.cut hl) (hp i)
      _ = W i := he i
  exact (age_pad hh hf (A.model.initialModel n) hmn (A.good n) f).trans ha

abbrev RayIndex := ZeroRays.AdmissibleRays P.zero (Eligible A W)

def index (t : {t : ZeroRays.FiniteTuple I P.Binary // Eligible A W t}) :
    RayIndex A W :=
  ZeroRays.index P.zero (Eligible A W) t.val t.property

def Key := Set.range (fun x : RayIndex A W => x.val d)

def key (x : RayIndex A W) : Key A W d := ⟨x.val d,⟨x,rfl⟩⟩

def times (z : Key A W d) : Set ℕ :=
  {n | A.model.unary n = u ∧ A.model.coding n = fun i => z.val i.val}

def rayPrefix (x : RayIndex A W) (n : ℕ) : ZeroRays.FiniteTuple I P.Binary :=
  ⟨n,fun i j => x.val i j.val⟩

theorem rayPrefix_index (t : {t : ZeroRays.FiniteTuple I P.Binary // Eligible A W t})
    (n : ℕ) :
    rayPrefix A W (index A W t) n =
      ⟨n,fun i => padded (n := n) (t.val.2 i)⟩ := rfl

/-- Left-density realizes each key arbitrarily late. There is no
assumption that an arbitrary infinite branch is a coding ray. -/
theorem times_unbounded (hh : Hereditary K) (hD : LeftDense A)
    (hW : Allowed (K := K) (A.model.initialModel ell) u (W d))
    (z : Key A W d) : Unbounded (times A W d u z) := by
  obtain ⟨x,hx⟩ := z.property
  obtain ⟨t,ht⟩ := x.property
  have hallow := eligible_allowed A W d u hh hW t.val t.property
  intro B
  obtain ⟨n,hB,hmn,hu,hcode⟩ :=
    hD t.val.1 u (t.val.2 d) hallow B
  have hRay : ZeroRays.ray P.zero (t.val.2 d) = z.val :=
    (congrFun ht d).trans hx
  refine ⟨n,⟨hu,?_⟩,hB⟩
  exact hcode.trans (congrArg (fun r : ℕ → P.Binary =>
    fun i : Fin n => r i.val) hRay)

/-- Beyond a representative tuple's finite height, its prefix
at every coding time is an eligible coded tuple. -/
theorem eventually_coded (hh : Hereditary K) (hf : FreeClosed K)
    (x : RayIndex A W) :
    ∃ b : ℕ, ∀ n, b ≤ n → n ∈ times A W d u (key A W d x) →
      Coded A W d u (rayPrefix A W x n) := by
  obtain ⟨t,ht⟩ := x.property
  have he : index A W t = x := Subtype.ext ht
  refine ⟨t.val.1,?_⟩
  intro n hn htime
  change A.model.unary n = u ∧ A.model.coding n = (fun i : Fin n => x.val d i.val) at htime
  refine ⟨?_,htime.2.symm,htime.1⟩
  rw [← he,rayPrefix_index]
  exact eligible_pad A W hh hf hn t.val.2 t.property

/-- The actual coding-synchronization lemma. The conclusion is
slightly stronger than the monochromatic version: it realizes
each member's assigned colour, even if these colours differ.
The finite family is nonempty so its shared distinguished
word determines a realized key. -/
theorem synchronize (hh : Hereditary K) (hf : FreeClosed K)
    (hD : LeftDense A)
    (hW : Allowed (K := K) (A.model.initialModel ell) u (W d))
    (q : ℕ) (χ : ZeroRays.FiniteTuple I P.Binary → Fin (q+1)) :
    ∃ κ : {t : ZeroRays.FiniteTuple I P.Binary // Eligible A W t} → Fin (q+1),
      (∀ {m n : ℕ} (h : m ≤ n) (f : I → Words P m)
        (ht : Eligible A W ⟨m,f⟩),
        κ ⟨⟨n,fun i => padded (n := n) (f i)⟩,
          eligible_pad A W hh hf h f ht⟩ = κ ⟨⟨m,f⟩,ht⟩) ∧
      (∀ (m : ℕ) (J : Type) [Finite J] [Nonempty J]
        (f : J → I → Words P m)
        (ht : ∀ j, Eligible A W ⟨m,f j⟩)
        (y : Words P m) (hy : ∀ j, f j d = y) (B : ℕ),
        ∃ N : ℕ, B ≤ N ∧ m ≤ N ∧ A.model.unary N = u ∧
          A.model.coding N = padded (n := N) y ∧
          ∀ j, Coded A W d u ⟨N,fun i => padded (n := N) (f j i)⟩ ∧
            χ ⟨N,fun i => padded (n := N) (f j i)⟩ = κ ⟨⟨m,f j⟩,ht j⟩) := by
  classical
  letI : Countable (RayIndex A W) :=
    (ZeroRays.countable_admissible P.zero (Eligible A W)).to_subtype
  obtain ⟨kr,hkr⟩ := keyed_agreement q (key A W d) (times A W d u)
    (times_unbounded A W d u hh hD hW)
    (fun x n => Coded A W d u (rayPrefix A W x n))
    (fun x n => χ (rayPrefix A W x n))
    (eventually_coded A W d u hh hf)
  refine ⟨fun t => kr (index A W t),?_,?_⟩
  · intro m n h f ht
    exact ZeroRays.colour_extend P.zero (Eligible A W) kr h f ht
      (eligible_pad A W hh hf h f ht)
  · intro m J _ hJ f ht y hy B
    let j0 : J := Classical.choice hJ
    let ix : J → RayIndex A W := fun j => index A W ⟨⟨m,f j⟩,ht j⟩
    let z := key A W d (ix j0)
    have hz (j : J) : key A W d (ix j) = z := by
      apply Subtype.ext
      change ZeroRays.ray P.zero (f j d) = ZeroRays.ray P.zero (f j0 d)
      rw [hy j,hy j0]
    obtain ⟨N,hN,hbig,hcol⟩ := hkr J ix z hz (max B m)
    have hzy : z.val = ZeroRays.ray P.zero y := by
      change ZeroRays.ray P.zero (f j0 d) = _
      rw [hy j0]
    have hcode : A.model.coding N = padded (n := N) y :=
      hN.2.trans (congrArg (fun r : ℕ → P.Binary => fun i : Fin N => r i.val) hzy)
    refine ⟨N,(le_max_left _ _).trans hbig,(le_max_right _ _).trans hbig,
      hN.1,hcode,?_⟩
    intro j
    exact hcol j

end
end AxiomatizedMilliken.Aged.CodingSynchronization
