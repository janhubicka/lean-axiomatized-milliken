import AxiomatizedMilliken.ShapeSafety
import AxiomatizedMilliken.MillikenMain
import Mathlib.Topology.Constructions

/-!
# The shape-compatible closed Ramsey monoid

The finite colorings are literally colorings of restricted maps,
not colorings of trees with chosen infinite completions. Finite
rigidity proves that the transferred coloring is independent of
the completion. Relative Milliken then gives a homogeneous map
fixing the prescribed full source prefix.
-/

namespace AxiomatizedMilliken.Shape
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.SingleTree
noncomputable section

variable {S : System 1} {α : Type} (L : Labelling (T S) α)

def canonicalMaps : Set (T S → T S) :=
  Set.range L.ambientParam

def safeMaps : Set (T S → T S) :=
  Set.range (param L)

theorem identity_mem : id ∈ safeMaps L := by
  refine ⟨S.identitySafeStrong,?_⟩
  funext x
  exact L.ambientParam_identity x

theorem safeMaps_comp (hp : PreservesBoring L) {f g : T S → T S}
    (hf : f ∈ safeMaps L) (hg : g ∈ safeMaps L) : f ∘ g ∈ safeMaps L := by
  obtain ⟨R,rfl⟩ := hf
  obtain ⟨Q,rfl⟩ := hg
  exact ⟨imageSafe L hp R Q,param_imageSafe L hp R Q⟩

def shapeMonoid (hp : PreservesBoring L) : Submonoid (Function.End (T S)) where
  carrier := safeMaps L
  one_mem' := identity_mem L
  mul_mem' := fun hf hg => safeMaps_comp L hp hf hg

/-- Fix the first n full source levels pointwise. -/
def Fixed (R : S.SafeStrong) (n : ℕ) : Prop :=
  ∀ x : T S, (T S).level x < n → param L R x = x

theorem fixed_iff_prefix (R : S.SafeStrong) (n : ℕ) :
    Fixed L R n ↔ r n (R.strong 0) = r n (S.identitySafeStrong.strong 0) := by
  rw [L.ambientParam_prefix_eq_iff]
  constructor
  · intro h x hx
    exact (h x hx).trans (L.ambientParam_identity x).symm
  · intro h x hx
    exact (h x hx).trans (L.ambientParam_identity x)

abbrev Domain (S : System 1) (m : ℕ) := {x : T S // (T S).level x < m}

/-- The exact finite restrictions occurring in the manuscript. -/
def Approx (n k : ℕ) :=
  {a : Domain S (n+k) → T S //
    ∃ R : S.SafeStrong, Fixed L R n ∧ a = fun x => param L R x.val}

def mkApprox (n k : ℕ) (R : S.SafeStrong) (hR : Fixed L R n) : Approx L n k :=
  ⟨fun x => param L R x.val,⟨R,hR,rfl⟩⟩

theorem image_fixed (hp : PreservesBoring L) (n : ℕ) (R Q : S.SafeStrong)
    (hR : Fixed L R n) (hQ : Fixed L Q n) :
    Fixed L (imageSafe L hp R Q) n := by
  intro x hx
  rw [param_imageSafe L hp R Q]
  change param L R (param L Q x) = x
  rw [hQ x hx,hR x hx]

def composeApprox (hp : PreservesBoring L) (n k : ℕ)
    (R : S.SafeStrong) (hR : Fixed L R n) (a : Approx L n k) :
    Approx L n k := by
  refine ⟨fun x => param L R (a.val x),?_⟩
  obtain ⟨Q,hQ,he⟩ := a.property
  refine ⟨imageSafe L hp R Q,image_fixed L hp n R Q hR hQ,?_⟩
  funext x
  rw [param_imageSafe L hp R Q]
  change param L R (a.val x) = param L R (param L Q x.val)
  rw [he]

theorem composeApprox_mk (hp : PreservesBoring L) (n k : ℕ)
    (R Q : S.SafeStrong) (hR : Fixed L R n) (hQ : Fixed L Q n) :
    composeApprox L hp n k R hR (mkApprox L n k Q hQ) =
      mkApprox L n k (imageSafe L hp R Q) (image_fixed L hp n R Q hR hQ) := by
  apply Subtype.ext
  funext x
  change param L R (param L Q x.val) = param L (imageSafe L hp R Q) x.val
  rw [param_imageSafe L hp R Q]
  rfl

/-- Transfer the coloring to intrinsic finite approximations.
The unused color on incompatible prefixes is immaterial. -/
def transferColour (n k q : ℕ) (colour : Approx L n k → Fin (q+1))
    (b : FiniteBoringApprox S (n+k)) : Fin (q+1) := by
  classical
  exact if h : Fixed L (realize S b) n then
    colour (mkApprox L n k (realize S b) h) else 0

theorem transferColour_ofSafe (n k q : ℕ) (colour : Approx L n k → Fin (q+1))
    (R : S.SafeStrong) (hR : Fixed L R n) :
    transferColour L n k q colour (ofSafe S R (n+k)) =
      colour (mkApprox L n k R hR) := by
  classical
  let b := ofSafe S R (n+k)
  let Q := realize S b
  have he : r (n+k) (Q.strong 0) = r (n+k) (R.strong 0) :=
    FiniteApprox.ext_carrier (realize_prefix S b)
  have hagree := L.ambientParam_prefix_congr (Q.strong 0) (R.strong 0) (n+k) he
  have hQ : Fixed L Q n := by
    intro x hx
    exact (hagree x (by omega)).trans (hR x hx)
  unfold transferColour
  rw [dif_pos hQ]
  congr 1
  apply Subtype.ext
  funext x
  exact hagree x.val x.property

/-- Relative Ramsey theorem for actual finite canonical maps,
including n=0 and k=0. -/
theorem shapeRamsey (hp : PreservesBoring L) (n k q : ℕ)
    (colour : Approx L n k → Fin (q+1)) :
    ∃ (R : S.SafeStrong) (hR : Fixed L R n) (c : Fin (q+1)),
      ∀ a : Approx L n k, colour (composeApprox L hp n k R hR a) = c := by
  obtain ⟨R,hRA,hprefix,c,hcol⟩ :=
    fixedStemMilliken S (n+k) n q (by omega) S.identitySafeStrong
      (transferColour L n k q colour)
  have hR : Fixed L R n := (fixed_iff_prefix L R n).mpr hprefix
  refine ⟨R,hR,c,?_⟩
  intro a
  obtain ⟨Q,hQ,he⟩ := a.property
  have ha : a = mkApprox L n k Q hQ := Subtype.ext he
  subst a
  let P := imageSafe L hp R Q
  have hP : Fixed L P n := image_fixed L hp n R Q hR hQ
  have htr : trunc S (ofSafe S P (n+k)) n =
      ofSafe S S.identitySafeStrong n := by
    rw [trunc_ofSafe S P (by omega : n ≤ n+k)]
    apply finiteBoringApprox_ext S
    exact congrArg FiniteApprox.carrier ((fixed_iff_prefix L P n).mp hP)
  have hsub : (ofSafe S P (n+k)).val.carrier ⊆ (R.strong 0).carrier := by
    change (P.strong 0).initialPart (n+k) ⊆ (R.strong 0).carrier
    apply ((P.strong 0).initialPart_subset (n+k)).trans
    rintro _ ⟨x,hx,rfl⟩
    exact L.ambientParam_mem (R.strong 0) x
  have hc := hcol (ofSafe S P (n+k)) htr hsub
  rw [transferColour_ofSafe L n k q colour P hP] at hc
  rw [composeApprox_mk L hp n k R Q hR hQ]
  exact hc

/-- In the ordinary canonical-map space, safety is determined by
finite restrictions. This is the exact relative closedness criterion. -/
theorem safe_of_approximable (R : StrongSubtree (T S))
    (h : ∀ k, ∃ Q : S.SafeStrong, ∀ x : T S, (T S).level x < k →
      L.ambientParam R x = param L Q x) :
    L.ambientParam R ∈ safeMaps L := by
  have hprefix (k : ℕ) : SafePrefix S R k := by
    obtain ⟨Q,hQ⟩ := h k
    have he := (L.ambientParam_prefix_eq_iff R (Q.strong 0) k).mpr hQ
    exact (safePrefix_congr S (congrArg FiniteApprox.carrier he)).mpr
      (safePrefix_of_safe S Q k)
  let Q : S.SafeStrong := {
    levels := R.levels
    strict := R.levels_strictMono
    strong := singleRows S R
    synchronized := singleRows_levels S R
    root_boring := by
      rw [selected_singleRows S R]
      exact (hprefix 1).1 (by omega)
    gaps_boring := by
      intro j
      rw [selected_singleRows S R]
      exact (hprefix (j+2)).2 j (by omega) }
  exact ⟨Q,rfl⟩

def prefixClosure : Set (T S → T S) :=
  {f | ∀ k, ∃ Q : S.SafeStrong, ∀ x : T S, (T S).level x < k →
    f x = param L Q x}

theorem safeMaps_eq_inter :
    safeMaps L = canonicalMaps L ∩ prefixClosure L := by
  ext f
  constructor
  · rintro ⟨R,rfl⟩
    exact ⟨⟨R.strong 0,rfl⟩,fun k => ⟨R,fun _ _ => rfl⟩⟩
  · rintro ⟨⟨R,rfl⟩,hR⟩
    exact safe_of_approximable L R hR

section Topology
local instance : TopologicalSpace (T S) := ⊥
local instance : DiscreteTopology (T S) := ⟨rfl⟩
local instance : TopologicalSpace (T S → T S) := Pi.topologicalSpace

/-- Finite prefix cylinders are genuine basic product neighborhoods,
since every finite-height ambient prefix is finite. -/
theorem prefixClosure_closed : IsClosed (prefixClosure L) := by
  classical
  rw [← isOpen_compl_iff,isOpen_pi_iff]
  intro f hf
  have hf' : ¬ ∀ k, ∃ Q : S.SafeStrong, ∀ x : T S, (T S).level x < k →
      f x = param L Q x := hf
  have hbad : ∃ k, ¬ ∃ Q : S.SafeStrong, ∀ x : T S,
      (T S).level x < k → f x = param L Q x := by
    by_contra hn
    apply hf'
    intro k
    by_contra hk
    exact hn ⟨k,hk⟩
  obtain ⟨k,hk⟩ := hbad
  let I := ((identityStrongSubtree (T S)).initialPart_finite k).toFinset
  have hI (x : T S) (hx : (T S).level x < k) : x ∈ I := by
    change x ∈ ((identityStrongSubtree (T S)).initialPart_finite k).toFinset
    exact ((identityStrongSubtree (T S)).initialPart_finite k).mem_toFinset.mpr
      ⟨Set.mem_univ _,(T S).level x,hx,rfl⟩
  refine ⟨I,fun x => {f x},?_,?_⟩
  · intro x hx
    exact ⟨isOpen_discrete _,by simp⟩
  · intro g hg hgood
    obtain ⟨Q,hQ⟩ := hgood k
    apply hk
    refine ⟨Q,?_⟩
    intro x hx
    have he : g x = f x := hg x (hI x hx)
    exact he.symm.trans (hQ x hx)

/-- Closed relative to the canonical strong self-embeddings,
with the ordinary product topology on maps into a discrete tree. -/
theorem safeMaps_relativelyClosed :
    ∃ C : Set (T S → T S), IsClosed C ∧
      safeMaps L = canonicalMaps L ∩ C :=
  ⟨prefixClosure L,prefixClosure_closed L,safeMaps_eq_inter L⟩

end Topology
end
end AxiomatizedMilliken.Shape
