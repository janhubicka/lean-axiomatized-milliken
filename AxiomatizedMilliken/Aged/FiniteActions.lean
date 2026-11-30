import AxiomatizedMilliken.Aged.ProtectedFusion
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Finite.Basic

/-!
# The action on intrinsic finite aged prefixes

A bounded prefix has finitely many possibilities because the full
word alphabets are finite, each target height is bounded, and the
rows contain no additional non-propositional witness data. The
postcomposition action is compatible with truncation and fixes
any prefix whose range lies in the fixed initial segment.
-/

namespace AxiomatizedMilliken.Aged
noncomputable section

variable {P : Palette} {K : ModelClass P}
variable {A B C D : GoodPresentation K}

namespace AgedPrefix
variable {k : ℕ}

def post (f : AgedPrefix A B k) (g : AgedEmbedding B C) : AgedPrefix A C k where
  row n hn := (f.row n hn).comp (g.row (f.row n hn).height)
  adjacent n hn := g.post_compatible _ _ (f.adjacent n hn)

theorem post_assoc (f : AgedPrefix A B k)
    (g : AgedEmbedding B C) (h : AgedEmbedding C D) :
    (f.post g).post h = f.post (h.comp g) := by
  apply ext_rows
  intro n hn
  exact AgedEmbedding.row_comp_assoc (f.row n hn) (g.row (f.row n hn).height)
    (h.row (g.row (f.row n hn).height).height)

theorem post_identity (f : AgedPrefix A B k) :
    f.post (AgedEmbedding.identity B) = f := by
  apply ext_rows
  intro n hn
  exact AgedEmbedding.row_comp_id_target (f.row n hn)

theorem post_restrict (f : AgedPrefix A B k) (g : AgedEmbedding B C)
    {j : ℕ} (hj : j ≤ k) :
    (f.post g).restrict hj = (f.restrict hj).post g := rfl

/-- This bound is zero for the empty prefix. For nonempty prefixes
it is the maximum of the target heights. -/
def maxHeight (f : AgedPrefix A B k) : ℕ :=
  Finset.univ.sup (fun i : Fin k => (f.row i.val i.isLt).height)

theorem height_le_max (f : AgedPrefix A B k) {i : ℕ} (hi : i < k) :
    (f.row i hi).height ≤ f.maxHeight :=
  Finset.le_sup (f := fun j : Fin k => (f.row j.val j.isLt).height)
    (Finset.mem_univ (⟨i,hi⟩ : Fin k))

theorem post_fixed (f : AgedPrefix A B k) (g : AgedEmbedding B B)
    {N : ℕ} (hf : f.maxHeight ≤ N) (hg : g.FixedThrough N) :
    f.post g = f := by
  apply ext_rows
  intro n hn
  change (f.row n hn).comp (g.row (f.row n hn).height) = f.row n hn
  rw [hg _ ((f.height_le_max hn).trans hf)]
  exact AgedEmbedding.row_comp_id_target (f.row n hn)

theorem empty_unique (f g : AgedPrefix A B 0) : f = g := by
  apply ext_rows
  intro n hn
  exact (Nat.not_lt_zero _ hn).elim

/-- The codes of bounded rows carry only a height in Fin (N+1)
and a function between two finite word levels. -/
abbrev BoundedRowCode (P : Palette) (n N : ℕ) :=
  Σ j : Fin (N+1), Words P n → Words P j.val

def boundedCode (N : ℕ) (f : {f : AgedPrefix A B k // f.maxHeight ≤ N}) :
    (i : Fin k) → BoundedRowCode (P := P) i.val N :=
  fun i => ⟨⟨(f.val.row i.val i.isLt).height,
    Nat.lt_succ_of_le ((f.val.height_le_max i.isLt).trans f.property)⟩,
    (f.val.row i.val i.isLt).map⟩

theorem row_eq_of_code {n N : ℕ} (r s : AgedRow A B n)
    (hr : r.height ≤ N) (hs : s.height ≤ N)
    (he : (⟨⟨r.height,Nat.lt_succ_of_le hr⟩,r.map⟩ :
      BoundedRowCode (P := P) n N) = ⟨⟨s.height,Nat.lt_succ_of_le hs⟩,s.map⟩) :
    r = s := by
  have hh : r.height = s.height := congrArg (fun z : BoundedRowCode (P := P) n N =>
    z.1.val) he
  cases r with
  | mk h f hi ha hc hu =>
    cases s with
    | mk h' g hj hb hd hv =>
      change h = h' at hh
      subst h'
      have hm : f = g := eq_of_heq (Sigma.mk.inj he).2
      subst g
      rfl

theorem boundedCode_injective (N : ℕ) :
    Function.Injective (boundedCode (A := A) (B := B) (k := k) N) := by
  intro f g he
  apply Subtype.ext
  apply ext_rows
  intro i hi
  exact row_eq_of_code (f.val.row i hi) (g.val.row i hi)
    ((f.val.height_le_max hi).trans f.property)
    ((g.val.height_le_max hi).trans g.property)
    (congrFun he ⟨i,hi⟩)

theorem bounded_finite (N : ℕ) :
    Set.Finite {f : AgedPrefix A B k | f.maxHeight ≤ N} := by
  let S : Set (AgedPrefix A B k) := {f | f.maxHeight ≤ N}
  change S.Finite
  letI : Finite S :=
    Finite.of_injective (boundedCode (A := A) (B := B) (k := k) N)
      (boundedCode_injective (A := A) (B := B) (k := k) N)
  exact Set.toFinite S

theorem exactHeight_finite (N : ℕ) :
    Set.Finite {f : AgedPrefix A B k | f.maxHeight = N} :=
  (bounded_finite (A := A) (B := B) (k := k) N).subset (fun f hf => le_of_eq hf)

end AgedPrefix
end
end AxiomatizedMilliken.Aged
