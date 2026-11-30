import AxiomatizedMilliken.Aged.AgedRows

/-!
# Protected fusion of aged maps

Compose on the right, as in the appendix's fusion lemma.
For a sequence h_N fixing every row through N, the row at source
height n in any finite product stabilizes after n+1 factors.
The limit is an actual aged embedding, not just a strong map:
its adjacent rows agree with rows of one common finite aged product.

The same construction at every starting index gives the protected
tail factorization. It is the factorization, rather than mere
pointwise convergence, that is used in the finite-height induction.
-/

namespace AxiomatizedMilliken.Aged.AgedEmbedding
noncomputable section

variable {P : Palette} {K : ModelClass P}
variable {A B C D : GoodPresentation K}

@[ext] theorem ext_rows {f g : AgedEmbedding A B}
    (he : ∀ n, f.row n = g.row n) : f = g := by
  cases f
  cases g
  congr
  exact funext he

theorem row_comp_assoc {n : ℕ} (r : AgedRow A B n)
    (s : AgedRow B C r.height) (t : AgedRow C D s.height) :
    (r.comp s).comp t = r.comp (s.comp t) := rfl

theorem row_comp_id_source {n : ℕ} (r : AgedRow A B n) :
    (AgedRow.identity A n).comp r = r := by
  cases r
  rfl

theorem row_comp_id_target {n : ℕ} (r : AgedRow A B n) :
    r.comp (AgedRow.identity B r.height) = r := by
  cases r
  rfl

theorem comp_assoc (h : AgedEmbedding C D) (g : AgedEmbedding B C)
    (f : AgedEmbedding A B) : (h.comp g).comp f = h.comp (g.comp f) := by
  apply ext_rows
  intro n
  exact (row_comp_assoc (f.row n) (g.row (f.row n).height)
    (h.row (g.row (f.row n).height).height)).symm

theorem comp_id_source (f : AgedEmbedding A B) :
    f.comp (identity A) = f := by
  apply ext_rows
  intro n
  exact row_comp_id_source (f.row n)

theorem comp_id_target (f : AgedEmbedding A B) :
    (identity B).comp f = f := by
  apply ext_rows
  intro n
  exact row_comp_id_target (f.row n)

/-- Literal fixation of all source rows up to and including n. -/
def FixedThrough (f : AgedEmbedding A A) (n : ℕ) : Prop :=
  ∀ j ≤ n, f.row j = AgedRow.identity A j

theorem fixed_wordMap {f : AgedEmbedding A A} {n : ℕ}
    (hf : f.FixedThrough n) (w : Σ j : ℕ, Words P j) (hw : w.1 ≤ n) :
    f.wordMap w = w := by
  rcases w with ⟨j,u⟩
  change (⟨(f.row j).height,(f.row j).map u⟩ : Σ i : ℕ, Words P i) = ⟨j,u⟩
  rw [hf j hw]
  rfl

theorem identity_fixed (A : GoodPresentation K) (n : ℕ) :
    (identity A).FixedThrough n :=
  fun _ _ => rfl

theorem comp_row_of_fixed {f : AgedEmbedding A B}
    {g : AgedEmbedding A A} {n : ℕ} (hg : g.row n = AgedRow.identity A n) :
    (f.comp g).row n = f.row n := by
  change (g.row n).comp (f.row (g.row n).height) = f.row n
  rw [hg]
  exact row_comp_id_source (f.row n)

theorem fixed_comp {f g : AgedEmbedding A A} {n : ℕ}
    (hf : f.FixedThrough n) (hg : g.FixedThrough n) :
    (f.comp g).FixedThrough n := by
  intro j hj
  exact (comp_row_of_fixed (f := f) (hg j hj)).trans (hf j hj)

variable (h : ℕ → AgedEmbedding A A)

/-- The product of the k factors starting at N, in the order
h_N ∘ ... ∘ h_(N+k-1). -/
def products (N : ℕ) : ℕ → AgedEmbedding A A
  | 0 => identity A
  | k+1 => (products N k).comp (h (N+k))

theorem products_split (N k l : ℕ) :
    products h N (k+l) =
      (products h N k).comp (products h (N+k) l) := by
  induction l with
  | zero =>
      change products h N k = (products h N k).comp (identity A)
      exact (comp_id_source _).symm
  | succ l ih =>
      change (products h N (k+l)).comp (h (N+(k+l))) =
        (products h N k).comp
          ((products h (N+k) l).comp (h (N+k+l)))
      rw [ih,Nat.add_assoc N k l]
      exact comp_assoc _ _ _

variable (hp : ∀ N, (h N).FixedThrough N)
include hp

theorem products_fixed (N k : ℕ) :
    (products h N k).FixedThrough N := by
  induction k with
  | zero => exact identity_fixed A N
  | succ k ih =>
      exact fixed_comp ih
        (fun j hj => hp (N+k) j (hj.trans (Nat.le_add_right N k)))

theorem products_row_step (N k n : ℕ) (hn : n ≤ N+k) :
    (products h N (k+1)).row n = (products h N k).row n :=
  comp_row_of_fixed (hp (N+k) n hn)

theorem products_row_stable {N k l n : ℕ} (hkl : k ≤ l)
    (hn : n ≤ N+k) :
    (products h N l).row n = (products h N k).row n := by
  induction l with
  | zero =>
      have he : k = 0 := Nat.eq_zero_of_le_zero hkl
      subst k
      rfl
  | succ l ih =>
      by_cases he : k = l+1
      · subst k
        rfl
      · have hle : k ≤ l := by omega
        have hn' : n ≤ N+l := hn.trans (Nat.add_le_add_left hle N)
        exact (products_row_step h hp N l n hn').trans (ih hle)

/-- The limit at starting index N. The row n+1 comes from product
length n+2. For its compatibility with row n, the latter can be
taken from the very same product by protection. -/
def tailLimit (N : ℕ) : AgedEmbedding A A where
  row n := (products h N (n+1)).row n
  adjacent n := by
    have he : (products h N (n+2)).row n =
        (products h N (n+1)).row n :=
      products_row_step h hp N (n+1) n (by omega)
    rw [← he]
    exact (products h N (n+2)).adjacent n

theorem tailLimit_row (N n k : ℕ) (hk : n+1 ≤ k) :
    (tailLimit h hp N).row n = (products h N k).row n := by
  exact (products_row_stable h hp (N := N) (n := n) hk (by omega)).symm

theorem tailLimit_fixed (N : ℕ) :
    (tailLimit h hp N).FixedThrough N := by
  intro n hn
  exact products_fixed h hp N (n+1) n hn

abbrev fusionLimit : AgedEmbedding A A := tailLimit h hp 0

/-- Every sufficiently long finite product agrees exactly with the
limit on the indicated source row. -/
theorem fusionLimit_eventually (n : ℕ) :
    ∀ k ≥ n+1, (products h 0 k).row n = (fusionLimit h hp).row n :=
  fun k hk => (tailLimit_row h hp 0 n k hk).symm

/-- The protected tail factorization for the actual aged map.
The suffix fixes every row through the cut N, which is essential
when precomposing an extension with that suffix. -/
theorem fusion_factor (N : ℕ) :
    fusionLimit h hp = (products h 0 N).comp (tailLimit h hp N) := by
  apply ext_rows
  intro n
  have hlong : n+1 ≤ N+(n+1) := by omega
  calc
    (fusionLimit h hp).row n = (products h 0 (N+(n+1))).row n :=
      tailLimit_row h hp 0 n _ hlong
    _ = ((products h 0 N).comp (products h (0+N) (n+1))).row n :=
      congrArg (fun f : AgedEmbedding A A => f.row n)
        (products_split h 0 N (n+1))
    _ = ((products h 0 N).comp (tailLimit h hp N)).row n := by
      rw [Nat.zero_add]
      rfl

theorem fusion_tail (N : ℕ) :
    ∃ U : AgedEmbedding A A,
      U.FixedThrough N ∧ fusionLimit h hp = (products h 0 N).comp U :=
  ⟨tailLimit h hp N,tailLimit_fixed h hp N,fusion_factor h hp N⟩

/-- The pointwise statement on actual sigma words, in addition to
the stronger row-level factorization. -/
theorem fusion_wordMap_eventually (w : Σ n : ℕ, Words P n) :
    ∀ k ≥ w.1+1,
      (products h 0 k).wordMap w = (fusionLimit h hp).wordMap w := by
  intro k hk
  rcases w with ⟨n,u⟩
  exact congrArg (fun r : AgedRow A A n =>
    (⟨r.height,r.map u⟩ : Σ i : ℕ, Words P i))
    (fusionLimit_eventually h hp n k hk)

end
end AxiomatizedMilliken.Aged.AgedEmbedding
