import AxiomatizedMilliken.Aged.AgeCertificate

/-!
# Aged embeddings as coherent full-level rows

The source and target are actual good enumerated presentations.
A row records a target height, the full source-level map, its
injectivity, labelled-age equality, and the coding-node and unary
colour requirements. Adjacent rows must agree on the mandatory
first child edge. The finite prefix type records only its existing
rows: no hidden choice of a full aged continuation is required.

This gives the one-level extension criterion as an actual
restriction/extension theorem. The row representation is in the
literal Fin-word model used by the LevelTower constructor.
-/

namespace AxiomatizedMilliken.Aged
open Model
noncomputable section

variable {P : Palette} {K : ModelClass P}

abbrev Words (P : Palette) (n : ℕ) := Fin n → P.Binary

def cut {m n : ℕ} (h : m ≤ n) (w : Words P n) : Words P m :=
  fun i => w (Fin.castLE h i)

theorem cut_self {n : ℕ} (w : Words P n) : cut le_rfl w = w := rfl

theorem cut_comp {l m n : ℕ} (hlm : l ≤ m) (hmn : m ≤ n)
    (w : Words P n) :
    cut hlm (cut hmn w) = cut (hlm.trans hmn) w := rfl

theorem cut_init {n : ℕ} (w : Words P (n+1)) :
    cut (Nat.le_succ n) w = Fin.init w := rfl

structure AgedRow (A B : GoodPresentation K) (n : ℕ) where
  height : ℕ
  map : Words P n → Words P height
  injective : Function.Injective map
  age_eq : age K (A.model.initialModel n) (id : Words P n → Words P n) =
    age K (B.model.initialModel height) map
  coding_eq : map (A.model.coding n) = B.model.coding height
  unary_eq : A.model.unary n = B.model.unary height

namespace AgedRow

variable {A B C : GoodPresentation K}

def Compatible {n : ℕ} (r : AgedRow A B n) (s : AgedRow A B (n+1)) : Prop :=
  ∃ h : r.height+1 ≤ s.height,
    ∀ w : Words P (n+1), cut h (s.map w) = successorMap r.map w

theorem Compatible.height_lt {n : ℕ} {r : AgedRow A B n} {s : AgedRow A B (n+1)}
    (h : r.Compatible s) : r.height < s.height :=
  let ⟨h',_⟩ := h
  h'

/-- Adjacent compatibility also gives ordinary prefix preservation. -/
theorem Compatible.prefix_eq {n : ℕ} {r : AgedRow A B n} {s : AgedRow A B (n+1)}
    (h : r.Compatible s) (w : Words P (n+1)) :
    cut h.height_lt.le (s.map w) = r.map (Fin.init w) := by
  obtain ⟨hle,he⟩ := h
  calc
    cut (show r.height ≤ s.height from (Nat.le_succ _).trans hle) (s.map w) =
        cut (Nat.le_succ r.height) (cut hle (s.map w)) :=
      (cut_comp (Nat.le_succ r.height) hle (s.map w)).symm
    _ = cut (Nat.le_succ r.height) (successorMap r.map w) :=
      congrArg (cut (Nat.le_succ r.height)) (he w)
    _ = r.map (Fin.init w) := successorMap_init r.map w

def identity (A : GoodPresentation K) (n : ℕ) : AgedRow A A n where
  height := n
  map := id
  injective := fun _ _ h => h
  age_eq := rfl
  coding_eq := rfl
  unary_eq := rfl

theorem identity_compatible (A : GoodPresentation K) (n : ℕ) :
    (identity A n).Compatible (identity A (n+1)) := by
  refine ⟨le_rfl,?_⟩
  intro w
  change w = Fin.snoc (Fin.init w) (w (Fin.last n))
  exact (Fin.snoc_init_self w).symm

def comp {n : ℕ} (r : AgedRow A B n) (s : AgedRow B C r.height) :
    AgedRow A C n where
  height := s.height
  map := s.map ∘ r.map
  injective := s.injective.comp r.injective
  age_eq := by
    have h := congrArg (pullAge r.map) s.age_eq
    calc
      age K (A.model.initialModel n) id = age K (B.model.initialModel r.height) r.map :=
        r.age_eq
      _ = pullAge r.map (age K (B.model.initialModel r.height) id) :=
        age_natural K _ id r.map
      _ = pullAge r.map (age K (C.model.initialModel s.height) s.map) := h
      _ = age K (C.model.initialModel s.height) (s.map ∘ r.map) :=
        (age_natural K _ s.map r.map).symm
  coding_eq := (congrArg s.map r.coding_eq).trans s.coding_eq
  unary_eq := r.unary_eq.trans s.unary_eq

/-- The immediate-successor map is an age map over the actual
successor bases. This connects the finite vertex permutation to
the real row interface. -/
theorem successor_age_eq (hh : Hereditary K) {n : ℕ} (r : AgedRow A B n) :
    age K (A.model.initialModel (n+1)) (id : Words P (n+1) → Words P (n+1)) =
      age K (B.model.initialModel (r.height+1)) (successorMap r.map) :=
  successor_age K hh (A.model.initialModel (n+1)) (B.model.initialModel (r.height+1))
    r.map r.age_eq r.coding_eq r.unary_eq

end AgedRow

/-- Finite aged maps, on precisely the first k source levels. -/
structure AgedPrefix (A B : GoodPresentation K) (k : ℕ) where
  row : ∀ n : ℕ, n < k → AgedRow A B n
  adjacent : ∀ n (h : n+1 < k),
    (row n (by omega)).Compatible (row (n+1) h)

namespace AgedPrefix

variable {A B : GoodPresentation K} {k : ℕ}

def empty (A B : GoodPresentation K) : AgedPrefix A B 0 where
  row _ h := (Nat.not_lt_zero _ h).elim
  adjacent _ h := (Nat.not_lt_zero _ h).elim

def restrict {j : ℕ} (f : AgedPrefix A B k) (h : j ≤ k) : AgedPrefix A B j where
  row n hn := f.row n (hn.trans_le h)
  adjacent n hn := f.adjacent n (hn.trans_le h)

@[ext] theorem ext_rows {f g : AgedPrefix A B k}
    (he : ∀ n h, f.row n h = g.row n h) : f = g := by
  cases f
  cases g
  congr
  funext n h
  exact he n h

def appendRow (f : AgedPrefix A B k) (r : AgedRow A B k)
    (n : ℕ) (hn : n < k+1) : AgedRow A B n :=
  if h : n < k then f.row n h
  else (show k = n by omega) ▸ r

theorem appendRow_old (f : AgedPrefix A B k) (r : AgedRow A B k)
    {n : ℕ} (hn : n < k) :
    appendRow f r n (by omega) = f.row n hn := by
  unfold appendRow
  rw [dif_pos hn]

theorem appendRow_last (f : AgedPrefix A B k) (r : AgedRow A B k) :
    appendRow f r k (Nat.lt_succ_self k) = r := by
  unfold appendRow
  rw [dif_neg (Nat.lt_irrefl k)]
  rfl

/-- The extension condition is vacuous at the first level; later
it is exactly compatibility with the last existing row. -/
def CanAppend : {k : ℕ} → AgedPrefix A B k → AgedRow A B k → Prop
  | 0, _, _ => True
  | j+1, f, r => (f.row j (Nat.lt_succ_self j)).Compatible r

def snoc (f : AgedPrefix A B k) (r : AgedRow A B k) (hr : CanAppend f r) :
    AgedPrefix A B (k+1) where
  row := appendRow f r
  adjacent n hn := by
    by_cases h : n+1 < k
    · rw [appendRow_old f r (show n < k by omega),appendRow_old f r h]
      exact f.adjacent n h
    · have he : k = n+1 := by omega
      subst k
      rw [appendRow_old f r (Nat.lt_succ_self n),appendRow_last]
      exact hr

theorem snoc_restrict (f : AgedPrefix A B k) (r : AgedRow A B k)
    (hr : CanAppend f r) :
    (f.snoc r hr).restrict (Nat.le_succ k) = f := by
  apply ext_rows
  intro n hn
  exact appendRow_old f r hn

theorem snoc_last (f : AgedPrefix A B k) (r : AgedRow A B k)
    (hr : CanAppend f r) :
    (f.snoc r hr).row k (Nat.lt_succ_self k) = r :=
  appendRow_last f r

/-- Exact one-level extension criterion for the actual finite map
domain. Since the row itself includes age and coding requirements,
the only remaining test is the immediate-successor relation. -/
theorem extension_iff (f : AgedPrefix A B k) (r : AgedRow A B k) :
    CanAppend f r ↔
      ∃ g : AgedPrefix A B (k+1),
        g.restrict (Nat.le_succ k) = f ∧
        g.row k (Nat.lt_succ_self k) = r := by
  constructor
  · intro hr
    exact ⟨f.snoc r hr,f.snoc_restrict r hr,f.snoc_last r hr⟩
  · rintro ⟨g,hg,hr⟩
    cases k with
    | zero => trivial
    | succ j =>
        change (f.row j (Nat.lt_succ_self j)).Compatible r
        have he : g.row j (by omega) = f.row j (Nat.lt_succ_self j) :=
          congrArg (fun a : AgedPrefix A B (j+1) => a.row j (Nat.lt_succ_self j)) hg
        have ha := g.adjacent j (Nat.lt_succ_self (j+1))
        rw [he,hr] at ha
        exact ha

end AgedPrefix

/-- Infinite aged embeddings have exactly the same local data as
the finite prefixes. The global height and child conditions follow
from adjacent compatibility, not from any Ramsey assumption. -/
structure AgedEmbedding (A B : GoodPresentation K) where
  row : ∀ n : ℕ, AgedRow A B n
  adjacent : ∀ n, (row n).Compatible (row (n+1))

namespace AgedEmbedding

variable {A B C : GoodPresentation K}

def restrict (f : AgedEmbedding A B) (k : ℕ) : AgedPrefix A B k where
  row n _ := f.row n
  adjacent n _ := f.adjacent n

def heights (f : AgedEmbedding A B) (n : ℕ) : ℕ :=
  (f.row n).height

theorem heights_strict (f : AgedEmbedding A B) : StrictMono f.heights :=
  strictMono_nat_of_lt_succ (fun n => (f.adjacent n).height_lt)

theorem prefix_eq (f : AgedEmbedding A B) {n m : ℕ} (hnm : n ≤ m)
    (w : Words P m) :
    cut (f.heights_strict.monotone hnm) ((f.row m).map w) =
      (f.row n).map (cut hnm w) := by
  induction m generalizing n with
  | zero =>
      have he : n = 0 := Nat.eq_zero_of_le_zero hnm
      subst n
      rfl
  | succ m ih =>
      by_cases he : n = m+1
      · subst n
        rfl
      · have hle : n ≤ m := by omega
        have hstep := (f.adjacent m).prefix_eq w
        calc
          cut (f.heights_strict.monotone hnm) ((f.row (m+1)).map w) =
              cut (f.heights_strict.monotone hle)
                (cut (f.adjacent m).height_lt.le ((f.row (m+1)).map w)) :=
            (cut_comp _ _ _).symm
          _ = cut (f.heights_strict.monotone hle)
                ((f.row m).map (Fin.init w)) :=
            congrArg (cut (f.heights_strict.monotone hle)) hstep
          _ = (f.row n).map (cut hle (Fin.init w)) := ih hle _
          _ = (f.row n).map (cut hnm w) := rfl

/-- The first mandatory edge at the image of level n is preserved
even if the source endpoint lies several levels above n. -/
theorem first_edge_eq (f : AgedEmbedding A B) {n m : ℕ} (hnm : n < m)
    (w : Words P m) :
    cut (show (f.row n).height+1 ≤ (f.row m).height from
      (Nat.succ_le_of_lt (f.heights_strict hnm))) ((f.row m).map w) =
      successorMap (f.row n).map (cut (Nat.succ_le_of_lt hnm) w) := by
  obtain ⟨h,he⟩ := f.adjacent n
  let h' := f.heights_strict.monotone (Nat.succ_le_of_lt hnm)
  calc
    cut (show (f.row n).height+1 ≤ (f.row m).height from h.trans h')
        ((f.row m).map w) =
        cut h (cut h' ((f.row m).map w)) := (cut_comp _ _ _).symm
    _ = cut h ((f.row (n+1)).map (cut (Nat.succ_le_of_lt hnm) w)) :=
      congrArg (cut h) (f.prefix_eq (Nat.succ_le_of_lt hnm) w)
    _ = _ := he _

def identity (A : GoodPresentation K) : AgedEmbedding A A where
  row := AgedRow.identity A
  adjacent := AgedRow.identity_compatible A

/-- Composition uses the literal mandatory-edge relation, not
the stronger and generally false assertion that whole gaps have
the same sequence of letters. -/
theorem post_compatible (g : AgedEmbedding B C) {n : ℕ}
    (r : AgedRow A B n) (s : AgedRow A B (n+1))
    (hs : r.Compatible s) :
    (r.comp (g.row r.height)).Compatible (s.comp (g.row s.height)) := by
  obtain ⟨h,he⟩ := hs
  have hlt : r.height < s.height := h
  refine ⟨Nat.succ_le_of_lt (g.heights_strict hlt),?_⟩
  intro w
  change cut (Nat.succ_le_of_lt (g.heights_strict hlt))
      ((g.row s.height).map (s.map w)) =
    successorMap ((g.row r.height).map ∘ r.map) w
  rw [g.first_edge_eq hlt,he w]
  have hi :
      Fin.init (successorMap (g.row r.height).map (successorMap r.map w)) =
        Fin.init (successorMap ((g.row r.height).map ∘ r.map) w) := by
    simp only [successorMap_init,Function.comp_apply]
  have hl :
      (successorMap (g.row r.height).map (successorMap r.map w)) (Fin.last _) =
        (successorMap ((g.row r.height).map ∘ r.map) w) (Fin.last _) := by
    simp only [successorMap_last]
  calc
    _ = Fin.snoc (Fin.init (successorMap ((g.row r.height).map ∘ r.map) w))
        ((successorMap ((g.row r.height).map ∘ r.map) w) (Fin.last _)) := by
      rw [← hi,← hl,Fin.snoc_init_self]
    _ = _ := Fin.snoc_init_self _

def comp (g : AgedEmbedding B C) (f : AgedEmbedding A B) : AgedEmbedding A C where
  row n := (f.row n).comp (g.row (f.row n).height)
  adjacent n := g.post_compatible (f.row n) (f.row (n+1)) (f.adjacent n)

/-- An ambient map on the literal full word tree. -/
def wordMap (f : AgedEmbedding A B) :
    (Σ n : ℕ, Words P n) → (Σ n : ℕ, Words P n) :=
  fun w => ⟨(f.row w.1).height,(f.row w.1).map w.2⟩

theorem wordMap_injective (f : AgedEmbedding A B) : Function.Injective f.wordMap := by
  rintro ⟨n,w⟩ ⟨m,v⟩ he
  have hn : n = m := f.heights_strict.injective (congrArg Sigma.fst he)
  subst m
  have hw : w = v := (f.row n).injective (eq_of_heq (Sigma.mk.inj he).2)
  subst v
  rfl

theorem wordMap_comp (g : AgedEmbedding B C) (f : AgedEmbedding A B) :
    (g.comp f).wordMap = g.wordMap ∘ f.wordMap := rfl

end AgedEmbedding
end
end AxiomatizedMilliken.Aged
