import AxiomatizedMilliken.Applications.ParityWitness
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Discrete

/-!
# The closed constant-column monoid on binary words

Use the equivalent literal list model of the full binary word tree.
A map belongs to this monoid iff at each source height n there is
one common finite padding block s n, with
  f (w ++ [a]) = f w ++ [a] ++ s n
for all words w of length n and letters a. Its initial block is f [].
Thus the height map is strictly increasing, and the first edge of
each gap has the source letter. The range is a canonical strong tree.

The proof uses the local block equations, rather than a chosen
infinite sequence of skipped positions, to show closure in the full
discrete product space. A failed equation has a four-coordinate
witness. This also supplies the exact root-colouring obstruction.
-/

namespace AxiomatizedMilliken.Applications.ConstantColumns
noncomputable section

abbrev Word := List Bool

def HasBlocks (f : Word → Word) : Prop :=
  ∃ s : ℕ → Word, ∀ w : Word, ∀ a : Bool,
    f (w ++ [a]) = f w ++ [a] ++ s w.length

def expand (s : ℕ → Word) : ℕ → Word → Word
  | _, [] => []
  | n, a :: u => a :: (s n ++ expand s (n+1) u)

theorem apply_append {f : Word → Word} {s : ℕ → Word}
    (hs : ∀ w a, f (w ++ [a]) = f w ++ [a] ++ s w.length)
    (w u : Word) :
    f (w ++ u) = f w ++ expand s w.length u := by
  induction u generalizing w with
  | nil => simp [expand]
  | cons a u ih =>
      calc
        f (w ++ a :: u) = f ((w ++ [a]) ++ u) := by
          simp [List.append_assoc]
        _ = f (w ++ [a]) ++ expand s (w.length+1) u := by
          simpa only [List.length_append,List.length_singleton] using ih (w ++ [a])
        _ = f w ++ expand s w.length (a :: u) := by
          rw [hs w a]
          simp [expand,List.append_assoc]

theorem expand_length_congr (s : ℕ → Word) (n : ℕ)
    (u v : Word) (h : u.length = v.length) :
    (expand s n u).length = (expand s n v).length := by
  induction u generalizing n v with
  | nil =>
      have hv : v = [] := List.eq_nil_of_length_eq_zero h.symm
      subst v
      rfl
  | cons a u ih =>
      cases v with
      | nil => simp at h
      | cons b v =>
          have he : u.length = v.length := by
            simp only [List.length_cons] at h
            omega
          simp only [expand,List.length_cons,List.length_append]
          rw [ih (n+1) v he]

theorem expand_injective (s : ℕ → Word) (n : ℕ) :
    Function.Injective (expand s n) := by
  intro u
  induction u generalizing n with
  | nil =>
      intro v h
      cases v with
      | nil => rfl
      | cons b v => simp [expand] at h
  | cons a u ih =>
      intro v h
      cases v with
      | nil => simp [expand] at h
      | cons b v =>
          change a :: (s n ++ expand s (n+1) u) =
            b :: (s n ++ expand s (n+1) v) at h
          obtain ⟨hab,ht⟩ := List.cons.inj h
          subst b
          exact congrArg (List.cons a) (ih (n+1)
            (List.append_inj_right ht rfl))

theorem root_formula {f : Word → Word} {s : ℕ → Word}
    (hs : ∀ w a, f (w ++ [a]) = f w ++ [a] ++ s w.length)
    (w : Word) : f w = f [] ++ expand s 0 w :=
  apply_append hs [] w

theorem length_congr {f : Word → Word} (hf : HasBlocks f)
    (u v : Word) (h : u.length = v.length) :
    (f u).length = (f v).length := by
  obtain ⟨s,hs⟩ := hf
  rw [root_formula hs u,root_formula hs v,List.length_append,List.length_append,
    expand_length_congr s 0 u v h]

theorem injective {f : Word → Word} (hf : HasBlocks f) :
    Function.Injective f := by
  obtain ⟨s,hs⟩ := hf
  intro u v h
  rw [root_formula hs u,root_formula hs v] at h
  exact expand_injective s 0 (List.append_inj_right h rfl)

def heights (f : Word → Word) (n : ℕ) : ℕ :=
  (f (List.replicate n false)).length

theorem level_eq {f : Word → Word} (hf : HasBlocks f) (w : Word) :
    (f w).length = heights f w.length :=
  length_congr hf w _ (by simp)

theorem heights_strict {f : Word → Word} (hf : HasBlocks f) :
    StrictMono (heights f) := by
  obtain ⟨s,hs⟩ := hf
  apply strictMono_nat_of_lt_succ
  intro n
  let w : Word := List.replicate n false
  have hn : w.length = n := by simp [w]
  have he := level_eq (show HasBlocks f from ⟨s,hs⟩) (w ++ [false])
  have hlen : (w ++ [false]).length = n+1 := by simp [hn]
  rw [hlen,hs w false] at he
  simp only [List.length_append,List.length_singleton] at he
  change (f w).length < heights f (n+1)
  omega

/-- Synchronized levels, injectivity and the literal child-direction
condition characterize a canonical strong self-map on the list
word tree (each next source level supplies all binary children).
The common padding is part of the stronger block condition. -/
theorem canonical_data {f : Word → Word} (hf : HasBlocks f) :
    Function.Injective f ∧
      (∃ l : ℕ → ℕ, StrictMono l ∧ ∀ w, (f w).length = l w.length) ∧
      (∀ w a, f w ++ [a] <+: f (w ++ [a])) := by
  refine ⟨injective hf,⟨heights f,heights_strict hf,level_eq hf⟩,?_⟩
  obtain ⟨s,hs⟩ := hf
  intro w a
  exact ⟨s w.length,(hs w a).symm⟩

theorem identity_blocks : HasBlocks (id : Word → Word) :=
  ⟨fun _ => [],fun _ _ => by simp⟩

theorem comp_blocks {f g : Word → Word} (hf : HasBlocks f) (hg : HasBlocks g) :
    HasBlocks (f ∘ g) := by
  obtain ⟨s,hs⟩ := hf
  obtain ⟨t,ht⟩ := hg
  let m := heights g
  refine ⟨fun n => s (m n) ++ expand s (m n+1) (t n),?_⟩
  intro w a
  have hm : (g w).length = m w.length := level_eq ⟨t,ht⟩ w
  change f (g (w ++ [a])) =
    f (g w) ++ [a] ++ (s (m w.length) ++ expand s (m w.length+1) (t w.length))
  calc
    f (g (w ++ [a])) = f ((g w ++ [a]) ++ t w.length) := by rw [ht w a]
    _ = f (g w ++ [a]) ++ expand s (g w ++ [a]).length (t w.length) :=
      apply_append hs _ _
    _ = f (g w) ++ [a] ++ (s (m w.length) ++ expand s (m w.length+1) (t w.length)) := by
      rw [hs (g w) a]
      simp only [List.length_append,List.length_singleton,hm,List.append_assoc]

def monoid : Submonoid (Function.End Word) where
  carrier := {f | HasBlocks f}
  one_mem' := identity_blocks
  mul_mem' := fun hf hg => comp_blocks hf hg

/-- Every finite word occurs as the image of the empty word. -/
theorem root_surjective (w : Word) :
    ∃ f : Word → Word, f ∈ monoid ∧ f [] = w := by
  refine ⟨fun u => w ++ u,?_,by simp⟩
  exact ⟨fun _ => [],fun _ _ => by simp [List.append_assoc]⟩

theorem root_obstruction (g : Word → Word) (hg : g ∈ monoid) :
    ¬ ∃ c : Fin 2, ∀ f : Word → Word, f ∈ monoid →
      ParityWitness.colour (g (f [])) = c := by
  intro h
  obtain ⟨c,hc⟩ := h
  have hh : HasBlocks g := hg
  obtain ⟨s,hs⟩ := hh
  apply ParityWitness.no_homogeneous_root g
    ⟨g [],s 0,hs [] false,hs [] true⟩
  refine ⟨c,?_⟩
  intro w
  obtain ⟨f,hf,he⟩ := root_surjective w
  rw [← he]
  exact hc f hf

/-- Extract the unique padding block at height n using just the
reference word and its zero child. No existential choice is needed
in the resulting finite-coordinate membership test. -/
def reference (n : ℕ) : Word := List.replicate n false

def canonicalBlock (f : Word → Word) (n : ℕ) : Word :=
  (f (reference n ++ [false])).drop ((f (reference n)).length+1)

theorem canonicalBlock_eq {f : Word → Word} {s : ℕ → Word}
    (hs : ∀ w a, f (w ++ [a]) = f w ++ [a] ++ s w.length)
    (n : ℕ) : canonicalBlock f n = s n := by
  unfold canonicalBlock
  rw [hs (reference n) false]
  have hlen : (f (reference n) ++ [false]).length =
      (f (reference n)).length+1 := by simp
  rw [← hlen,List.drop_left]
  simp [reference]

theorem blocks_iff_local (f : Word → Word) :
    HasBlocks f ↔ ∀ w a,
      f (w ++ [a]) = f w ++ [a] ++ canonicalBlock f w.length := by
  constructor
  · rintro ⟨s,hs⟩ w a
    rw [canonicalBlock_eq hs]
    exact hs w a
  · intro h
    exact ⟨canonicalBlock f,h⟩

section Topology
local instance : TopologicalSpace Word := ⊥
local instance : DiscreteTopology Word := ⟨rfl⟩
local instance : TopologicalSpace (Word → Word) := Pi.topologicalSpace

/-- Closed in the full product of discrete word spaces, not merely
relative to the space of canonical strong maps. -/
theorem closed : IsClosed {f : Word → Word | HasBlocks f} := by
  classical
  rw [← isOpen_compl_iff,isOpen_pi_iff]
  intro f hf
  have hbad : ∃ (w : Word) (a : Bool),
      f (w ++ [a]) ≠ f w ++ [a] ++ canonicalBlock f w.length := by
    by_contra hn
    apply hf
    apply (blocks_iff_local f).mpr
    intro w a
    by_contra h
    exact hn ⟨w,a,h⟩
  obtain ⟨w,a,hwa⟩ := hbad
  let v := reference w.length
  let I : Finset Word := {w,w ++ [a],v,v ++ [false]}
  refine ⟨I,fun x => {f x},?_,?_⟩
  · intro x hx
    exact ⟨isOpen_discrete _,by simp⟩
  · intro g hg hgood
    have hw : g w = f w := hg w (by simp [I])
    have hc : g (w ++ [a]) = f (w ++ [a]) := hg _ (by simp [I])
    have hv : g v = f v := hg _ (by simp [I])
    have hvc : g (v ++ [false]) = f (v ++ [false]) := hg _ (by simp [I])
    have hb : canonicalBlock g w.length = canonicalBlock f w.length := by
      change (g (v ++ [false])).drop ((g v).length+1) =
        (f (v ++ [false])).drop ((f v).length+1)
      rw [hv,hvc]
    have he := (blocks_iff_local g).mp hgood w a
    rw [hw,hc,hb] at he
    exact hwa he

end Topology
end
end AxiomatizedMilliken.Applications.ConstantColumns
