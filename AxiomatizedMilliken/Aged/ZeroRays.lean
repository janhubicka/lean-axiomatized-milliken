import AxiomatizedMilliken.Aged.Synchronization
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Countability and zero-extension invariance

The tuple of infinite zero rays is the canonical index for the
synchronization lemma. Use the range of the zero-extension map, not
an arbitrary enumeration of equivalent finite tuples. In particular,
a finite tuple and any common zero extension have exactly the same
index. The ray tuple retains its distinguished coordinate.
-/

namespace AxiomatizedMilliken.Aged.ZeroRays
open AxiomatizedMilliken.Aged.Synchronization
noncomputable section

variable {α I : Type} [Finite α] [Finite I] (zero : α)

def ray {n : ℕ} (w : Fin n → α) (t : ℕ) : α :=
  if h : t < n then w ⟨t,h⟩ else zero

def pad {n m : ℕ} (_h : n ≤ m) (w : Fin n → α) : Fin m → α :=
  fun t => ray zero w t.val

theorem ray_pad {n m : ℕ} (h : n ≤ m) (w : Fin n → α) :
    ray zero (pad zero h w) = ray zero w := by
  funext t
  by_cases ht : t < m
  · change (if h' : t < m then pad zero h w ⟨t,h'⟩ else zero) =
        ray zero w t
    rw [dif_pos ht]
    rfl
  · have htn : ¬ t < n := by omega
    simp [ray,ht,htn]

abbrev FiniteTuple (I α : Type) := Σ n : ℕ, I → Fin n → α

def tupleRays (u : FiniteTuple I α) : I → ℕ → α :=
  fun i => ray zero (u.2 i)

def extendTuple {n m : ℕ} (h : n ≤ m) (u : I → Fin n → α) :
    FiniteTuple I α :=
  ⟨m,fun i => pad zero h (u i)⟩

theorem tupleRays_extend {n m : ℕ} (h : n ≤ m) (u : I → Fin n → α) :
    tupleRays zero (extendTuple zero h u) = tupleRays zero ⟨n,u⟩ := by
  funext i
  exact ray_pad zero h (u i)

/-- Only finitely many tuples occur at any fixed finite height. -/
theorem countable_tupleRays :
    (Set.range (tupleRays (I := I) zero)).Countable := by
  letI : ∀ n : ℕ, Finite (I → Fin n → α) := fun _ => inferInstance
  exact Set.countable_range _

/-- The ray tuples arising from the actual admissible finite tuples
are a countable subset, regardless of the age-admissibility condition. -/
def AdmissibleRays (admissible : FiniteTuple I α → Prop) :=
  Set.range (fun u : {u : FiniteTuple I α // admissible u} =>
    tupleRays zero u.val)

theorem countable_admissible (admissible : FiniteTuple I α → Prop) :
    (AdmissibleRays zero admissible).Countable := by
  exact (countable_tupleRays (I := I) zero).mono (by
    rintro x ⟨u,rfl⟩
    exact ⟨u.val,rfl⟩)

def index (admissible : FiniteTuple I α → Prop)
    (u : FiniteTuple I α) (hu : admissible u) :
    AdmissibleRays zero admissible :=
  ⟨tupleRays zero u,⟨⟨u,hu⟩,rfl⟩⟩

/-- Any colouring of the ray index set is automatically invariant
under common zero extensions within the admissible domain. -/
theorem colour_extend (admissible : FiniteTuple I α → Prop) {q : ℕ}
    (κ : AdmissibleRays zero admissible → Fin (q+1))
    {n m : ℕ} (h : n ≤ m) (u : I → Fin n → α)
    (hu : admissible ⟨n,u⟩) (hv : admissible (extendTuple zero h u)) :
    κ (index zero admissible (extendTuple zero h u) hv) =
      κ (index zero admissible ⟨n,u⟩ hu) :=
  congrArg κ (Subtype.ext (tupleRays_extend zero h u))

end
end AxiomatizedMilliken.Aged.ZeroRays
