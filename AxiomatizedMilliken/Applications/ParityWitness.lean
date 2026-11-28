import Mathlib.Data.List.Count
import Mathlib.Tactic

/-!
# Parity obstruction for constant-column maps

This is the finite arithmetic witness from the example. It is
independent of the representation of infinite strong self-maps:
any map of finite binary words with a common prefix and common
tail at the two one-letter inputs fails the root-colouring test.
The construction and topological closure of the full constant-column
monoid are a separate obligation.
-/

namespace AxiomatizedMilliken.Applications.ParityWitness

def colour (w : List Bool) : Fin 2 := ⟨w.count true % 2,Nat.mod_lt _ (by decide)⟩

theorem opposite_colours (p u : List Bool) :
    colour (p ++ [false] ++ u) ≠ colour (p ++ [true] ++ u) := by
  intro he
  have h := congrArg Fin.val he
  change ((p ++ [false] ++ u).count true % 2) =
    ((p ++ [true] ++ u).count true % 2) at h
  have hf : ([false] : List Bool).count true = 0 := by decide
  have ht : ([true] : List Bool).count true = 1 := by decide
  simp only [List.count_append,hf,ht,Nat.add_zero] at h
  omega

/-- A finite two-point obstruction, even allowing an arbitrary
common prefix and tail. -/
theorem no_homogeneous_root (g : List Bool → List Bool)
    (h : ∃ p u, g [false] = p ++ [false] ++ u ∧
      g [true] = p ++ [true] ++ u) :
    ¬ ∃ c : Fin 2, ∀ w : List Bool, colour (g w) = c := by
  rintro ⟨c,hc⟩
  obtain ⟨p,u,h0,h1⟩ := h
  have he := (hc [false]).trans (hc [true]).symm
  rw [h0,h1] at he
  exact opposite_colours p u he

end AxiomatizedMilliken.Applications.ParityWitness
