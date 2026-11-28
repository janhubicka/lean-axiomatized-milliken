import AxiomatizedMilliken.Interval
import Milliken.GeneralTree.IntrinsicFinite

/-!
# Exact finite-colour targets

These are proposition definitions, not assumed or proved results.
The ordinary HL base will be imported from lean-milliken through a
heterogeneous, common-root wedge and level-indexed colour adapter.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree

namespace System
variable {d : ℕ} (S : System d)

abbrev LevelTuple := Σ n : ℕ, S.forest.Tuple n

def coneDemands {r : ℕ} (eta : S.forest.Tuple r) (n : ℕ) : S.Demands n :=
  fun i => {x | (eta i).val ≤ x.val}

/-- The manuscript dense-matrix theorem, with a total finite colouring
(only its restriction to admissible tuples is relevant). Retaining n in
the sigma type is essential when d = 0. -/
def DenseMatrixProperty : Prop :=
  ∀ q : ℕ, ∀ colour : S.LevelTuple → Fin (q + 1),
    ∃ (r : ℕ) (eta : S.forest.Tuple r) (c : Fin (q + 1)),
      S.Admissible eta ∧
      ∀ n B : ℕ, r ≤ n → n < B →
        ∃ H : ℕ, B ≤ H ∧
          ∃ L : S.Lift (S.coneDemands eta n) H,
            ∀ x : (i : Fin d) → {a // a ∈ S.coneDemands eta n i},
              S.Admissible (Lift.oldTuple (S := S) (X := S.coneDemands eta n) x) →
                colour ⟨H, L.newTuple x⟩ = c

/-- Intrinsic finite strong subtrees are used in the main theorem,
not just a priori realized approximations. -/
def selectedNodes (R : (i : Fin d) → StrongSubtree (S.forest.tree i))
    (h : ℕ) : Set (S.forest.Node h) :=
  {x | x.2.val ∈ (R x.1).carrier}

structure SafeStrong where
  levels : ℕ → ℕ
  strict : StrictMono levels
  strong : (i : Fin d) → StrongSubtree (S.forest.tree i)
  synchronized : ∀ i, (strong i).levels = levels
  root_boring : S.BoringInterval 0 (S.selectedNodes strong (levels 0))
  gaps_boring : ∀ j, S.BoringInterval (levels j + 1)
    (S.selectedNodes strong (levels (j + 1)))

end System

namespace SingleTree

variable (S : System 1)
abbrev T := S.forest.tree 0

def levelCarrier (C : Set (T S)) (n : ℕ) : Set (S.forest.Node n) :=
  (fun x : AtLevel (T S) n => (⟨0, x⟩ : S.forest.Node n)) ''
    {x | x.val ∈ C}

/-- The finite boringness predicate uses only the internal gaps of
an intrinsic finite strong-tree witness. -/
def FiniteBoring {k : ℕ} (a : IntrinsicFiniteApprox (T S) k) : Prop :=
  ∃ W : IntrinsicFiniteWitness (T S) k, W.carrier = a.carrier ∧
    (∀ hk : 0 < k, S.BoringInterval 0
      (levelCarrier S W.carrier (W.levels ⟨0, hk⟩))) ∧
    ∀ j (hj : j + 1 < k),
      S.BoringInterval (W.levels ⟨j, by omega⟩ + 1)
        (levelCarrier S W.carrier (W.levels ⟨j + 1, hj⟩))

abbrev FiniteBoringApprox (k : ℕ) :=
  {a : IntrinsicFiniteApprox (T S) k // FiniteBoring S a}

/-- Absolute version of the main theorem, for all intrinsic
finite boring strong subtrees, including arbitrary finite branching. -/
def MillikenProperty : Prop :=
  ∀ k q : ℕ, 0 < k →
    ∀ colour : FiniteBoringApprox S k → Fin (q + 1),
      ∃ R : S.SafeStrong, ∃ c : Fin (q + 1),
        ∀ a : FiniteBoringApprox S k,
          a.val.carrier ⊆ (R.strong 0).carrier → colour a = c

end SingleTree
end AxiomatizedMilliken
