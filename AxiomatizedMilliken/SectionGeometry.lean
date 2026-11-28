import AxiomatizedMilliken.Spectator
import AxiomatizedMilliken.ResponseTower

/-!
# Geometry of the reduced section system

Keep the old coordinate index set. Replace the spectator by its
singleton-admissible subtree and the remaining constrained coordinates
by response-table trees. Unconstrained coordinates are unchanged.
The row interface isolates dependent tree types from the set calculus.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace LevelTower

variable (L : LevelTower)

theorem decode_zeroChild {n : ℕ} (x : AtLevel L.ambient n) :
    L.decode (⟨L.zeroNode x.val,
      (L.ambient.level_covBy (L.zeroNode_child x.val)).trans
        (congrArg (fun m : ℕ => m + 1) x.property)⟩ :
          AtLevel L.ambient (n + 1)) = L.zero (L.decode x) := by
  obtain ⟨⟨m, y⟩, hy⟩ := x
  have he : m = n := (L.level_eq_rank ⟨m, y⟩).symm.trans hy
  subst m
  rfl

end LevelTower

namespace Section

variable {d : ℕ} (S : System d) (star : Fin d)

/-- Bundle a tree with its zero child before taking the two-coordinate
product. This avoids dependent elimination through coercions to Sort. -/
structure PointedTree where
  tree : AmbientTree
  zero : tree → tree
  zero_child : ∀ x, x ⋖ zero x

def pairRow (i : Fin d) (j : Fin 2) : PointedTree :=
  Fin.cases
    ⟨S.spectatorTree star, (S.spectatorTower star).zeroNode,
      (S.spectatorTower star).zeroNode_child⟩
    (fun _ : Fin 1 => ⟨S.forest.tree i, S.forest.zero i, S.forest.zero_child i⟩) j

/-- The two factors needed for response maps: the neutral controller
and the original row tree, with their actual zero directions. -/
def pair (i : Fin d) : Forest 2 where
  tree j := (pairRow S star i j).tree
  zero j := (pairRow S star i j).zero
  zero_child j := (pairRow S star i j).zero_child

abbrev Controller (n : ℕ) := AtLevel (S.spectatorTree star) n

def spectatorNode {n : ℕ} (v : Controller S star n) : S.forest.Node n :=
  ⟨star, S.spectatorValue star v⟩

theorem spectatorNode_ancestor {m n : ℕ} (h : m ≤ n)
    (v : Controller S star n) :
    spectatorNode S star (AtLevel.ancestor (S.spectatorTree star) h v) =
      S.forest.ancestor h (spectatorNode S star v) := by
  change (⟨star, S.spectatorValue star
    (AtLevel.ancestor (S.spectatorTree star) h v)⟩ : S.forest.Node m) =
    ⟨star, AtLevel.ancestor (S.forest.tree star) h (S.spectatorValue star v)⟩
  exact congrArg (fun x : AtLevel (S.forest.tree star) m =>
    (⟨star, x⟩ : S.forest.Node m)) (S.spectatorValue_ancestor star h v)

/-- One new coordinate, with evaluation into its original row. The
spectator row ignores the table argument and returns the chosen controller.
Its endpoints are harmless because that controller is tested separately. -/
structure Row (i : Fin d) where
  tree : AmbientTree
  zero : tree → tree
  zero_child : ∀ x, x ⋖ zero x
  eval : {n : ℕ} → Controller S star n → AtLevel tree n →
    AtLevel (S.forest.tree i) n
  ancestor_eval : ∀ {m n : ℕ} (h : m ≤ n) (v : Controller S star n)
      (x : AtLevel tree n),
    eval (AtLevel.ancestor (S.spectatorTree star) h v)
      (AtLevel.ancestor tree h x) =
        AtLevel.ancestor (S.forest.tree i) h (eval v x)
  zero_eval : ∀ {n : ℕ} (v : Controller S star (n + 1))
      (x : AtLevel tree n), i ≠ star →
    eval v ⟨zero x.val, (tree.level_covBy (zero_child x.val)).trans
        (congrArg (fun k : ℕ => k + 1) x.property)⟩ =
      S.forest.zeroStep i
        (eval (AtLevel.ancestor (S.spectatorTree star) (Nat.le_succ n) v) x)
  at_spectator : ∀ {n : ℕ} (v : Controller S star n)
      (x : AtLevel tree n), i = star →
    (⟨i, eval v x⟩ : S.forest.Node n) = spectatorNode S star v

def spectatorRow : Row S star star where
  tree := S.spectatorTree star
  zero := (S.spectatorTower star).zeroNode
  zero_child := (S.spectatorTower star).zeroNode_child
  eval v _ := S.spectatorValue star v
  ancestor_eval h v _ := S.spectatorValue_ancestor star h v
  zero_eval := by
    intro n v x h
    exact (h rfl).elim
  at_spectator := by
    intros
    rfl

def independentRow (i : Fin d) (hi : i ≠ star) : Row S star i where
  tree := S.forest.tree i
  zero := S.forest.zero i
  zero_child := S.forest.zero_child i
  eval _ x := x
  ancestor_eval := by intros; rfl
  zero_eval := by intros; rfl
  at_spectator := by
    intro n v x h
    exact (hi h).elim

abbrev responseTower (i : Fin d) :=
  ResponseTable.tower (pair S star i) 0 1

def responseRow (i : Fin d) (hi : i ≠ star) : Row S star i where
  tree := (responseTower S star i).ambient
  zero := (responseTower S star i).zeroNode
  zero_child := (responseTower S star i).zeroNode_child
  eval v x := ((responseTower S star i).decode x).value v
  ancestor_eval h v x :=
    ResponseTable.evaluate_ancestor (pair S star i) 0 1 h x v
  zero_eval := by
    intro n v x _
    change ((responseTower S star i).decode
      (⟨(responseTower S star i).zeroNode x.val, _⟩ :
        AtLevel (responseTower S star i).ambient (n + 1))).value v =
      S.forest.zeroStep i (((responseTower S star i).decode x).value
        (AtLevel.ancestor (S.spectatorTree star) (Nat.le_succ n) v))
    have he := congrArg (fun f : ResponseTable (pair S star i) 0 1 (n + 1) => f.value v)
      ((responseTower S star i).decode_zeroChild x)
    refine he.trans ?_
    exact ((responseTower S star i).decode x).zeroExtend_value v
  at_spectator := by
    intro n v x h
    exact (hi h).elim

def row (i : Fin d) : Row S star i := by
  classical
  by_cases hi : i = star
  · subst i
    exact spectatorRow S star
  · by_cases hp : i ∈ S.profiled
    · exact responseRow S star i hi
    · exact independentRow S star i hi

@[simp] theorem row_star : row S star star = spectatorRow S star := by
  classical
  simp [row]

theorem row_response (i : Fin d) (hi : i ≠ star) (hp : i ∈ S.profiled) :
    row S star i = responseRow S star i hi := by
  classical
  simp [row, hi, hp]

theorem row_independent (i : Fin d) (hi : i ≠ star) (hp : i ∉ S.profiled) :
    row S star i = independentRow S star i hi := by
  classical
  simp [row, hi, hp]

def forest : Forest d where
  tree i := (row S star i).tree
  zero i := (row S star i).zero
  zero_child i := (row S star i).zero_child

def evalNode {n : ℕ} (v : Controller S star n)
    (x : (forest S star).Node n) : S.forest.Node n :=
  ⟨x.1, (row S star x.1).eval v x.2⟩

def evalTuple {n : ℕ} (v : Controller S star n)
    (x : (forest S star).Tuple n) : S.forest.Tuple n :=
  fun i => (row S star i).eval v (x i)

theorem evalNode_ancestor {m n : ℕ} (h : m ≤ n) (v : Controller S star n)
    (x : (forest S star).Node n) :
    evalNode S star (AtLevel.ancestor (S.spectatorTree star) h v)
      ((forest S star).ancestor h x) =
        S.forest.ancestor h (evalNode S star v x) := by
  rcases x with ⟨i, x⟩
  change (⟨i, (row S star i).eval
    (AtLevel.ancestor (S.spectatorTree star) h v)
    (AtLevel.ancestor (row S star i).tree h x)⟩ : S.forest.Node m) =
    ⟨i, AtLevel.ancestor (S.forest.tree i) h ((row S star i).eval v x)⟩
  rw [(row S star i).ancestor_eval h v x]

theorem evalNode_star {n : ℕ} (v : Controller S star n)
    (x : AtLevel ((forest S star).tree star) n) :
    evalNode S star v ⟨star, x⟩ = spectatorNode S star v :=
  (row S star star).at_spectator v x rfl

theorem evalNode_zero {n : ℕ} (v : Controller S star (n + 1))
    (i : Fin d) (hi : i ≠ star) (x : AtLevel ((forest S star).tree i) n) :
    evalNode S star v ⟨i, (forest S star).zeroStep i x⟩ ∈ S.ignored n := by
  change (⟨i, (row S star i).eval v
    ((forest S star).zeroStep i x)⟩ : S.forest.Node (n + 1)) ∈ S.ignored n
  have he : (row S star i).eval v ((forest S star).zeroStep i x) =
      S.forest.zeroStep i ((row S star i).eval
        (AtLevel.ancestor (S.spectatorTree star) (Nat.le_succ n) v) x) :=
    (row S star i).zero_eval v x hi
  rw [he]
  exact S.zeroStep_ignored i _

/-- Package the spectator identification with its ancestor law,
rather than repeatedly rewrite dependent coordinate types. -/
structure ControllerIso (Q : Row S star star) where
  equiv : ∀ n, AtLevel Q.tree n ≃ Controller S star n
  ancestor : ∀ {m n : ℕ} (h : m ≤ n) (x : AtLevel Q.tree n),
    equiv m (AtLevel.ancestor Q.tree h x) =
      AtLevel.ancestor (S.spectatorTree star) h (equiv n x)

def controllerIso : ControllerIso S star (row S star star) := by
  rw [row_star]
  exact { equiv := fun n => Equiv.refl _
          ancestor := by intros; rfl }

def controllerEquiv (n : ℕ) :
    AtLevel ((forest S star).tree star) n ≃ Controller S star n :=
  (controllerIso S star).equiv n

theorem controllerEquiv_ancestor {m n : ℕ} (h : m ≤ n)
    (x : AtLevel ((forest S star).tree star) n) :
    controllerEquiv S star m (AtLevel.ancestor ((forest S star).tree star) h x) =
      AtLevel.ancestor (S.spectatorTree star) h (controllerEquiv S star n x) :=
  (controllerIso S star).ancestor h x

/-- The actual controller argument of a reduced tuple. -/
def chosenController {n : ℕ} (x : (forest S star).Tuple n) :
    Controller S star n :=
  controllerEquiv S star n (x star)

theorem eval_tupleSet {n : ℕ} (v : Controller S star n)
    (x : (forest S star).Tuple n) :
    evalNode S star v '' (forest S star).tupleSet x =
      S.forest.tupleSet (evalTuple S star v x) := by
  ext z
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, x i⟩, ⟨i, rfl⟩, rfl⟩

theorem controller_extension {m n : ℕ} (h : m ≤ n)
    (v : Controller S star m) :
    ∃ w : Controller S star n,
      AtLevel.ancestor (S.spectatorTree star) h w = v := by
  let w := (pair S star star).zeroTo 0 h v
  exact ⟨w, (pair S star star).ancestor_zeroTo 0 h v⟩

end Section
end
end AxiomatizedMilliken
