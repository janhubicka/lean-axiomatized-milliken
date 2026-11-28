import AxiomatizedMilliken.LevelTower
import AxiomatizedMilliken.ShapeGeometry
import AxiomatizedMilliken.Statements
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Full finite-alphabet word trees

The geometric realization, alphabet labelling and distinguished
zero child are independent of profile certificates. This lets CI
check the actual tree and the examples in parallel with the general
profile-representation proof.
-/

namespace AxiomatizedMilliken.Applications.WordProfiles
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.SingleTree
noncomputable section

variable {α : Type} [Finite α] (zero : α)

abbrev Word (n : ℕ) := Fin n → α

abbrev tower : LevelTower where
  Level := Word (α := α)
  finite := fun _ => inferInstance
  root := Fin.elim0
  root_unique := by
    intro w
    funext i
    exact Fin.elim0 i
  truncate h w := fun i => w (Fin.castLE h i)
  truncate_self := by
    intro n w
    funext i
    rfl
  truncate_comp := by
    intro l m n hl hm w
    funext i
    rfl
  zero w := Fin.snoc w zero
  truncate_zero := by
    intro n w
    funext i
    change Fin.snoc (α := fun _ : Fin (n+1) => α) w zero i.castSucc = w i
    exact Fin.snoc_castSucc (α := fun _ : Fin (n+1) => α) zero w i

abbrev forest : Forest 1 where
  tree := fun _ => (tower zero).ambient
  zero := fun _ => (tower zero).zeroNode
  zero_child := fun _ => (tower zero).zeroNode_child

abbrev template : System 1 where
  forest := forest zero
  profiled := Finset.univ
  rule := fun _ => {
    allowed := Set.univ
    empty_mem := Set.mem_univ _
    downward := fun _ _ => Set.mem_univ _ }

abbrev tree := (tower zero).ambient

def appendNode (x : tree zero) (a : α) : tree zero :=
  ⟨x.rank+1, Fin.snoc x.data a⟩

theorem appendNode_covBy (x : tree zero) (a : α) :
    x ⋖ appendNode zero x a := by
  apply ((tower zero).covBy_iff _ _).mpr
  refine ⟨?_,rfl⟩
  apply ((tower zero).le_def _ _).mpr
  refine ⟨Nat.le_succ _,?_⟩
  funext i
  change Fin.snoc (α := fun _ : Fin (x.rank+1) => α) x.data a i.castSucc = x.data i
  exact Fin.snoc_castSucc (α := fun _ : Fin (x.rank+1) => α) a x.data i

theorem appendNode_injective (x : tree zero) :
    Function.Injective (appendNode zero x) := by
  intro a b h
  have he : (⟨appendNode zero x a,(tower zero).level_eq_rank _⟩ :
      AtLevel (tree zero) (x.rank+1)) =
    ⟨appendNode zero x b,(tower zero).level_eq_rank _⟩ := Subtype.ext h
  have hw := congrArg ((tower zero).decode) he
  change Fin.snoc (α := fun _ : Fin (x.rank+1) => α) x.data a =
    Fin.snoc (α := fun _ : Fin (x.rank+1) => α) x.data b at hw
  have hl := congrFun hw (Fin.last x.rank)
  simpa only [Fin.snoc_last] using hl

theorem appendNode_surjective_child (x : tree zero) (y : tree zero)
    (hy : x ⋖ y) : ∃ a, appendNode zero x a = y := by
  obtain ⟨hxy,hr⟩ := ((tower zero).covBy_iff _ _).mp hy
  rcases x with ⟨n,w⟩
  rcases y with ⟨m,v⟩
  change m = n+1 at hr
  subst m
  obtain ⟨_,he⟩ := ((tower zero).le_def _ _).mp hxy
  have hinit : Fin.init v = w := by
    exact he
  refine ⟨v (Fin.last n),?_⟩
  have hw : Fin.snoc w (v (Fin.last n)) = v := by
    rw [← hinit,Fin.snoc_init_self]
  exact congrArg (fun z : Word (α := α) (n+1) =>
    (⟨n+1,z⟩ : (tower zero).Node)) hw

/-- Literal alphabet labelling of the actual children. -/
def labelling : Shape.Labelling (tree zero) α where
  child x := Equiv.ofBijective
    (fun a => (⟨appendNode zero x a,appendNode_covBy zero x a⟩ :
      ChildIndex (tree zero) x)) (by
      constructor
      · intro a b h
        exact appendNode_injective zero x (congrArg Subtype.val h)
      · intro y
        obtain ⟨a,ha⟩ := appendNode_surjective_child zero x y.val y.property
        exact ⟨a,Subtype.ext ha⟩)

theorem labelling_childValue (x : tree zero) (a : α) :
    (labelling zero).childValue x a = appendNode zero x a := rfl

def appendAt {n : ℕ} (x : AtLevel (tree zero) n) (a : α) :
    AtLevel (tree zero) (n+1) :=
  (tower zero).encode (Fin.snoc ((tower zero).decode x) a)

theorem appendAt_val {n : ℕ} (x : AtLevel (tree zero) n) (a : α) :
    (appendAt zero x a).val = (labelling zero).childValue x.val a := by
  have he := congrArg Subtype.val ((tower zero).encode_decode x)
  calc
    (appendAt zero x a).val =
        appendNode zero ((tower zero).encode ((tower zero).decode x)).val a := rfl
    _ = appendNode zero x.val a := congrArg (fun y => appendNode zero y a) he
    _ = (labelling zero).childValue x.val a := (labelling_childValue zero x.val a).symm

theorem appendAt_last {n : ℕ} (x : AtLevel (tree zero) n) (a : α) :
    (tower zero).decode (appendAt zero x a) (Fin.last n) = a := by
  unfold appendAt
  rw [(tower zero).decode_encode]
  exact Fin.snoc_last _ _

theorem appendAt_split {n : ℕ} (x : AtLevel (tree zero) (n+1)) :
    appendAt zero (AtLevel.ancestor (tree zero) (Nat.le_succ n) x)
      ((tower zero).decode x (Fin.last n)) = x := by
  apply ((tower zero).levelEquiv (n+1)).injective
  change (tower zero).decode (appendAt zero _ _) = (tower zero).decode x
  unfold appendAt
  rw [(tower zero).decode_encode,(tower zero).decode_ancestor]
  change Fin.snoc (Fin.init ((tower zero).decode x))
    ((tower zero).decode x (Fin.last n)) = (tower zero).decode x
  exact Fin.snoc_init_self ((tower zero).decode x)

theorem zeroStep_last (i : Fin 1) {n : ℕ}
    (x : AtLevel ((forest zero).tree i) n) :
    (tower zero).decode ((forest zero).zeroStep i x) (Fin.last n) = zero := by
  let w := (tower zero).decode x
  have he : (tower zero).encode w = x := (tower zero).encode_decode x
  have hs : (forest zero).zeroStep i x = (tower zero).encode (Fin.snoc w zero) := by
    calc
      (forest zero).zeroStep i x =
          (forest zero).zeroStep i ((tower zero).encode w) :=
        congrArg ((forest zero).zeroStep i) he.symm
      _ = (tower zero).encode (Fin.snoc w zero) := rfl
  rw [hs,(tower zero).decode_encode]
  exact Fin.snoc_last _ _

/-- Ignored endpoints in the single constrained word tree are
exactly zero children, and hence their last letter is zero. -/
theorem ignored_last_zero {n : ℕ} (x : (forest zero).Node (n+1))
    (hx : x ∈ (template zero).ignored n) :
    (tower zero).decode x.2 (Fin.last n) = zero := by
  rcases x with ⟨i,x⟩
  rcases hx with hi | ⟨y,hy⟩
  · exact (hi (Finset.mem_univ _)).elim
  · have he : (forest zero).zeroStep i y = x := Subtype.ext hy
    rw [← he]
    exact zeroStep_last zero i y


theorem appendAt_ancestor {n : ℕ} (x : AtLevel (tree zero) n) (a : α) :
    AtLevel.ancestor (tree zero) (Nat.le_succ n) (appendAt zero x a) = x := by
  apply ((tower zero).levelEquiv n).injective
  change (tower zero).decode (AtLevel.ancestor (tree zero) (Nat.le_succ n)
    (appendAt zero x a)) = (tower zero).decode x
  rw [(tower zero).decode_ancestor]
  unfold appendAt
  rw [(tower zero).decode_encode]
  funext i
  change Fin.snoc (α := fun _ : Fin (n+1) => α)
    ((tower zero).decode x) a i.castSucc = (tower zero).decode x i
  exact Fin.snoc_castSucc (α := fun _ : Fin (n+1) => α) a ((tower zero).decode x) i

end
end AxiomatizedMilliken.Applications.WordProfiles
