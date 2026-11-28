import AxiomatizedMilliken.LevelTower
import AxiomatizedMilliken.ResponseTable

/-!
# Response-map trees are actual locally finite rooted trees

The level tower constructor packages the coherent response tables into
Mathlib.RootedTree. The distinguished child is pointwise zero extension.
No additional combinatorial theorem is used.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace ResponseTable
variable {d : ℕ} (F : Forest d) (controller row : Fin d)

def tower : LevelTower where
  Level := ResponseTable F controller row
  finite := fun _ => ResponseTable.finite
  root := ResponseTable.root F controller row
  root_unique := ResponseTable.root_unique
  truncate h f := f.truncate h
  truncate_self := ResponseTable.truncate_self
  truncate_comp hl hm f := f.truncate_comp hl hm
  zero f := f.zeroExtend
  truncate_zero := ResponseTable.truncate_zeroExtend

def ambient : AmbientTree := (tower F controller row).ambient

def tableAt {n : ℕ} (x : AtLevel (ambient F controller row) n) :
    ResponseTable F controller row n :=
  (tower F controller row).decode x

theorem tableAt_ancestor {m n : ℕ} (h : m ≤ n)
    (x : AtLevel (ambient F controller row) n) :
    tableAt F controller row (AtLevel.ancestor (ambient F controller row) h x) =
      (tableAt F controller row x).truncate h :=
  (tower F controller row).decode_ancestor h x

theorem evaluate_ancestor {m n : ℕ} (h : m ≤ n)
    (x : AtLevel (ambient F controller row) n)
    (v : AtLevel (F.tree controller) n) :
    (tableAt F controller row (AtLevel.ancestor (ambient F controller row) h x)).value
      (AtLevel.ancestor (F.tree controller) h v) =
        AtLevel.ancestor (F.tree row) h ((tableAt F controller row x).value v) := by
  rw [tableAt_ancestor]
  exact (tableAt F controller row x).truncate_value_ancestor h v

/-- All genuine response tables occur, with no extra nodes or
discarded response choices. -/
def tableLevelEquiv (n : ℕ) :
    AtLevel (ambient F controller row) n ≃ ResponseTable F controller row n :=
  (tower F controller row).levelEquiv n

theorem zero_tableAt {n : ℕ} (f : ResponseTable F controller row n)
    (v : AtLevel (F.tree controller) (n + 1)) :
    (tableAt F controller row ((tower F controller row).encode f.zeroExtend)).value v =
      F.zeroStep row (f.value (AtLevel.ancestor (F.tree controller) (Nat.le_succ n) v)) := by
  change ((tower F controller row).decode ((tower F controller row).encode f.zeroExtend)).value v = _
  exact (congrArg (fun g : ResponseTable F controller row (n + 1) => g.value v)
    ((tower F controller row).decode_encode f.zeroExtend)).trans (f.zeroExtend_value v)

end ResponseTable
end
end AxiomatizedMilliken
