import AxiomatizedMilliken.LevelTower
import AxiomatizedMilliken.ResponseTable

/-!
# Singleton-admissible spectators

The controller tree used in the induction consists of exactly the
singleton-admissible nodes of the spectator coordinate. It is prefix
closed and pruned by zero extension. Its own height agrees with the
original ambient height.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace System
variable {d : ℕ} (S : System d) (i : Fin d)

/-- The singleton condition is tested against the original rule,
including all its history. -/
def Neutral {n : ℕ} (x : AtLevel (S.forest.tree i) n) : Prop :=
  S.BoringInterval 0 ({⟨i, x⟩} : Set (S.forest.Node n))

abbrev SpectatorLevel (n : ℕ) :=
  {x : AtLevel (S.forest.tree i) n // S.Neutral i x}

theorem neutral_ancestor {m n : ℕ} (h : m ≤ n)
    {x : AtLevel (S.forest.tree i) n} (hx : S.Neutral i x) :
    S.Neutral i (AtLevel.ancestor (S.forest.tree i) h x) := by
  have he := ((S.interval_split (Nat.zero_le m) h _).mp hx).1
  rw [Set.image_singleton] at he
  exact he

theorem neutral_zero {n : ℕ} {x : AtLevel (S.forest.tree i) n}
    (hx : S.Neutral i x) :
    S.Neutral i (S.forest.zeroStep i x) := by
  apply (S.interval_split (Nat.zero_le n) (Nat.le_succ n) _).mpr
  constructor
  · rw [Set.image_singleton]
    change S.BoringInterval 0
      ({⟨i, AtLevel.ancestor (S.forest.tree i) (Nat.le_succ n)
        (S.forest.zeroStep i x)⟩} : Set (S.forest.Node n))
    rw [S.forest.ancestor_zeroStep]
    exact hx
  · intro t ht hn
    have he : t = n := by omega
    subst t
    apply (S.rule n).boring_of_subset_ignored
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hz
    have hw' : w = (⟨i, S.forest.zeroStep i x⟩ : S.forest.Node (n + 1)) := hw
    subst w
    change (⟨i, AtLevel.ancestor (S.forest.tree i) _ (S.forest.zeroStep i x)⟩ :
      S.forest.Node (n + 1)) ∈ S.ignored n
    rw [AtLevel.ancestor_self]
    exact S.zeroStep_ignored i x

def spectatorTruncate {m n : ℕ} (h : m ≤ n) (x : S.SpectatorLevel i n) :
    S.SpectatorLevel i m :=
  ⟨AtLevel.ancestor (S.forest.tree i) h x.val, S.neutral_ancestor i h x.property⟩

def spectatorZero {n : ℕ} (x : S.SpectatorLevel i n) : S.SpectatorLevel i (n + 1) :=
  ⟨S.forest.zeroStep i x.val, S.neutral_zero i x.property⟩

def spectatorRoot : S.SpectatorLevel i 0 :=
  ⟨⟨⊥, (S.forest.tree i).level_root⟩, S.interval_refl _⟩

theorem spectatorRoot_unique (x : S.SpectatorLevel i 0) :
    x = S.spectatorRoot i := by
  apply Subtype.ext
  apply Subtype.ext
  exact ((S.forest.tree i).eq_of_le_of_level_eq bot_le
    ((S.forest.tree i).level_root.trans x.val.property.symm)).symm

def spectatorTower : LevelTower where
  Level := S.SpectatorLevel i
  finite := fun _ => inferInstance
  root := S.spectatorRoot i
  root_unique := S.spectatorRoot_unique i
  truncate := S.spectatorTruncate i
  truncate_self := by
    intro n x
    apply Subtype.ext
    exact AtLevel.ancestor_self _ _
  truncate_comp := by
    intro l m n hl hm x
    apply Subtype.ext
    exact AtLevel.ancestor_comp _ hl hm _
  zero := S.spectatorZero i
  truncate_zero := by
    intro n x
    apply Subtype.ext
    exact S.forest.ancestor_zeroStep i x.val

def spectatorTree : AmbientTree := (S.spectatorTower i).ambient

def spectatorLevelEquiv (n : ℕ) :
    AtLevel (S.spectatorTree i) n ≃ S.SpectatorLevel i n :=
  (S.spectatorTower i).levelEquiv n

def spectatorValue {n : ℕ} (x : AtLevel (S.spectatorTree i) n) :
    AtLevel (S.forest.tree i) n :=
  ((S.spectatorTower i).decode x).val

theorem spectatorValue_neutral {n : ℕ} (x : AtLevel (S.spectatorTree i) n) :
    S.Neutral i (S.spectatorValue i x) :=
  ((S.spectatorTower i).decode x).property

theorem spectatorValue_ancestor {m n : ℕ} (h : m ≤ n)
    (x : AtLevel (S.spectatorTree i) n) :
    S.spectatorValue i (AtLevel.ancestor (S.spectatorTree i) h x) =
      AtLevel.ancestor (S.forest.tree i) h (S.spectatorValue i x) := by
  exact congrArg (fun z : S.SpectatorLevel i m => z.val)
    ((S.spectatorTower i).decode_ancestor h x)

/-- Every admissible cell supplies a neutral spectator coordinate. -/
theorem admissible_neutral {n : ℕ} (x : S.forest.Tuple n)
    (hx : S.Admissible x) : S.Neutral i (x i) := by
  apply S.interval_mono _ hx
  intro z hz
  have he : z = (⟨i, x i⟩ : S.forest.Node n) := hz
  subst z
  exact ⟨i, rfl⟩

end System
end
end AxiomatizedMilliken
