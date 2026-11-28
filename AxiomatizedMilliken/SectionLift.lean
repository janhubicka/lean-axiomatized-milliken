import AxiomatizedMilliken.SectionSystem
import AxiomatizedMilliken.LiftCompletion

/-!
# Admissibility of prescribed paths and evaluation of complete lifts

Separate the two logical uses of the reduced system. Admissibility
of a cell is a pathwise assertion; joint safety of a lift is an
assertion about the entire reduced demand frontier. Neither assertion
is inferred from the other.

The hypotheses of prescribed_admissible are supplied by the actual
prescribed-path table construction. evaluatedLift needs representations
of ALL active demands, even those in no admissible cell.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Forest
variable {d : ℕ} (F : Forest d)

def ancestorTuple {m n : ℕ} (h : m ≤ n) (x : F.Tuple n) : F.Tuple m :=
  fun i => AtLevel.ancestor (F.tree i) h (x i)

theorem ancestor_tupleSet {m n : ℕ} (h : m ≤ n) (x : F.Tuple n) :
    F.ancestor h '' F.tupleSet x = F.tupleSet (F.ancestorTuple h x) := by
  ext z
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact ⟨⟨i, x i⟩, ⟨i, rfl⟩, rfl⟩

end Forest

namespace Section
variable {d : ℕ} (S : System d) (star : Fin d)

/-- A chosen-path evaluation, together with off-path zero steps,
is enough for the full universal admissibility condition.

This is stated at the level of the actual reduced system: the
earlier table tuple must be legal, and the chosen evaluation
must be legal in the old system. Away from the chosen controller
path the response endpoints (except the spectator) are ignored.
-/
theorem prescribed_admissible {r n : ℕ} (hr : r ≤ n)
    (x : (forest S star).Tuple n) (v : Controller S star n)
    (hbase : (system S star).Admissible ((forest S star).ancestorTuple hr x))
    (hchosen : S.Admissible (evalTuple S star v x))
    (hoff : ∀ (t : ℕ) (hrt : r ≤ t) (ht : t < n)
      (w : Controller S star (t + 1)),
      w ≠ AtLevel.ancestor (S.spectatorTree star) (Nat.succ_le_of_lt ht) v →
      ∀ i : Fin d, i ≠ star →
        evalNode S star w
          ⟨i, AtLevel.ancestor ((forest S star).tree i)
            (Nat.succ_le_of_lt ht) (x i)⟩ ∈ S.ignored t) :
    (system S star).Admissible x := by
  change (system S star).BoringInterval 0 ((forest S star).tupleSet x)
  apply ((system S star).interval_split (Nat.zero_le r) hr _).mpr
  constructor
  · change (system S star).BoringInterval 0
      ((forest S star).ancestor hr '' (forest S star).tupleSet x)
    exact (congrArg ((system S star).BoringInterval 0)
      (Forest.ancestor_tupleSet (forest S star) hr x)).mpr hbase
  · intro t ht hrt
    apply (boringStep_iff S star t _).mpr
    intro w
    change S.BoringStep t (evalFrontier S star w
      ((forest S star).ancestor (Nat.succ_le_of_lt ht) '' (forest S star).tupleSet x))
    by_cases hw : w = AtLevel.ancestor (S.spectatorTree star) (Nat.succ_le_of_lt ht) v
    · rw [hw, evalFrontier_ancestor S star (Nat.succ_le_of_lt ht) v,
        evalFrontier_tuple S star v x]
      exact hchosen t ht (Nat.zero_le t)
    · have he := Forest.ancestor_tupleSet (forest S star) (Nat.succ_le_of_lt ht) x
      apply (congrArg (fun Y : Set ((forest S star).Node (t + 1)) =>
        S.BoringStep t (evalFrontier S star w Y)) he).mpr
      have hs := spectator_lastStep S star t w
      apply (S.rule t).downward _ hs
      intro z hz
      refine ⟨?_, hz.2⟩
      have hnz := hz.2
      have hmem := hz.1
      change z ∈ evalNode S star w ''
        (forest S star).tupleSet ((forest S star).ancestorTuple
          (Nat.succ_le_of_lt ht) x) ∪ {spectatorNode S star w} at hmem
      rcases hmem with hmem | hmem
      · obtain ⟨_, ⟨i, rfl⟩, rfl⟩ := hmem
        by_cases hi : i = star
        · subst i
          exact evalNode_star S star w _
        · exact (hnz (hoff t hrt ht w hw i hi)).elim
      · exact hmem

/-- Transport a family of extending reduced endpoints along a single
controller extension. The evaluation follows the old ancestor map. -/
theorem eval_extends {n H : ℕ} (hn : n ≤ H) (v : Controller S star H)
    (i : Fin d) (x : AtLevel ((forest S star).tree i) n)
    (y : AtLevel ((forest S star).tree i) H)
    (hxy : x.val ≤ y.val) :
    ((row S star i).eval (AtLevel.ancestor (S.spectatorTree star) hn v) x).val ≤
      ((row S star i).eval v y).val := by
  have he := AtLevel.ancestor_eq_of_le ((forest S star).tree i) hn x y hxy
  have h : (row S star i).eval
      (AtLevel.ancestor (S.spectatorTree star) hn v) x =
        AtLevel.ancestor (S.forest.tree i) hn ((row S star i).eval v y) :=
    (congrArg ((row S star i).eval
      (AtLevel.ancestor (S.spectatorTree star) hn v)) he).symm.trans
      ((row S star i).ancestor_eval hn v y)
  rw [h]
  exact AtLevel.ancestor_le _ _ _

/-- The active original demands are represented by reduced demands
at the controller's old endpoint. Evaluation of the entire safe
reduced lift gives an actual safe lift in the old system.
This works independently of any colouring or path admissibility.
-/
def evaluatedLift {n H : ℕ} (hn : n ≤ H)
    {X : S.Demands n} {Y : (system S star).Demands n}
    (L : (system S star).Lift Y H) (v : Controller S star H)
    (rep : (i : Fin d) → {a // a ∈ X i} → {b // b ∈ Y i})
    (hrep : ∀ i x,
      (row S star i).eval (AtLevel.ancestor (S.spectatorTree star) hn v)
        (rep i x).val = x.val) : S.Lift X H where
  map i x := (row S star i).eval v (L.map i (rep i x))
  extends_node i x := by
    have he := eval_extends S star hn v i (rep i x).val
      (L.map i (rep i x)) (L.extends_node i (rep i x))
    rw [hrep i x] at he
    exact he
  boring := by
    have hb := (boringInterval_iff S star _).mp L.boring v
    apply S.interval_mono _ hb
    rintro z ⟨⟨i, x⟩, rfl⟩
    apply Or.inl
    refine ⟨⟨i, L.map i (rep i x)⟩, ?_, rfl⟩
    exact ⟨⟨i, rep i x⟩, rfl⟩

/-- An evaluated active lift can be completed to all original demands.
In particular, other spectator nodes follow literal zero paths. -/
def evaluatedCompletedLift {n H : ℕ} (hn : n ≤ H)
    {X : S.Demands n} {Y : (system S star).Demands n}
    (L : (system S star).Lift Y H) (v : Controller S star H)
    (rep : (i : Fin d) → {a // a ∈ X i} → {b // b ∈ Y i})
    (hrep : ∀ i x,
      (row S star i).eval (AtLevel.ancestor (S.spectatorTree star) hn v)
        (rep i x).val = x.val)
    (Z : S.Demands n) : S.Lift Z H :=
  (evaluatedLift S star hn L v rep hrep).complete hn Z

theorem evaluatedCompletedLift_zero {n H : ℕ} (hn : n ≤ H)
    {X : S.Demands n} {Y : (system S star).Demands n}
    (L : (system S star).Lift Y H) (v : Controller S star H)
    (rep : (i : Fin d) → {a // a ∈ X i} → {b // b ∈ Y i})
    (hrep : ∀ i x,
      (row S star i).eval (AtLevel.ancestor (S.spectatorTree star) hn v)
        (rep i x).val = x.val)
    (Z : S.Demands n) (i : Fin d) (x : {a // a ∈ Z i})
    (hx : x.val ∉ X i) :
    (evaluatedCompletedLift S star hn L v rep hrep Z).map i x =
      S.forest.zeroTo i hn x.val :=
  (evaluatedLift S star hn L v rep hrep).complete_zero hn Z i x hx

end Section
end
end AxiomatizedMilliken
