import AxiomatizedMilliken.ConeFrontier
import AxiomatizedMilliken.FullSchedule

/-!
# Common-height cone graft

The protected ambient prefix is followed by the prescribed levels of
the cone family. At every boundary the completed lift from the decoded
endpoint frontier is used. There are no restrictions on the unused
cones, except literal zero padding.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Cone
variable {d e m : ℕ} (S : System d) (roots : Fin e → S.forest.Node m)
    (R : (system S roots).SafeStrong)

def graftLevels (k : ℕ) : ℕ :=
  if k < m then k else m + R.levels (k - m)

theorem graftLevels_before {k : ℕ} (hk : k < m) :
    graftLevels S roots R k = k := by
  unfold graftLevels
  exact if_pos hk

theorem graftLevels_after (k : ℕ) :
    graftLevels S roots R (m + k) = m + R.levels k := by
  unfold graftLevels
  have h : ¬ m + k < m := by omega
  rw [if_neg h, show m + k - m = k by omega]

theorem graftLevels_strict : StrictMono (graftLevels S roots R) := by
  apply strictMono_nat_of_lt_succ
  intro k
  by_cases hk : k + 1 < m
  · rw [graftLevels_before S roots R (by omega : k < m),
      graftLevels_before S roots R hk]
    omega
  · by_cases hkm : k < m
    · have he : k + 1 = m := by omega
      rw [graftLevels_before S roots R hkm, he]
      have hzero := graftLevels_after S roots R 0
      simp only [Nat.add_zero] at hzero
      rw [hzero]
      omega
    · have he : k = m + (k - m) := by omega
      have he' : k + 1 = m + (k - m + 1) := by omega
      calc
        graftLevels S roots R k = m + R.levels (k - m) := by
          conv_lhs => rw [he]
          exact graftLevels_after S roots R _
        _ < m + R.levels (k - m + 1) :=
          Nat.add_lt_add_left (R.strict (Nat.lt_succ_self _)) m
        _ = graftLevels S roots R (k + 1) := by
          conv_rhs => rw [he']
          exact (graftLevels_after S roots R _).symm

/-- Transport both levels of an actual lift along equality of their
indices. Keeping this operation explicit avoids dependent rewriting
of the selected frontier throughout the graft construction. -/
def castFullLift {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (L : S.Lift (n := a) (fun _ => Set.univ) b) :
    S.Lift (n := a') (fun _ => Set.univ) b' := by
  subst a'
  subst b'
  exact L

def graftLift (k : ℕ) :
    S.Lift (n := graftLevels S roots R k + 1) (fun _ => Set.univ)
      (graftLevels S roots R (k + 1)) := by
  by_cases hk : k + 1 < m
  · have ha : k + 1 = graftLevels S roots R k + 1 := by
      rw [graftLevels_before S roots R (by omega : k < m)]
    have hb : k + 1 = graftLevels S roots R (k + 1) :=
      (graftLevels_before S roots R hk).symm
    exact castFullLift S ha hb (S.zeroLift (le_refl (k + 1)) (fun _ => Set.univ))
  · by_cases hkm : k < m
    · have he : k + 1 = m := by omega
      have ha : m = graftLevels S roots R k + 1 := by
        rw [graftLevels_before S roots R hkm]
        exact he.symm
      have hb : m + R.levels 0 = graftLevels S roots R (k + 1) := by
        rw [he]
        simpa only [Nat.add_zero] using (graftLevels_after S roots R 0).symm
      exact castFullLift S ha hb (rootLift S roots R)
    · let j := k - m
      have he : k = m + j := by dsimp [j]; omega
      have he' : k + 1 = m + (j + 1) := by dsimp [j]; omega
      have ha : m + R.levels j + 1 = graftLevels S roots R k + 1 :=
        congrArg (fun n : ℕ => n + 1)
          ((graftLevels_after S roots R j).symm.trans
            (congrArg (graftLevels S roots R) he.symm))
      have hb : m + R.levels (j + 1) = graftLevels S roots R (k + 1) :=
        (graftLevels_after S roots R (j + 1)).symm.trans
          (congrArg (graftLevels S roots R) he'.symm)
      exact castFullLift S ha hb (gapLift S roots R j)

def graftRoot (hm : 0 < m) : S.forest.Tuple (graftLevels S roots R 0) :=
  fun i => ⟨⊥, ((S.forest.tree i).level_root).trans
    (graftLevels_before S roots R hm).symm⟩

def graftSchedule (hm : 0 < m) : S.FullSchedule where
  levels := graftLevels S roots R
  strict := graftLevels_strict S roots R
  root := graftRoot S roots R hm
  root_boring := by
    change S.BoringInterval 0 (S.forest.tupleSet (graftRoot S roots R hm))
    intro t ht hn
    have h0 := graftLevels_before S roots R hm
    omega
  lift := graftLift S roots R

def graft (hm : 0 < m) : S.SafeStrong :=
  (graftSchedule S roots R hm).safeStrong

theorem graft_levels (hm : 0 < m) :
    (graft S roots R hm).levels = graftLevels S roots R := rfl

theorem graft_protected (hm : 0 < m) (k : ℕ) (hk : k < m)
    (i : Fin d) (x : S.forest.tree i) (hx : (S.forest.tree i).level x = k) :
    x ∈ ((graft S roots R hm).strong i).carrier :=
  (graftSchedule S roots R hm).full_prefix m
    (fun _ h => graftLevels_before S roots R h) k hk i x hx

end Cone
end
end AxiomatizedMilliken
