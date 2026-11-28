import AxiomatizedMilliken.FullSchedule
import AxiomatizedMilliken.Pigeonhole

/-!
# Protected continuation by completing the actual endpoint frontiers

Fix the full ambient prefix through the n-th selected level of X.
Use X's subsequent selected levels and its entire endpoint frontier
at each step as the prescribed part of a completed lift. In all
unused child directions use zero padding. This is the same mechanism
as joint cone grafting, but avoids constructing separate cone trees
and their synchronized restrictions. In the used sectors there are
no extra endpoints: induction on the common selected levels and the
unique-child-cone property give exact confinement to X.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace SingleTree.ProtectedTail
variable {S : System 1} (X : S.SafeStrong) (n : ℕ)

abbrev cut : ℕ := X.levels n

def levels (k : ℕ) : ℕ :=
  if k < cut X n then k else X.levels (n + (k - cut X n))

theorem levels_before {k : ℕ} (hk : k ≤ cut X n) : levels X n k = k := by
  by_cases h : k < cut X n
  · exact if_pos h
  · have he : k = cut X n := by omega
    subst k
    simp [levels, cut]

theorem levels_tail {k : ℕ} (hk : cut X n ≤ k) :
    levels X n k = X.levels (n + (k - cut X n)) :=
  if_neg (Nat.not_lt.mpr hk)

theorem levels_strict : StrictMono (levels X n) := by
  apply strictMono_nat_of_lt_succ
  intro k
  by_cases h : k < cut X n
  · rw [levels_before X n h.le, levels_before X n (by omega : k+1 ≤ cut X n)]
    omega
  · have h' : cut X n ≤ k := Nat.le_of_not_gt h
    rw [levels_tail X n h', levels_tail X n (by omega : cut X n ≤ k+1)]
    apply X.strict
    omega

def endpoints (k : ℕ) : Set (S.forest.Node (levels X n (k+1))) :=
  S.selectedNodes X.strong (levels X n (k+1))

theorem tail_next {k : ℕ} (hk : cut X n ≤ k) :
    levels X n (k+1) = X.levels (n + (k-cut X n)+1) := by
  rw [levels_tail X n (by omega : cut X n ≤ k+1)]
  congr 1
  omega

theorem endpoints_boring (k : ℕ) :
    S.BoringInterval (levels X n k + 1) (endpoints X n k) := by
  by_cases hk : k < cut X n
  · have he : levels X n k + 1 = levels X n (k+1) := by
      rw [levels_before X n hk.le, levels_before X n (by omega : k+1 ≤ cut X n)]
    exact (congrArg (fun l : ℕ => S.BoringInterval l (endpoints X n k)) he).mpr
      (S.interval_refl _)
  · have hk' := Nat.le_of_not_gt hk
    let t := n + (k-cut X n)
    have aux : ∀ (a b : ℕ), a = X.levels t → b = X.levels (t+1) →
        S.BoringInterval (a+1) (S.selectedNodes X.strong b) := by
      intro a b ha hb
      subst a
      subst b
      exact X.gaps_boring t
    exact aux _ _ (levels_tail X n hk') (tail_next X n hk')

theorem endpoints_injective (k : ℕ) (hk : cut X n ≤ k) :
    Set.InjOn (S.forest.ancestor
      (Nat.succ_le_of_lt (levels_strict X n (Nat.lt_succ_self k))))
      (endpoints X n k) := by
  let t := n + (k-cut X n)
  have aux : ∀ (a b : ℕ) (h : a+1 ≤ b), a = X.levels t →
      b = X.levels (t+1) →
      Set.InjOn (S.forest.ancestor h) (S.selectedNodes X.strong b) := by
    intro a b h ha hb
    subst a
    subst b
    exact S.strongFrontier_ancestor_injective X t
  exact aux _ _ _ (levels_tail X n hk) (tail_next X n hk)

def schedule : S.FullSchedule where
  levels := levels X n
  strict := levels_strict X n
  root i := ⟨⊥, ((S.forest.tree i).level_root).trans
    (levels_before X n (Nat.zero_le _)).symm⟩
  root_boring := by
    change S.BoringInterval 0 _
    have he := levels_before X n (Nat.zero_le (cut X n))
    intro t ht hn
    omega
  lift k := S.fullEndpointLift (Nat.succ_le_of_lt
    (levels_strict X n (Nat.lt_succ_self k))) (endpoints X n k)
      (endpoints_boring X n k)

def protectedTree : S.SafeStrong := (schedule X n).safeStrong

theorem fixes_prefix : FixesBefore S (protectedTree X n) (cut X n + 1) := by
  constructor
  · intro j hj
    exact levels_before X n (by omega)
  · intro j hj x
    exact (schedule X n).full_prefix (cut X n+1)
      (fun k hk => levels_before X n (by omega)) j hj 0 x.val x.property

/-- At every subsequent step, each actual X endpoint over a
mandatory child is chosen by the completed schedule. -/
theorem lift_exact (k : ℕ) (hk : cut X n ≤ k)
    (z : AtLevel (T S) (levels X n (k+1)))
    (hz : z.val ∈ (X.strong 0).carrier) :
    ((schedule X n).lift k).map 0
      ⟨AtLevel.ancestor (T S)
        (Nat.succ_le_of_lt (levels_strict X n (Nat.lt_succ_self k))) z,
        Set.mem_univ _⟩ = z :=
  S.fullEndpointLift_exact _ _ (endpoints_boring X n k)
    (endpoints_injective X n k hk) 0 z hz

/-- Induction on the selected levels of the protected tree:
every node above the used frontier is an X-node. -/
theorem tail_at (k : ℕ) :
    ∀ z : T S, z ∈ ((protectedTree X n).strong 0).carrier →
      (T S).level z = levels X n k →
      (∃ w ∈ (X.strong 0).sourceLevel n, w ≤ z) →
      z ∈ (X.strong 0).carrier := by
  induction k with
  | zero =>
      intro z hz hl hw
      obtain ⟨w,hw,hwz⟩ := hw
      have hwlev : (T S).level w = cut X n :=
        hw.2.trans (congrFun (X.synchronized 0) n)
      have hzero := levels_before X n (Nat.zero_le (cut X n))
      have hle := (T S).level_mono hwz
      have he : w = z := (T S).eq_of_le_of_level_eq hwz (by omega)
      rw [← he]
      exact hw.1
  | succ k ih =>
      intro z hz hzlev hw
      obtain ⟨w,hw,hwz⟩ := hw
      have hwlev : (T S).level w = cut X n :=
        hw.2.trans (congrFun (X.synchronized 0) n)
      by_cases hk : k < cut X n
      · have hfix := levels_before X n (by omega : k+1 ≤ cut X n)
        have hle := (T S).level_mono hwz
        have he : w = z := (T S).eq_of_le_of_level_eq hwz (by omega)
        rw [← he]
        exact hw.1
      · have hk' : cut X n ≤ k := Nat.le_of_not_gt hk
        let t := n + (k-cut X n)
        let Q := protectedTree X n
        have hlev : levels X n k = X.levels t := levels_tail X n hk'
        have hnext : levels X n (k+1) = X.levels (t+1) := tail_next X n hk'
        obtain ⟨p,hp,hpl,hpz⟩ := (Q.strong 0).predecessor_exists k z hz hzlev
        have hpl' : (T S).level p = levels X n k := hpl
        have hwp : w ≤ p := by
          rcases le_total_of_directed hwz hpz with hpw | hwp
          · have hlt : cut X n ≤ X.levels t :=
              X.strict.monotone (by dsimp [t]; omega)
            have hge : (T S).level w ≤ (T S).level p :=
              hwlev.le.trans (hlt.trans_eq (hpl'.trans hlev).symm)
            have he : p = w := (T S).eq_of_le_of_level_eq hpw
              (le_antisymm ((T S).level_mono hpw) hge)
            exact le_of_eq he.symm
          · exact hwp
        have hpX := ih p hp hpl' ⟨w,hw,hwp⟩
        have hpXlev : (T S).level p = (X.strong 0).levels t :=
          hpl'.trans (hlev.trans (congrFun (X.synchronized 0) t).symm)
        let child := AtLevel.ancestor (T S)
          (Nat.succ_le_of_lt (levels_strict X n (Nat.lt_succ_self k))) ⟨z,hzlev⟩
        have hcz : child.val ≤ z := AtLevel.ancestor_le _ _ _
        have hpc : p ≤ child.val := by
          rcases le_total_of_directed hpz hcz with hcp | hpc
          · have hc : (T S).level child.val = levels X n k + 1 := child.property
            have hh := (T S).level_mono hcp
            omega
          · exact hpc
        have hcov : p ⋖ child.val := by
          have hcl := child.property
          have hlt : p < child.val := by
            apply lt_of_le_of_ne hpc
            intro he
            rw [he,hcl] at hpl'
            omega
          refine ⟨hlt,?_⟩
          intro v hpv hvc
          have h1 := (T S).level_lt hpv
          have h2 := (T S).level_lt hvc
          omega
        obtain ⟨y,hy,hyuniq⟩ := (X.strong 0).successor_unique t p hpX hpXlev child.val hcov
        have hyl : (T S).level y = levels X n (k+1) :=
          hy.2.1.trans ((congrFun (X.synchronized 0) (t+1)).trans hnext.symm)
        let yAt : AtLevel (T S) (levels X n (k+1)) := ⟨y,hyl⟩
        have he : AtLevel.ancestor (T S)
            (Nat.succ_le_of_lt (levels_strict X n (Nat.lt_succ_self k))) yAt = child :=
          AtLevel.ancestor_eq_of_le _ _ _ _ hy.2.2
        let zAt : AtLevel (T S) (levels X n (k+1)) := ⟨z,hzlev⟩
        have hchild : AtLevel.ancestor (T S)
            (Nat.succ_le_of_lt (levels_strict X n (Nat.lt_succ_self k))) zAt = child := rfl
        have hmapY := lift_exact X n k hk' yAt hy.1
        have hmapZ := ((schedule X n).next_mem_iff 0 k zAt).mp hz
        have hm : ((schedule X n).lift k).map 0 ⟨child,Set.mem_univ _⟩ = yAt :=
          (congrArg (fun u : AtLevel (T S) (levels X n k+1) =>
            ((schedule X n).lift k).map 0 ⟨u,Set.mem_univ _⟩) he).symm.trans hmapY
        have hm' : ((schedule X n).lift k).map 0 ⟨child,Set.mem_univ _⟩ = zAt :=
          (congrArg (fun u : AtLevel (T S) (levels X n k+1) =>
            ((schedule X n).lift k).map 0 ⟨u,Set.mem_univ _⟩) hchild).symm.trans hmapZ.2
        have hyz : y = z := congrArg Subtype.val (hm.symm.trans hm')
        rw [← hyz]
        exact hy.1

theorem tail_confined :
    ∀ z ∈ ((protectedTree X n).strong 0).carrier,
      (∃ w ∈ (X.strong 0).sourceLevel n, w ≤ z) →
      z ∈ (X.strong 0).carrier := by
  intro z hz hw
  obtain ⟨k,hk⟩ := ((protectedTree X n).strong 0).carrier_levels z hz
  exact tail_at X n k z hz hk hw

end SingleTree.ProtectedTail
end
end AxiomatizedMilliken
