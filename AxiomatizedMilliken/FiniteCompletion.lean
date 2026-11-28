import AxiomatizedMilliken.Density

/-!
# Intrinsic finite boring trees have safe infinite realizations

A finite intrinsic witness is not assumed to have an infinite
realization. Keep its finite carrier, and retain every ambient node
above its last frontier. The resulting infinite strong subtree has
no additional skipped levels after the finite part.

This proof needs no dense-matrix theorem or fusion.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace FiniteCompletion
variable {T : AmbientTree} {n : ℕ} (W : IntrinsicFiniteWitness T (n + 1))

def last : ℕ := W.levels ⟨n, Nat.lt_succ_self n⟩

def levels (j : ℕ) : ℕ :=
  if hj : j ≤ n then W.levels ⟨j, Nat.lt_succ_of_le hj⟩
  else last W + (j - n)

theorem levels_old {j : ℕ} (hj : j ≤ n) :
    levels W j = W.levels ⟨j, Nat.lt_succ_of_le hj⟩ := by
  unfold levels
  exact dif_pos hj

theorem levels_tail {j : ℕ} (hj : n ≤ j) :
    levels W j = last W + (j - n) := by
  by_cases he : j = n
  · subst j
    rw [levels_old W le_rfl]
    simp [last]
  · have hh : ¬ j ≤ n := by omega
    unfold levels
    exact dif_neg hh

theorem levels_strict : StrictMono (levels W) := by
  apply strictMono_nat_of_lt_succ
  intro j
  by_cases hj : j < n
  · rw [levels_old W hj.le, levels_old W (Nat.succ_le_of_lt hj)]
    exact W.levels_strictMono (show (⟨j, _⟩ : Fin (n + 1)) < ⟨j+1, _⟩ from Nat.lt_succ_self j)
  · have he : n ≤ j := Nat.le_of_not_gt hj
    rw [levels_tail W he, levels_tail W (he.trans (Nat.le_succ j))]
    omega

def carrier : Set T :=
  W.carrier ∪ {x | ∃ y ∈ W.lastFrontier, y ≤ x}

/-- A new tail node at or before the old terminal level must
already be an old terminal node. -/
theorem old_of_mem_le_last {x : T} (hx : x ∈ carrier W)
    (hl : T.level x ≤ last W) : x ∈ W.carrier := by
  rcases hx with hx | ⟨y, hy, hyx⟩
  · exact hx
  · have hl' : T.level y = last W := hy.2
    have hmono := T.level_mono hyx
    have he : T.level y = T.level x := by omega
    have he' := T.eq_of_le_of_level_eq hyx he
    exact he' ▸ hy.1

/-- A retained node at or after the terminal level is above
a node of the original terminal frontier. -/
theorem tail_of_mem_last_le {x : T} (hx : x ∈ carrier W)
    (hl : last W ≤ T.level x) : ∃ y ∈ W.lastFrontier, y ≤ x := by
  rcases hx with hx | hx
  · have hl' := W.level_le_last hx
    have he : T.level x = last W := le_antisymm hl' hl
    exact ⟨x, ⟨hx, he⟩, le_rfl⟩
  · exact hx

theorem tail_ancestor {x y : T} (hy : y ∈ W.lastFrontier) (hyx : y ≤ x)
    (j : ℕ) (hj : last W ≤ j) (hjx : j ≤ T.level x) :
    (AtLevel.ancestor T hjx ⟨x, rfl⟩).val ∈ carrier W := by
  let p := AtLevel.ancestor T hjx ⟨x, rfl⟩
  have hp := AtLevel.ancestor_le T hjx ⟨x, rfl⟩
  have hyl : T.level y = last W := hy.2
  have hle : y ≤ p.val := by
    rcases le_total_of_directed hyx hp with hc | hc
    · have hl : T.level p.val ≤ T.level y := T.level_mono hc
      have hpl : T.level p.val = j := p.property
      have he : T.level p.val = T.level y := by omega
      exact le_of_eq (T.eq_of_le_of_level_eq hc he).symm
    · exact hc
  exact Or.inr ⟨y, hy, hle⟩

def extend : StrongSubtree T where
  carrier := carrier W
  levels := levels W
  levels_strictMono := levels_strict W
  root := W.root
  root_mem := Or.inl (W.root_mem (Nat.zero_lt_succ n))
  root_level := (W.root_level (Nat.zero_lt_succ n)).trans (levels_old W (Nat.zero_le n)).symm
  root_below := by
    intro x hx
    rcases hx with hx | ⟨y, hy, hyx⟩
    · exact W.root_below x hx
    · exact (W.root_below y hy.1).trans hyx
  carrier_levels := by
    intro x hx
    rcases hx with hx | ⟨y, hy, hyx⟩
    · obtain ⟨j, hj⟩ := W.carrier_levels x hx
      exact ⟨j.val, hj.trans (levels_old W (Nat.le_of_lt_succ j.isLt)).symm⟩
    · have h := T.level_mono hyx
      have hyl : T.level y = last W := hy.2
      let j := n + (T.level x - last W)
      have hj : n ≤ j := by dsimp [j]; omega
      refine ⟨j, ?_⟩
      rw [levels_tail W hj]
      dsimp [j]
      omega
  predecessor_exists := by
    intro j x hx hxl
    by_cases hj : j < n
    · have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
      have hlev : T.level x = W.levels ⟨j+1, by omega⟩ :=
        hxl.trans (levels_old W hj')
      have hx' : x ∈ W.carrier := old_of_mem_le_last W hx (by
        rw [hxl]
        have hle := (levels_strict W).monotone hj'
        rw [levels_tail W (le_refl n), Nat.sub_self, Nat.add_zero] at hle
        exact hle)
      obtain ⟨p, hp, hpl, hpx⟩ := W.predecessor_exists j (by omega) x hx' hlev
      exact ⟨p, Or.inl hp, hpl.trans (levels_old W hj.le).symm, hpx⟩
    · have hj' : n ≤ j := Nat.le_of_not_gt hj
      have hnext : T.level x = last W + (j + 1 - n) :=
        hxl.trans (levels_tail W (hj'.trans (Nat.le_succ j)))
      have hcur : levels W j = last W + (j - n) := levels_tail W hj'
      obtain ⟨y, hy, hyx⟩ := tail_of_mem_last_le W hx (by omega)
      have he : levels W j ≤ T.level x := by omega
      let p := AtLevel.ancestor T he ⟨x, rfl⟩
      exact ⟨p.val, tail_ancestor W hy hyx _ (by omega) he, p.property,
        AtLevel.ancestor_le T he ⟨x, rfl⟩⟩
  successor_unique := by
    intro j x hx hxl y hxy
    by_cases hj : j < n
    · have hj' : j + 1 ≤ n := Nat.succ_le_of_lt hj
      have hlast : levels W (j+1) ≤ last W := by
        have he := (levels_strict W).monotone hj'
        rw [levels_tail W (le_refl n), Nat.sub_self, Nat.add_zero] at he
        exact he
      have hx' : x ∈ W.carrier := old_of_mem_le_last W hx
        (hxl.le.trans ((levels_strict W).monotone (Nat.le_succ j) |>.trans hlast))
      obtain ⟨z, hz, huniq⟩ := W.successor_unique j (by omega) x hx'
        (hxl.trans (levels_old W hj.le)) y hxy
      refine ⟨z, ⟨Or.inl hz.1, hz.2.1.trans (levels_old W hj').symm, hz.2.2⟩, ?_⟩
      intro w hw
      exact huniq w ⟨old_of_mem_le_last W hw.1 (hw.2.1.le.trans hlast),
        hw.2.1.trans (levels_old W hj'), hw.2.2⟩
    · have hj' : n ≤ j := Nat.le_of_not_gt hj
      have hcur : levels W j = last W + (j - n) := levels_tail W hj'
      have hnext : levels W (j+1) = last W + (j+1-n) :=
        levels_tail W (hj'.trans (Nat.le_succ j))
      have hy : T.level y = levels W (j+1) := by
        have hh : T.level y = levels W j + 1 :=
          (T.level_covBy hxy).trans (congrArg (fun a : ℕ => a+1) hxl)
        omega
      obtain ⟨z, hz, hzx⟩ := tail_of_mem_last_le W hx (by omega)
      refine ⟨y, ⟨Or.inr ⟨z, hz, hzx.trans hxy.le⟩, hy, le_rfl⟩, ?_⟩
      intro w hw
      exact (T.eq_of_le_of_level_eq hw.2.2 (hy.trans hw.2.1.symm)).symm

theorem extend_initialPart : (extend W).initialPart (n + 1) = W.carrier := by
  ext x
  constructor
  · rintro ⟨hx, j, hj, hlev⟩
    apply old_of_mem_le_last W hx
    change T.level x = levels W j at hlev
    rw [hlev]
    have h := (levels_strict W).monotone (Nat.le_of_lt_succ hj)
    rw [levels_tail W (le_refl n), Nat.sub_self, Nat.add_zero] at h
    exact h
  · intro hx
    obtain ⟨j, hj⟩ := W.carrier_levels x hx
    exact ⟨Or.inl hx, j.val, j.isLt,
      hj.trans (levels_old W (Nat.le_of_lt_succ j.isLt)).symm⟩

theorem extend_at_old_level (j : Fin (n+1)) {x : T}
    (hl : T.level x = W.levels j) :
    x ∈ (extend W).carrier ↔ x ∈ W.carrier := by
  constructor
  · intro hx
    apply old_of_mem_le_last W hx
    rw [hl]
    exact W.levels_strictMono.monotone
      (show j ≤ (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)) from Nat.le_of_lt_succ j.isLt)
  · exact Or.inl

end FiniteCompletion

namespace SingleTree

variable (S : System 1)

/-- Package a single actual strong tree as a synchronized family.
The only coordinate is 0. -/
def singleRows (R : StrongSubtree (T S)) (i : Fin 1) :
    StrongSubtree (S.forest.tree i) := (Subsingleton.elim (0 : Fin 1) i) ▸ R

@[simp] theorem singleRows_zero (R : StrongSubtree (T S)) :
    singleRows S R 0 = R := rfl

theorem singleRows_levels (R : StrongSubtree (T S)) (i : Fin 1) :
    (singleRows S R i).levels = R.levels := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

theorem selected_singleRows (R : StrongSubtree (T S)) (h : ℕ) :
    S.selectedNodes (singleRows S R) h = levelCarrier S R.carrier h := by
  ext z
  rcases z with ⟨i, x⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    have he' : y = x := eq_of_heq (Sigma.mk.inj he).2
    exact he' ▸ hy

def ofSafe (R : S.SafeStrong) (k : ℕ) : FiniteBoringApprox S k := by
  let W := intrinsicWitnessOfStrong (R.strong 0) k
  refine ⟨⟨W.carrier, ⟨W, rfl⟩⟩, W, rfl, ?_, ?_⟩
  · intro hk
    have hs : (R.strong 0).levels = R.levels := R.synchronized 0
    change S.BoringInterval 0 (levelCarrier S W.carrier ((R.strong 0).levels 0))
    rw [hs]
    apply S.interval_mono _ R.root_boring
    rintro z ⟨x, hx, rfl⟩
    exact hx.1
  · intro j hj
    have hs : (R.strong 0).levels = R.levels := R.synchronized 0
    change S.BoringInterval ((R.strong 0).levels j + 1)
      (levelCarrier S W.carrier ((R.strong 0).levels (j+1)))
    rw [hs]
    apply S.interval_mono _ (R.gaps_boring j)
    rintro z ⟨x, hx, rfl⟩
    exact hx.1

theorem ofSafe_carrier (R : S.SafeStrong) (k : ℕ) :
    (ofSafe S R k).val.carrier = (R.strong 0).initialPart k := rfl

/-- Every intrinsic finite boring strong subtree is the initial
part of an actual safe infinite strong subtree. -/
theorem exists_safe_realization {k : ℕ} (a : FiniteBoringApprox S k) :
    ∃ R : S.SafeStrong, (R.strong 0).initialPart k = a.val.carrier := by
  obtain ⟨W, hW, hroot, hgap⟩ := a.property
  cases k with
  | zero =>
      exact ⟨S.identitySafeStrong, by rw [StrongSubtree.initialPart_zero,
        ← hW, W.empty_of_zero rfl]⟩
  | succ n =>
      let T' := FiniteCompletion.extend W
      have hlevel (j : ℕ) (hj : j ≤ n) : T'.levels j =
          W.levels ⟨j, Nat.lt_succ_of_le hj⟩ :=
        FiniteCompletion.levels_old W hj
      let R : S.SafeStrong := {
        levels := T'.levels
        strict := T'.levels_strictMono
        strong := singleRows S T'
        synchronized := singleRows_levels S T'
        root_boring := by
          rw [selected_singleRows S T']
          -- The first frontier is unchanged.
          have he := hlevel 0 (Nat.zero_le n)
          -- Compare using a shared level index.
          have aux : ∀ (h : ℕ), h = W.levels ⟨0, Nat.zero_lt_succ n⟩ →
              S.BoringInterval 0 (levelCarrier S T'.carrier h) := by
            intro h hh
            subst h
            apply S.interval_mono _ (hroot (Nat.zero_lt_succ n))
            rintro z ⟨x, hx, rfl⟩
            exact ⟨x, (FiniteCompletion.extend_at_old_level W ⟨0, Nat.zero_lt_succ n⟩ x.property).mp hx, rfl⟩
          exact aux _ he
        gaps_boring := by
          intro j
          rw [selected_singleRows S T']
          by_cases hj : j < n
          · have he := hlevel j hj.le
            have he' := hlevel (j+1) (Nat.succ_le_of_lt hj)
            have aux : ∀ (m h : ℕ),
                m = W.levels ⟨j, by omega⟩ →
                h = W.levels ⟨j+1, by omega⟩ →
                S.BoringInterval (m+1) (levelCarrier S T'.carrier h) := by
              intro m h hm hh
              subst m
              subst h
              apply S.interval_mono _ (hgap j (by omega))
              rintro z ⟨x, hx, rfl⟩
              exact ⟨x, (FiniteCompletion.extend_at_old_level W ⟨j+1, by omega⟩ x.property).mp hx, rfl⟩
            exact aux _ _ he he'
          · have hj' : n ≤ j := Nat.le_of_not_gt hj
            have he : T'.levels j = FiniteCompletion.last W + (j-n) :=
              FiniteCompletion.levels_tail W hj'
            have he' : T'.levels (j+1) = FiniteCompletion.last W + (j+1-n) :=
              FiniteCompletion.levels_tail W (hj'.trans (Nat.le_succ j))
            have hsame : T'.levels j + 1 = T'.levels (j+1) := by omega
            rw [hsame]
            exact S.interval_refl _ }
      exact ⟨R, (FiniteCompletion.extend_initialPart W).trans hW⟩

end SingleTree
end
end AxiomatizedMilliken
