import AxiomatizedMilliken.Refinement
import AxiomatizedMilliken.SafeFusion

/-!
# Composition of actual safe strong refinements

The intrinsic tree is the tower of the selected old frontiers.
Forget its rank label to recover a genuine old selected node.
This gives an order embedding, and each intrinsic immediate child
corresponds to exactly one actual ambient immediate-child direction.

Consequently an inner strong subtree can be transported by image
of its carrier. The first mandatory edge is unrestricted; the
outer padding after that edge is safe on the full outer frontier.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Refinement

variable {d : ℕ} {S : System d} (R : S.SafeStrong)

def nodeValue (i : Fin d) (x : (forest R).tree i) : S.forest.tree i :=
  x.data.val

theorem nodeValue_mem (i : Fin d) (x : (forest R).tree i) :
    nodeValue R i x ∈ (R.strong i).carrier :=
  x.data.property.1

theorem nodeValue_level (i : Fin d) (x : (forest R).tree i) :
    (S.forest.tree i).level (nodeValue R i x) =
      R.levels (((forest R).tree i).level x) := by
  have he := (tower R i).level_eq_rank x
  change (S.forest.tree i).level x.data.val = R.levels ((tower R i).ambient.level x)
  rw [he]
  exact x.data.property.2.trans (congrFun (R.synchronized i) x.rank)

theorem nodeValue_decode (i : Fin d) {n : ℕ} (x : AtLevel ((forest R).tree i) n) :
    nodeValue R i x.val = (decode R i x).val := by
  rcases x with ⟨⟨k, x⟩, hx⟩
  have he : k = n := ((tower R i).level_eq_rank ⟨k, x⟩).symm.trans hx
  subst k
  rfl

theorem nodeValue_le_iff (i : Fin d) (x y : (forest R).tree i) :
    nodeValue R i x ≤ nodeValue R i y ↔ x ≤ y := by
  constructor
  · intro h
    have hlev := (S.forest.tree i).level_mono h
    have hxl : (S.forest.tree i).level (nodeValue R i x) = R.levels x.rank :=
      x.data.property.2.trans (congrFun (R.synchronized i) x.rank)
    have hyl : (S.forest.tree i).level (nodeValue R i y) = R.levels y.rank :=
      y.data.property.2.trans (congrFun (R.synchronized i) y.rank)
    rw [hxl, hyl] at hlev
    have hr : x.rank ≤ y.rank := by
      by_contra hn
      exact (not_le_of_gt (R.strict (Nat.lt_of_not_ge hn))) hlev
    exact ((tower R i).le_def x y).mpr ⟨hr,
      Intrinsic.truncate_eq_of_le (R.strong i) hr x.data y.data h⟩
  · intro h
    obtain ⟨hr, he⟩ := ((tower R i).le_def x y).mp h
    have hh := Intrinsic.truncate_le (R.strong i) hr y.data
    change (Intrinsic.truncate (R.strong i) hr y.data).val ≤ y.data.val at hh
    exact le_of_eq_of_le (congrArg Subtype.val he).symm hh

theorem nodeValue_injective (i : Fin d) : Function.Injective (nodeValue R i) := by
  intro x y he
  exact le_antisymm ((nodeValue_le_iff R i x y).mp (le_of_eq he))
    ((nodeValue_le_iff R i y x).mp (le_of_eq he.symm))

/-- Find the intrinsic next child over an actual old child direction. -/
theorem exists_direction (i : Fin d) (x : (forest R).tree i)
    (u : S.forest.tree i) (hu : nodeValue R i x ⋖ u) :
    ∃ y : (forest R).tree i, x ⋖ y ∧ u ≤ nodeValue R i y := by
  let k := x.rank
  have hx : nodeValue R i x ∈ (R.strong i).carrier := nodeValue_mem R i x
  have hxl : (S.forest.tree i).level (nodeValue R i x) =
      (R.strong i).levels k := x.data.property.2
  obtain ⟨z, hz, _⟩ := (R.strong i).successor_unique k _ hx hxl u hu
  let y : (forest R).tree i := ⟨k + 1, ⟨z, hz.1, hz.2.1⟩⟩
  have hxy : x ≤ y := (nodeValue_le_iff R i x y).mp (hu.le.trans hz.2.2)
  refine ⟨y, ((tower R i).covBy_iff x y).mpr ⟨hxy, rfl⟩, hz.2.2⟩

/-- The direction representative lies below every old selected
descendant taking that direction, even if many intrinsic levels
are skipped by the inner strong subtree. -/
theorem direction_below (i : Fin d) (x y w : (forest R).tree i)
    (u : S.forest.tree i) (hu : nodeValue R i x ⋖ u)
    (hxy : x ⋖ y) (hyu : u ≤ nodeValue R i y)
    (hwu : u ≤ nodeValue R i w) :
    y ≤ w := by
  have hxw : x < w := by
    have hh := (nodeValue_le_iff R i x w).mp (hu.le.trans hwu)
    apply lt_of_le_of_ne hh
    intro he
    subst w
    exact (not_le_of_gt hu.lt) hwu
  have hxyRank := ((tower R i).covBy_iff x y).mp hxy
  have hwRank := (tower R i).rank_lt hxw
  let h : x.rank + 1 ≤ w.rank := Nat.succ_le_of_lt hwRank
  let p := (tower R i).ancestor w h
  have hpw : p ≤ w := (tower R i).ancestor_le w h
  have hpw' := (nodeValue_le_iff R i p w).mpr hpw
  have hxl : (S.forest.tree i).level (nodeValue R i x) =
      (R.strong i).levels x.rank := x.data.property.2
  have hyl : (S.forest.tree i).level (nodeValue R i y) =
      (R.strong i).levels (x.rank + 1) := by
    exact y.data.property.2.trans (congrArg (R.strong i).levels hxyRank.2)
  have hpl : (S.forest.tree i).level (nodeValue R i p) =
      (R.strong i).levels (x.rank + 1) := p.data.property.2
  have hul : (S.forest.tree i).level u = (R.strong i).levels x.rank + 1 :=
    ((S.forest.tree i).level_covBy hu).trans (congrArg (fun k : ℕ => k + 1) hxl)
  have hpu : u ≤ nodeValue R i p := by
    rcases le_total_of_directed hwu hpw' with hc | hc
    · have hl := (S.forest.tree i).level_mono hc
      rw [hpl, hul] at hl
      have hlt : (R.strong i).levels x.rank < (R.strong i).levels (x.rank + 1) :=
        (R.strong i).levels_strictMono (Nat.lt_succ_self _)
      have he : (S.forest.tree i).level (nodeValue R i p) = (S.forest.tree i).level u := by
        rw [hpl, hul]
        omega
      exact le_of_eq ((S.forest.tree i).eq_of_le_of_level_eq hc he).symm
    · exact hc
  obtain ⟨z, hz, huniq⟩ := (R.strong i).successor_unique x.rank
    (nodeValue R i x) (nodeValue_mem R i x) hxl u hu
  have hyz := huniq _ ⟨nodeValue_mem R i y, hyl, hyu⟩
  have hpz := huniq _ ⟨nodeValue_mem R i p, hpl, hpu⟩
  have he : y = p := nodeValue_injective R i (hyz.trans hpz.symm)
  rw [he]
  exact hpw

def mapStrong (i : Fin d) (Q : StrongSubtree ((forest R).tree i)) :
    StrongSubtree (S.forest.tree i) where
  carrier := nodeValue R i '' Q.carrier
  levels := R.levels ∘ Q.levels
  levels_strictMono := R.strict.comp Q.levels_strictMono
  root := nodeValue R i Q.root
  root_mem := ⟨Q.root, Q.root_mem, rfl⟩
  root_level := (nodeValue_level R i Q.root).trans (congrArg R.levels Q.root_level)
  root_below := by
    rintro _ ⟨x, hx, rfl⟩
    exact (nodeValue_le_iff R i Q.root x).mpr (Q.root_below x hx)
  carrier_levels := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := Q.carrier_levels x hx
    exact ⟨k, (nodeValue_level R i x).trans (congrArg R.levels hk)⟩
  predecessor_exists := by
    rintro k _ ⟨x, hx, rfl⟩ hlev
    have hxl : ((forest R).tree i).level x = Q.levels (k + 1) :=
      R.strict.injective ((nodeValue_level R i x).symm.trans hlev)
    obtain ⟨p, hp, hpLevel, hpx⟩ := Q.predecessor_exists k x hx hxl
    exact ⟨nodeValue R i p, ⟨p, hp, rfl⟩,
      (nodeValue_level R i p).trans (congrArg R.levels hpLevel),
      (nodeValue_le_iff R i p x).mpr hpx⟩
  successor_unique := by
    rintro k _ ⟨x, hx, rfl⟩ hlev u hu
    have hxl : ((forest R).tree i).level x = Q.levels k :=
      R.strict.injective ((nodeValue_level R i x).symm.trans hlev)
    obtain ⟨y, hxy, hyu⟩ := exists_direction R i x u hu
    obtain ⟨z, hz, huniq⟩ := Q.successor_unique k x hx hxl y hxy
    refine ⟨nodeValue R i z, ⟨⟨z, hz.1, rfl⟩,
      (nodeValue_level R i z).trans (congrArg R.levels hz.2.1),
      hyu.trans ((nodeValue_le_iff R i y z).mpr hz.2.2)⟩, ?_⟩
    rintro _ ⟨⟨w, hw, rfl⟩, hwlev, hwu⟩
    have hwl : ((forest R).tree i).level w = Q.levels (k + 1) :=
      R.strict.injective ((nodeValue_level R i w).symm.trans hwlev)
    have hyw := direction_below R i x y w u hu hxy hyu hwu
    exact congrArg (nodeValue R i) (huniq w ⟨hw, hwl, hyw⟩)

theorem mapStrong_frontier (Q : (system R).SafeStrong) (k : ℕ) :
    S.selectedNodes (fun i => mapStrong R i (Q.strong i)) (R.levels (Q.levels k)) =
      decodeNode R '' (system R).selectedNodes Q.strong (Q.levels k) := by
  ext z
  rcases z with ⟨i, z⟩
  constructor
  · rintro ⟨x, hx, he⟩
    have hl := nodeValue_level R i x
    rw [he, z.property] at hl
    have hxl : ((forest R).tree i).level x = Q.levels k :=
      R.strict.injective hl.symm
    let y : AtLevel ((forest R).tree i) (Q.levels k) := ⟨x, hxl⟩
    refine ⟨⟨i, y⟩, hx, ?_⟩
    exact congrArg (fun v : AtLevel (S.forest.tree i) (R.levels (Q.levels k)) =>
      (⟨i, v⟩ : S.forest.Node (R.levels (Q.levels k))))
      (Subtype.ext ((nodeValue_decode R i y).symm.trans he))
  · rintro ⟨⟨j, y⟩, hy, he⟩
    have hj : j = i := congrArg Sigma.fst he
    subst j
    have hz : decode R i y = z := eq_of_heq (Sigma.mk.inj he).2
    exact ⟨y.val, hy, (nodeValue_decode R i y).trans (congrArg Subtype.val hz)⟩

/-- Composition of two actual safe strong refinements. -/
def compose (Q : (system R).SafeStrong) : S.SafeStrong where
  levels := R.levels ∘ Q.levels
  strict := R.strict.comp Q.strict
  strong i := mapStrong R i (Q.strong i)
  synchronized i := by
    funext k
    exact congrArg R.levels (congrFun (Q.synchronized i) k)
  root_boring := by
    change S.BoringInterval 0
      (S.selectedNodes (fun i => mapStrong R i (Q.strong i)) (R.levels (Q.levels 0)))
    rw [mapStrong_frontier R Q 0]
    have h := (boringInterval_iff R (n := 0) _).mp Q.root_boring
    apply (S.interval_split (Nat.zero_le (R.levels 0))
      (R.strict.monotone (Nat.zero_le (Q.levels 0))) _).mpr
    refine ⟨?_, h⟩
    let X : Set ((forest R).Node (Q.levels 0)) :=
      (system R).selectedNodes Q.strong (Q.levels 0)
    have he := decode_ancestor_image R (Nat.zero_le (Q.levels 0)) X
    exact (congrArg (S.BoringInterval 0) he).mp
      (S.interval_mono (decode_subset_selected R _) R.root_boring)
  gaps_boring k := by
    change S.BoringInterval (R.levels (Q.levels k) + 1)
      (S.selectedNodes (fun i => mapStrong R i (Q.strong i)) (R.levels (Q.levels (k + 1))))
    rw [mapStrong_frontier R Q (k + 1)]
    let h := Nat.succ_le_of_lt (Q.strict (Nat.lt_succ_self k))
    let e := Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self (Q.levels k)))
    apply (S.interval_split e (R.strict.monotone h) _).mpr
    constructor
    · let X : Set ((forest R).Node (Q.levels (k + 1))) :=
        (system R).selectedNodes Q.strong (Q.levels (k + 1))
      have he := decode_ancestor_image R h X
      exact (congrArg (S.BoringInterval (R.levels (Q.levels k) + 1)) he).mp
        (S.interval_mono (decode_subset_selected R _) (R.gaps_boring (Q.levels k)))
    · exact (boringInterval_iff R (n := Q.levels k + 1) _).mp (Q.gaps_boring k)

theorem compose_refines (Q : (system R).SafeStrong) :
    (compose R Q).Refines R := by
  constructor
  · rintro _ ⟨k, rfl⟩
    exact ⟨Q.levels k, rfl⟩
  · intro i
    rintro _ ⟨x, hx, rfl⟩
    exact nodeValue_mem R i x

theorem compose_frontier (Q : (system R).SafeStrong) (k : ℕ) :
    S.selectedNodes (compose R Q).strong ((compose R Q).levels k) =
      decodeNode R '' (system R).selectedNodes Q.strong (Q.levels k) :=
  mapStrong_frontier R Q k

end Refinement
end
end AxiomatizedMilliken
