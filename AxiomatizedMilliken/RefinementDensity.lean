import AxiomatizedMilliken.Refinement
import AxiomatizedMilliken.Density

/-!
# Transport of one-step density through a safe strong refinement

Every old mandatory child has a representative at the next intrinsic
level. First take this boring lift, then the intrinsic dense lift.
Only one-step density transports in this way: an arbitrary later
complete ambient level need not be represented in a strong subtree.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Refinement

variable {d : ℕ} {S : System d} (R : S.SafeStrong)

def encode (i : Fin d) {n : ℕ} (x : AtLevel (S.forest.tree i) (R.levels n))
    (hx : x.val ∈ (R.strong i).carrier) : AtLevel ((forest R).tree i) n :=
  (tower R i).encode ⟨x.val, hx, x.property.trans (congrFun (R.synchronized i) n).symm⟩

theorem decode_encode (i : Fin d) {n : ℕ}
    (x : AtLevel (S.forest.tree i) (R.levels n))
    (hx : x.val ∈ (R.strong i).carrier) :
    decode R i (encode R i x hx) = x := by
  apply Subtype.ext
  exact congrArg (fun y : Intrinsic.Level (R.strong i) n => y.val)
    ((tower R i).decode_encode
      (⟨x.val, hx, x.property.trans (congrFun (R.synchronized i) n).symm⟩ :
        Intrinsic.Level (R.strong i) n))

theorem decode_injective (i : Fin d) (n : ℕ) :
    Function.Injective (decode R i (n := n)) := by
  intro x y he
  apply ((tower R i).levelEquiv n).injective
  apply Subtype.ext
  exact congrArg (fun z : AtLevel (S.forest.tree i) (R.levels n) => z.val) he

theorem decode_le_iff (i : Fin d) {m n : ℕ}
    (x : AtLevel ((forest R).tree i) m) (y : AtLevel ((forest R).tree i) n) :
    x.val ≤ y.val ↔ (decode R i x).val ≤ (decode R i y).val := by
  constructor
  · intro hxy
    have hmn := ((forest R).tree i).level_mono hxy
    rw [x.property, y.property] at hmn
    have ha := AtLevel.ancestor_eq_of_le ((forest R).tree i) hmn x y hxy
    have hd := decode_ancestor R i hmn y
    rw [ha] at hd
    exact le_of_eq_of_le (congrArg Subtype.val hd) (AtLevel.ancestor_le _ _ _)
  · intro hxy
    have hh := (S.forest.tree i).level_mono hxy
    rw [(decode R i x).property, (decode R i y).property] at hh
    have hmn : m ≤ n := by
      by_contra he
      exact (not_le_of_gt (R.strict (Nat.lt_of_not_ge he))) hh
    have hd := decode_ancestor R i hmn y
    have he := AtLevel.ancestor_eq_of_le (S.forest.tree i) (R.strict.monotone hmn)
      (decode R i x) (decode R i y) hxy
    have ha := decode_injective R i m (hd.trans he)
    exact le_of_eq_of_le (congrArg Subtype.val ha.symm)
      (AtLevel.ancestor_le _ _ _)

theorem old_child_covBy (_R : S.SafeStrong) (i : Fin d) {n : ℕ}
    (x : AtLevel (S.forest.tree i) n)
    (y : AtLevel (S.forest.tree i) (n + 1))
    (hxy : x.val ≤ y.val) : x.val ⋖ y.val := by
  have hlt : x.val < y.val := by
    apply lt_of_le_of_ne hxy
    intro he
    have hh := x.property
    rw [he, y.property] at hh
    omega
  refine ⟨hlt, ?_⟩
  intro z hxz hzy
  have h1 : (S.forest.tree i).level x.val < (S.forest.tree i).level z :=
    (S.forest.tree i).level_lt hxz
  have h2 : (S.forest.tree i).level z < (S.forest.tree i).level y.val :=
    (S.forest.tree i).level_lt hzy
  rw [x.property] at h1
  rw [y.property] at h2
  omega

/-- The unique representative of a mandatory old child is a demand
in the intrinsic cone, not just an arbitrary selected node. -/
theorem exists_child_rep {r : ℕ} (eta : (forest R).Tuple r)
    (i : Fin d) (x : {x // x ∈ S.coneDemands (decodeTuple R eta) (R.levels r + 1) i}) :
    ∃ y : {y // y ∈ (system R).coneDemands eta (r + 1) i},
      x.val.val ≤ (decode R i y.val).val := by
  have hparent : (decode R i (eta i)).val ∈ (R.strong i).carrier :=
    decode_mem R i (eta i)
  have hlevel : (S.forest.tree i).level (decode R i (eta i)).val =
      (R.strong i).levels r :=
    (decode R i (eta i)).property.trans (congrFun (R.synchronized i) r).symm
  have hxy : (decode R i (eta i)).val ≤ x.val.val := x.property
  obtain ⟨z, hz, _⟩ := (R.strong i).successor_unique r
    (decode R i (eta i)).val hparent hlevel x.val.val (old_child_covBy R i _ _ hxy)
  let w : AtLevel (S.forest.tree i) (R.levels (r + 1)) :=
    ⟨z, hz.2.1.trans (congrFun (R.synchronized i) (r + 1))⟩
  let y := encode R i w hz.1
  have hy : decode R i y = w := decode_encode R i w hz.1
  have hmem : y ∈ (system R).coneDemands eta (r + 1) i := by
    change (eta i).val ≤ y.val
    apply (decode_le_iff R i _ _).mpr
    rw [hy]
    exact hxy.trans hz.2.2
  refine ⟨⟨y, hmem⟩, ?_⟩
  change x.val.val ≤ (decode R i y).val
  rw [hy]
  exact hz.2.2

def childRep {r : ℕ} (eta : (forest R).Tuple r) (i : Fin d)
    (x : {x // x ∈ S.coneDemands (decodeTuple R eta) (R.levels r + 1) i}) :
    {y // y ∈ (system R).coneDemands eta (r + 1) i} :=
  Classical.choose (exists_child_rep R eta i x)

theorem childRep_above {r : ℕ} (eta : (forest R).Tuple r) (i : Fin d)
    (x : {x // x ∈ S.coneDemands (decodeTuple R eta) (R.levels r + 1) i}) :
    x.val.val ≤ (decode R i (childRep R eta i x).val).val :=
  Classical.choose_spec (exists_child_rep R eta i x)

def mandatoryLift {r : ℕ} (eta : (forest R).Tuple r) :
    S.Lift (S.coneDemands (decodeTuple R eta) (R.levels r + 1)) (R.levels (r + 1)) where
  map i x := decode R i (childRep R eta i x).val
  extends_node i x := childRep_above R eta i x
  boring := by
    apply S.interval_mono _ (R.gaps_boring r)
    rintro _ ⟨⟨i, x⟩, rfl⟩
    exact decode_mem R i (childRep R eta i x).val

def childRepCell {r : ℕ} (eta : (forest R).Tuple r)
    (x : (i : Fin d) → {a // a ∈ S.coneDemands (decodeTuple R eta) (R.levels r + 1) i}) :
    (i : Fin d) → {a // a ∈ (system R).coneDemands eta (r + 1) i} :=
  fun i => childRep R eta i (x i)

/-- Composing the mandatory outer lift with a decoded intrinsic lift
preserves the profile of the whole demand frontier. -/
def transportOneStepLift {r H : ℕ} (hh : r + 1 ≤ H)
    (eta : (forest R).Tuple r)
    (L : (system R).Lift ((system R).coneDemands eta (r + 1)) H) :
    S.Lift (S.coneDemands (decodeTuple R eta) (R.levels r + 1)) (R.levels H) where
  map i x := decode R i (L.map i (childRep R eta i x))
  extends_node i x := (childRep_above R eta i x).trans
    ((decode_le_iff R i _ _).mp (L.extends_node i (childRep R eta i x)))
  boring := by
    let hfirst := Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self r))
    let hlast := R.strict.monotone hh
    apply (S.interval_split hfirst hlast _).mpr
    constructor
    · apply S.interval_mono _ (R.gaps_boring r)
      rintro _ ⟨_, ⟨⟨i, x⟩, rfl⟩, rfl⟩
      have he := AtLevel.ancestor_eq_of_le ((forest R).tree i) hh
        (childRep R eta i x).val (L.map i (childRep R eta i x))
        (L.extends_node i (childRep R eta i x))
      have hd := decode_ancestor R i hh (L.map i (childRep R eta i x))
      rw [he] at hd
      change (AtLevel.ancestor (S.forest.tree i) hlast
        (decode R i (L.map i (childRep R eta i x)))).val ∈ (R.strong i).carrier
      rw [← hd]
      exact decode_mem R i (childRep R eta i x).val
    · have hb := (boringInterval_iff R (n := r + 1) _).mp L.boring
      apply S.interval_mono _ hb
      rintro _ ⟨⟨i, x⟩, rfl⟩
      exact ⟨⟨i, L.map i (childRep R eta i x)⟩,
        ⟨⟨i, childRep R eta i x⟩, rfl⟩, rfl⟩

def pullColour {q : ℕ} (colour : S.LevelTuple → Fin (q + 1)) :
    (system R).LevelTuple → Fin (q + 1) :=
  fun x => colour ⟨R.levels x.1, decodeTuple R x.2⟩

/-- The refinement half of the reduction to one-step density. -/
theorem denseSome_transport {q r : ℕ}
    (colour : S.LevelTuple → Fin (q + 1))
    (eta : (forest R).Tuple r) (c : Fin (q + 1))
    (h : (system R).DenseSome (pullColour R colour) eta c (r + 1)) :
    S.DenseSome colour (decodeTuple R eta) c (R.levels r + 1) := by
  obtain ⟨H, hH, L, hL⟩ := h
  let M := mandatoryLift R eta
  let N := transportOneStepLift R hH.le eta L
  have hfirst := Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self r))
  refine ⟨R.levels H, hfirst.trans_lt (R.strict hH), N, ?_⟩
  intro x hx
  let y := childRepCell R eta x
  have hm : S.Admissible (M.newTuple x) :=
    (M.admissible_iff hfirst x).mpr hx
  have hY : (system R).Admissible (System.Lift.oldTuple (S := system R)
      (X := (system R).coneDemands eta (r + 1)) y) :=
    (admissible_iff R (System.Lift.oldTuple (S := system R)
      (X := (system R).coneDemands eta (r + 1)) y)).mpr hm
  exact hL y hY

end Refinement
end
end AxiomatizedMilliken
