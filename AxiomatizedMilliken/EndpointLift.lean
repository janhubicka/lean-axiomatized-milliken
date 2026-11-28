import AxiomatizedMilliken.LiftCompletion
import AxiomatizedMilliken.Statements
import AxiomatizedMilliken.ResponseTable

/-!
# Boring lifts specified by their endpoints

A safe extension is equivalently its endpoint frontier, provided its
ancestor map at the demand level is injective. This removes the need
to carry duplicate choices of maps and frontiers in the graft and
refinement constructions.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace Forest
variable {d : ℕ} (F : Forest d)

def demandsOf {n : ℕ} (X : Set (F.Node n)) : (i : Fin d) → Set (AtLevel (F.tree i) n) :=
  fun i => {x | (⟨i, x⟩ : F.Node n) ∈ X}

theorem ancestor_eq_self {n : ℕ} (x : F.Node n) :
    F.ancestor (le_refl n) x = x := by
  rcases x with ⟨i, x⟩
  exact congrArg (fun u : AtLevel (F.tree i) n => (⟨i, u⟩ : F.Node n))
    (AtLevel.ancestor_self _ x)

theorem tagged_ancestor_eq_of_le (i : Fin d) {n H : ℕ} (hn : n ≤ H)
    (x : AtLevel (F.tree i) n) (y : AtLevel (F.tree i) H) (h : x.val ≤ y.val) :
    F.ancestor hn ⟨i, y⟩ = ⟨i, x⟩ :=
  congrArg (fun z : AtLevel (F.tree i) n => (⟨i, z⟩ : F.Node n))
    (AtLevel.ancestor_eq_of_le _ hn x y h)

end Forest

namespace System
variable {d : ℕ} (S : System d)

/-- Demand set of an endpoint family at an earlier common level. -/
def ancestorDemands {n H : ℕ} (hn : n ≤ H) (Y : Set (S.forest.Node H)) : S.Demands n :=
  S.forest.demandsOf (S.forest.ancestor hn '' Y)

theorem endpoint_exists {n H : ℕ} (hn : n ≤ H) (Y : Set (S.forest.Node H))
    (i : Fin d) (x : {x // x ∈ S.ancestorDemands hn Y i}) :
    ∃ y : AtLevel (S.forest.tree i) H,
      (⟨i, y⟩ : S.forest.Node H) ∈ Y ∧
      AtLevel.ancestor (S.forest.tree i) hn y = x.val := by
  obtain ⟨⟨j, y⟩, hy, he⟩ := x.property
  have hj : j = i := congrArg Sigma.fst he
  subst j
  refine ⟨y, hy, ?_⟩
  change (⟨i, AtLevel.ancestor (S.forest.tree i) hn y⟩ : S.forest.Node n) = ⟨i, x.val⟩ at he
  exact eq_of_heq (Sigma.mk.inj he).2

/-- The choice is unique when the ancestor projection is injective.
Safety of the map only needs heredity. -/
def liftOfEndpoints {n H : ℕ} (hn : n ≤ H) (Y : Set (S.forest.Node H))
    (hb : S.BoringInterval n Y) : S.Lift (S.ancestorDemands hn Y) H where
  map i x := Classical.choose (S.endpoint_exists hn Y i x)
  extends_node i x := by
    have he := (Classical.choose_spec (S.endpoint_exists hn Y i x)).2
    have h := AtLevel.ancestor_le (S.forest.tree i) hn
      (Classical.choose (S.endpoint_exists hn Y i x))
    rw [he] at h
    exact h
  boring := by
    apply S.interval_mono _ hb
    rintro _ ⟨⟨i, x⟩, rfl⟩
    exact (Classical.choose_spec (S.endpoint_exists hn Y i x)).1

theorem liftOfEndpoints_mem {n H : ℕ} (hn : n ≤ H) (Y : Set (S.forest.Node H))
    (hb : S.BoringInterval n Y)
    (i : Fin d) (x : {x // x ∈ S.ancestorDemands hn Y i}) :
    (⟨i, (S.liftOfEndpoints hn Y hb).map i x⟩ : S.forest.Node H) ∈ Y :=
  (Classical.choose_spec (S.endpoint_exists hn Y i x)).1

theorem liftOfEndpoints_exact {n H : ℕ} (hn : n ≤ H) (Y : Set (S.forest.Node H))
    (hb : S.BoringInterval n Y) (hi : Set.InjOn (S.forest.ancestor hn) Y)
    (i : Fin d) (y : AtLevel (S.forest.tree i) H)
    (hy : (⟨i, y⟩ : S.forest.Node H) ∈ Y) :
    (S.liftOfEndpoints hn Y hb).map i
      ⟨AtLevel.ancestor (S.forest.tree i) hn y, ⟨⟨i, y⟩, hy, rfl⟩⟩ = y := by
  let x : {x // x ∈ S.ancestorDemands hn Y i} :=
    ⟨AtLevel.ancestor (S.forest.tree i) hn y, ⟨⟨i, y⟩, hy, rfl⟩⟩
  let z := (S.liftOfEndpoints hn Y hb).map i x
  have hz : (⟨i, z⟩ : S.forest.Node H) ∈ Y := S.liftOfEndpoints_mem hn Y hb i x
  have he : S.forest.ancestor hn ⟨i, z⟩ = S.forest.ancestor hn ⟨i, y⟩ :=
    congrArg (fun a : AtLevel (S.forest.tree i) n => (⟨i, a⟩ : S.forest.Node n))
      (Classical.choose_spec (S.endpoint_exists hn Y i x)).2
  exact eq_of_heq (Sigma.mk.inj (hi hz hy he)).2

/-- Completed endpoint lifts keep every prescribed endpoint and use
zero paths on all old nodes not represented in the endpoint family. -/
def fullEndpointLift {n H : ℕ} (hn : n ≤ H) (Y : Set (S.forest.Node H))
    (hb : S.BoringInterval n Y) : S.Lift (n := n) (fun _ => Set.univ) H :=
  (S.liftOfEndpoints hn Y hb).complete hn (fun _ => Set.univ)

theorem fullEndpointLift_exact {n H : ℕ} (hn : n ≤ H) (Y : Set (S.forest.Node H))
    (hb : S.BoringInterval n Y) (hi : Set.InjOn (S.forest.ancestor hn) Y)
    (i : Fin d) (y : AtLevel (S.forest.tree i) H)
    (hy : (⟨i, y⟩ : S.forest.Node H) ∈ Y) :
    (S.fullEndpointLift hn Y hb).map i
      ⟨AtLevel.ancestor (S.forest.tree i) hn y, Set.mem_univ _⟩ = y := by
  have hx : AtLevel.ancestor (S.forest.tree i) hn y ∈ S.ancestorDemands hn Y i :=
    ⟨⟨i, y⟩, hy, rfl⟩
  exact ((S.liftOfEndpoints hn Y hb).complete_agrees hn _ i _ hx).trans
    (S.liftOfEndpoints_exact hn Y hb hi i y hy)

theorem fullEndpointLift_zero {n H : ℕ} (hn : n ≤ H) (Y : Set (S.forest.Node H))
    (hb : S.BoringInterval n Y) (i : Fin d) (x : AtLevel (S.forest.tree i) n)
    (hx : x ∉ S.ancestorDemands hn Y i) :
    (S.fullEndpointLift hn Y hb).map i ⟨x, Set.mem_univ _⟩ =
      S.forest.zeroTo i hn x :=
  (S.liftOfEndpoints hn Y hb).complete_zero hn _ i _ hx

/-- At a retained step the mandatory child is recovered uniquely
from the next selected node. This holds for all selected nodes,
including inadmissible transversals. -/
theorem strongFrontier_ancestor_injective
    (R : S.SafeStrong) (k : ℕ) :
    Set.InjOn (S.forest.ancestor (Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self k))))
      (S.selectedNodes R.strong (R.levels (k + 1))) := by
  rintro ⟨i, x⟩ hx ⟨j, y⟩ hy he
  have hij : i = j := congrArg Sigma.fst he
  subst j
  let h := Nat.succ_le_of_lt (R.strict (Nat.lt_succ_self k))
  let p := AtLevel.ancestor (S.forest.tree i) h x
  have hpy : AtLevel.ancestor (S.forest.tree i) h y = p :=
    (eq_of_heq (Sigma.mk.inj he).2).symm
  have hpx := AtLevel.ancestor_le (S.forest.tree i) h x
  have hpy' := AtLevel.ancestor_le (S.forest.tree i) h y
  change p.val ≤ x.val at hpx
  rw [hpy] at hpy'
  have hxlev : (S.forest.tree i).level x.val = (R.strong i).levels (k + 1) :=
    x.property.trans (congrFun (R.synchronized i) (k + 1)).symm
  have hylev : (S.forest.tree i).level y.val = (R.strong i).levels (k + 1) :=
    y.property.trans (congrFun (R.synchronized i) (k + 1)).symm
  obtain ⟨a, ha, hal, hax⟩ := (R.strong i).predecessor_exists k x.val hx hxlev
  have ha' : (S.forest.tree i).level a = R.levels k :=
    hal.trans (congrFun (R.synchronized i) k)
  have hap : a ≤ p.val := by
    rcases le_total_of_directed hax hpx with hh | hh
    · have hl := (S.forest.tree i).level_mono hh
      rw [p.property, ha'] at hl
      omega
    · exact hh
  have hac : a ⋖ p.val := by
    have hlt : a < p.val := by
      apply lt_of_le_of_ne hap
      intro heq
      rw [heq, p.property] at ha'
      omega
    refine ⟨hlt, ?_⟩
    intro b hab hbp
    have h1 := (S.forest.tree i).level_lt hab
    have h2 := (S.forest.tree i).level_lt hbp
    rw [ha'] at h1
    rw [p.property] at h2
    omega
  obtain ⟨z, hz, hu⟩ := (R.strong i).successor_unique k a ha hal p.val hac
  have hxz := hu x.val ⟨hx, hxlev, hpx⟩
  have hyz := hu y.val ⟨hy, hylev, hpy'⟩
  exact congrArg (fun w : AtLevel (S.forest.tree i) (R.levels (k + 1)) =>
    (⟨i, w⟩ : S.forest.Node (R.levels (k + 1))))
      (Subtype.ext (hxz.trans hyz.symm))

theorem strongRoot_ancestor_injective (R : S.SafeStrong) :
    Set.InjOn (S.forest.ancestor (Nat.zero_le (R.levels 0)))
      (S.selectedNodes R.strong (R.levels 0)) := by
  rintro ⟨i, x⟩ hx ⟨j, y⟩ hy he
  have hij : i = j := congrArg Sigma.fst he
  subst j
  have hx' : x.val ∈ (R.strong i).sourceLevel 0 :=
    ⟨hx, x.property.trans (congrFun (R.synchronized i) 0).symm⟩
  have hy' : y.val ∈ (R.strong i).sourceLevel 0 :=
    ⟨hy, y.property.trans (congrFun (R.synchronized i) 0).symm⟩
  rw [(R.strong i).sourceLevel_zero_eq_singleton] at hx' hy'
  have he' : x.val = y.val :=
    (show x.val = (R.strong i).root from hx').trans
      (show y.val = (R.strong i).root from hy').symm
  exact congrArg (fun w : AtLevel (S.forest.tree i) (R.levels 0) =>
    (⟨i, w⟩ : S.forest.Node (R.levels 0))) (Subtype.ext he')

end System
end
end AxiomatizedMilliken
