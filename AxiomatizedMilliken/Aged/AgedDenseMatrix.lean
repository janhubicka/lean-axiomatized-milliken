import AxiomatizedMilliken.Aged.AgeCertificate
import AxiomatizedMilliken.StabilizationFusion

/-!
# Aged dense matrices on distinct cones

Transport the already proved dense-matrix theorem on the localized
system of the actual labelled-age certificate. The disjointness of
the original cones is used to descend the lift from tagged demands
to a single map on the union of ambient endpoints.

The map preserves the age on the whole union, not just separately
on its coloured transversals. No coding-node or left-density
assumption is needed here.
-/

namespace AxiomatizedMilliken.Aged.GoodPresentation
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.Applications
open AxiomatizedMilliken.Applications.WordProfiles
noncomputable section

variable {P : Palette} {K : ModelClass P} (B : GoodPresentation K)
variable (hh : Hereditary K) (hf : FreeClosed K)

def taggedAge {J : Type} {n : ℕ} (f : J → (forest P.zero).Node n) :
    Set (Test P J) :=
  B.profile (σ := fun j => (f j).1) (fun j => (f j).2)

theorem taggedAge_pullback {J J' : Type} {n : ℕ}
    (f : J → (forest P.zero).Node n) (θ : J' → J) :
    B.taggedAge (f ∘ θ) = pullAge θ (B.taggedAge f) :=
  B.profile_natural (σ := fun j => (f j).1) (fun j => (f j).2) θ

/-- A genuine age map on a set of ambient nodes, with extension
and equality of the joint age on the entire set of labels. -/
structure ExtensionAgeMap {n H : ℕ} (hn : n ≤ H)
    (X : Set ((forest P.zero).Node n)) where
  map : X → (forest P.zero).Node H
  ancestor : ∀ x, (forest P.zero).ancestor hn (map x) = x.val
  preserves : B.taggedAge map = B.taggedAge (fun x : X => x.val)

namespace ExtensionAgeMap

theorem injective {n H : ℕ} {hn : n ≤ H} {X : Set ((forest P.zero).Node n)}
    (g : B.ExtensionAgeMap hn X) : Function.Injective g.map := by
  intro x y he
  apply Subtype.ext
  exact (g.ancestor x).symm.trans
    ((congrArg ((forest P.zero).ancestor hn) he).trans (g.ancestor y))

end ExtensionAgeMap

variable {e m : ℕ} (roots : Fin e → (forest P.zero).Node m)

abbrev Local := Cone.system (B.ageSystem hh hf) roots

abbrev DemandIndex {n : ℕ}
    (X : (Local B hh hf roots).Demands n) :=
  Σ j : Fin e, {x // x ∈ X j}

def oldTagged {n : ℕ} {X : (Local B hh hf roots).Demands n}
    (p : DemandIndex B hh hf roots X) : (forest P.zero).Node (m+n) :=
  Cone.decodeNode (forest P.zero) roots ⟨p.1,p.2.val⟩

def newTagged {n H : ℕ} {X : (Local B hh hf roots).Demands n}
    (L : (Local B hh hf roots).Lift X H)
    (p : DemandIndex B hh hf roots X) : (forest P.zero).Node (m+H) :=
  Cone.decodeNode (forest P.zero) roots ⟨p.1,L.map p.1 p.2⟩

theorem oldTagged_injective {n : ℕ}
    (hr : Function.Injective roots) (X : (Local B hh hf roots).Demands n) :
    Function.Injective (oldTagged B hh hf roots (X := X)) := by
  intro a b he
  have h : (⟨a.1,a.2.val⟩ : (Local B hh hf roots).forest.Node n) =
      ⟨b.1,b.2.val⟩ :=
    Cone.decodeNode_injective (forest P.zero) roots hr he
  rcases a with ⟨i,x⟩
  rcases b with ⟨j,y⟩
  have hij : i = j := congrArg Sigma.fst h
  subst j
  have hxy : x.val = y.val := eq_of_heq (Sigma.mk.inj h).2
  exact congrArg (Sigma.mk i) (Subtype.ext hxy)

theorem newTagged_ancestor {n H : ℕ} {X : (Local B hh hf roots).Demands n}
    (hn : n ≤ H) (L : (Local B hh hf roots).Lift X H)
    (p : DemandIndex B hh hf roots X) :
    (forest P.zero).ancestor (Nat.add_le_add_left hn m)
      (newTagged B hh hf roots L p) = oldTagged B hh hf roots p := by
  change (forest P.zero).ancestor (Nat.add_le_add_left hn m)
    (Cone.decodeNode (forest P.zero) roots ⟨p.1,L.map p.1 p.2⟩) =
      Cone.decodeNode (forest P.zero) roots ⟨p.1,p.2.val⟩
  rw [← Cone.decodeNode_ancestor]
  apply congrArg (Cone.decodeNode (forest P.zero) roots)
  change (⟨p.1, AtLevel.ancestor ((Local B hh hf roots).forest.tree p.1)
    hn (L.map p.1 p.2)⟩ : (Local B hh hf roots).forest.Node n) =
      ⟨p.1,p.2.val⟩
  rw [AtLevel.ancestor_eq_of_le _ hn _ _ (L.extends_node p.1 p.2)]

/-- The full endpoint set of a localized lift preserves the age of
all its demands, with the original demand index as label type. -/
theorem lift_joint_age {n H : ℕ} {X : (Local B hh hf roots).Demands n}
    (hn : n ≤ H) (L : (Local B hh hf roots).Lift X H) :
    B.taggedAge (newTagged B hh hf roots L) =
      B.taggedAge (oldTagged B hh hf roots (X := X)) := by
  let J := DemandIndex B hh hf roots X
  let σ : J → Fin 1 := fun p => (roots p.1).1
  let g : SortedFamily (forest P.zero) σ (m+H) :=
    fun p => (Cone.decode (forest P.zero) (roots p.1) (L.map p.1 p.2)).val
  let f : SortedFamily (forest P.zero) σ (m+n) :=
    fun p => (Cone.decode (forest P.zero) (roots p.1) p.2.val).val
  have he : ∀ p, (f p).val ≤ (g p).val := fun p =>
    (Cone.decode_le_iff (forest P.zero) (roots p.1)
      p.2.val (L.map p.1 p.2)).mp (L.extends_node p.1 p.2)
  change B.profile g = B.profile f
  apply (B.extension_iff_age hh hf (Nat.add_le_add_left hn m) f g he).mp
  have hb := (Cone.boringInterval_iff (B.ageSystem hh hf) roots
    (n := n) (Set.range (fun p : J =>
      (⟨p.1,L.map p.1 p.2⟩ : (Local B hh hf roots).forest.Node H)))).mp L.boring
  have hr : Set.range (tagFamily (forest P.zero) g) =
      Cone.decodeNode (forest P.zero) roots ''
        Set.range (fun p : J =>
          (⟨p.1,L.map p.1 p.2⟩ : (Local B hh hf roots).forest.Node H)) := by
    ext x
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨⟨p.1,L.map p.1 p.2⟩,⟨p,rfl⟩,rfl⟩
    · rintro ⟨_,⟨p,rfl⟩,rfl⟩
      exact ⟨p,rfl⟩
  rw [hr]
  exact hb

/-- Descend the full lift through its injective old-endpoint
decoder. Distinct cone roots ensure that each ambient demand
has just one original tagged representative. -/
theorem ageMap_of_lift {n H : ℕ} {X : (Local B hh hf roots).Demands n}
    (hn : n ≤ H) (hr : Function.Injective roots)
    (L : (Local B hh hf roots).Lift X H) :
    ∃ g : B.ExtensionAgeMap (Nat.add_le_add_left hn m)
        (Set.range (oldTagged B hh hf roots (X := X))),
      ∀ p : DemandIndex B hh hf roots X,
        g.map ⟨oldTagged B hh hf roots p,⟨p,rfl⟩⟩ =
          newTagged B hh hf roots L p := by
  let A := Set.range (oldTagged B hh hf roots (X := X))
  let pick : A → DemandIndex B hh hf roots X :=
    fun x => Classical.choose x.property
  have hp (x : A) : oldTagged B hh hf roots (pick x) = x.val :=
    Classical.choose_spec x.property
  let g : B.ExtensionAgeMap (Nat.add_le_add_left hn m) A := {
    map := newTagged B hh hf roots L ∘ pick
    ancestor := fun x =>
      (newTagged_ancestor B hh hf roots hn L (pick x)).trans (hp x)
    preserves := by
      have he : oldTagged B hh hf roots ∘ pick = (fun x : A => x.val) :=
        funext hp
      change B.taggedAge (newTagged B hh hf roots L ∘ pick) =
        B.taggedAge (fun x : A => x.val)
      rw [← he,B.taggedAge_pullback,B.taggedAge_pullback,
        lift_joint_age B hh hf roots hn L] }
  refine ⟨g,?_⟩
  intro p
  have he : pick ⟨oldTagged B hh hf roots p,⟨p,rfl⟩⟩ = p :=
    oldTagged_injective B hh hf roots hr X
      (hp ⟨oldTagged B hh hf roots p,⟨p,rfl⟩⟩)
  exact congrArg (newTagged B hh hf roots L) he

/-- The cells of a cone matrix, written in the original ambient
word tree. The height remains part of the colouring domain. -/
def ambientCell {n : ℕ} (x : (Local B hh hf roots).forest.Tuple n) :
    Fin e → (forest P.zero).Node (m+n) :=
  fun j => Cone.decodeNode (forest P.zero) roots ⟨j,x j⟩

theorem ambientCell_admissible {n : ℕ}
    (x : (Local B hh hf roots).forest.Tuple n) :
    (Local B hh hf roots).Admissible x ↔
      B.taggedAge (ambientCell B hh hf roots x) = B.taggedAge roots :=
  B.cone_admissible_iff_age hh hf roots x

/-- Aged dense matrices, with arbitrary subsets of demands above
the resulting cone tuple. The age map is defined on the literal
union of their decoded ambient endpoints. Its colour conclusion
uses the age of the *old* cell; the whole union age equality is
a separate, stronger guarantee.

Indices and heights are relative to the starting cone level m,
so the corresponding ambient heights are m+r, m+n and m+H.
An ambient finite colouring is pulled back along ambientCell.
-/
theorem agedDenseMatrix (hr : Function.Injective roots) (q : ℕ)
    (colour : (Σ h : ℕ, Fin e → (forest P.zero).Node h) → Fin (q+1)) :
    ∃ (r : ℕ) (eta : (Local B hh hf roots).forest.Tuple r) (c : Fin (q+1)),
      B.taggedAge (ambientCell B hh hf roots eta) = B.taggedAge roots ∧
      ∀ (n M : ℕ), r ≤ n → ∀ hM : n < M,
        ∀ X : (Local B hh hf roots).Demands n,
          (∀ j, X j ⊆ (Local B hh hf roots).coneDemands eta n j) →
          ∃ (H : ℕ) (hMH : M ≤ H)
            (g : B.ExtensionAgeMap (Nat.add_le_add_left (show n ≤ H from
              hM.le.trans hMH) m)
              (Set.range (oldTagged B hh hf roots (X := X)))),
            ∀ x : (j : Fin e) → {v // v ∈ X j},
              B.taggedAge (fun j => oldTagged B hh hf roots ⟨j,x j⟩) =
                B.taggedAge roots →
              colour ⟨m+H,fun j =>
                g.map ⟨oldTagged B hh hf roots ⟨j,x j⟩,⟨⟨j,x j⟩,rfl⟩⟩⟩ = c := by
  let S := Local B hh hf roots
  let col : S.LevelTuple → Fin (q+1) :=
    fun x => colour ⟨m+x.1,ambientCell B hh hf roots x.2⟩
  obtain ⟨r,eta,c,ha,hd⟩ := AxiomatizedMilliken.denseMatrix e S q col
  refine ⟨r,eta,c,(ambientCell_admissible B hh hf roots eta).mp ha,?_⟩
  intro n M hn hM X hX
  obtain ⟨H,hMH,L,hL⟩ := hd n M hn hM
  let hnH : n ≤ H := hM.le.trans hMH
  let L' := L.restrict X hX
  obtain ⟨g,hg⟩ := ageMap_of_lift B hh hf roots hnH hr L'
  refine ⟨H,hMH,g,?_⟩
  intro x hx
  let y : (j : Fin e) → {v // v ∈ S.coneDemands eta n j} :=
    fun j => ⟨(x j).val,hX j (x j).property⟩
  have hy : S.Admissible (System.Lift.oldTuple (S := S)
      (X := S.coneDemands eta n) y) :=
    (ambientCell_admissible B hh hf roots _).mpr hx
  have hcolour := hL y hy
  have hcell : (fun j => g.map ⟨oldTagged B hh hf roots ⟨j,x j⟩,
        ⟨⟨j,x j⟩,rfl⟩⟩) = ambientCell B hh hf roots (L.newTuple y) := by
    funext j
    exact hg ⟨j,x j⟩
  rw [hcell]
  exact hcolour

end
end AxiomatizedMilliken.Aged.GoodPresentation
