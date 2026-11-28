import AxiomatizedMilliken.BoundaryInverse
import AxiomatizedMilliken.StrongFromDensity
import Milliken.GeneralTree.ConeStrong

/-!
# Relative one-step pigeonhole for safe strong subtrees

This is the finite-colour relative theorem in the manuscript,
conditional only on the dense-matrix theorem already targeted
in tracks A--E. It quantifies over all intrinsic finite boring
extensions through their safe infinite realizations. No new
Ramsey axiom, fixed branching bound, or assumed A.4 is used.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace SingleTree
variable (S : System 1)

/-- Full protection of every ambient level strictly before m. -/
def FixesBefore (R : S.SafeStrong) (m : ℕ) : Prop :=
  (∀ j, j < m → R.levels j = j) ∧
    ∀ j, j < m → ∀ x : AtLevel (T S) j, x.val ∈ (R.strong 0).carrier

/-- A one-level boring extension is expressed by its actual finite
carrier; any safe realization may be used as its witness. -/
def RelativePigeonholeProperty : Prop :=
  ∀ k q : ℕ, ∀ A : S.SafeStrong,
    ∀ colour : FiniteBoringApprox S (k+1) → Fin (q+1),
      ∃ (R : S.SafeStrong) (c : Fin (q+1)),
        (∀ hk : 0 < k, FixesBefore S R ((A.strong 0).levels (k-1)+1)) ∧
        ∀ B : S.SafeStrong,
          (B.strong 0).initialPart k = (A.strong 0).initialPart k →
          (B.strong 0).initialPart (k+1) ⊆ (R.strong 0).carrier →
          colour (ofSafe S B (k+1)) = c

/-- Positive stems: apply density to the complete product of the
mandatory child cones, and graft the resulting safe family. -/
theorem positive_pigeonhole {n q : ℕ} (A : S.SafeStrong)
    (colour : FiniteBoringApprox S (n+2) → Fin (q+1))
    (hd : ∀ d : ℕ, ∀ T : System d, T.DenseMatrixProperty) :
    ∃ (R : S.SafeStrong) (c : Fin (q+1)),
      FixesBefore S R ((A.strong 0).levels n+1) ∧
      ∀ B : S.SafeStrong,
        (B.strong 0).initialPart (n+1) = (A.strong 0).initialPart (n+1) →
        (B.strong 0).initialPart (n+2) ⊆ (R.strong 0).carrier →
        colour (ofSafe S B (n+2)) = c := by
  let W := intrinsicWitnessOfStrong (A.strong 0) (n+1)
  have he : (Boundary.completed S W).initialPart (n+1) = (A.strong 0).initialPart (n+1) :=
    FiniteCompletion.extend_initialPart W
  have hs : SafePrefix S (Boundary.completed S W) (n+1) :=
    (safePrefix_congr S he).mpr (safePrefix_of_safe S A (n+1))
  let col := Boundary.colour S W colour hs
  obtain ⟨P,c,hP⟩ := System.strong_of_dense
    (hd (Boundary.dim S W) (Boundary.system S W)) col
  let R := Cone.graft S (Boundary.roots S W) P (Nat.succ_pos _)
  refine ⟨R,c,?_,?_⟩
  · constructor
    · intro j hj
      exact Cone.graftLevels_before S (Boundary.roots S W) P hj
    · intro j hj x
      exact Cone.graft_protected S (Boundary.roots S W) P (Nat.succ_pos _) j hj 0 x.val x.property
  · intro B hstem hsub
    let G := B.strong 0
    have hg : G.initialPart (n+1) = W.carrier := hstem
    obtain ⟨k,hh,hm⟩ := Boundary.exists_retained_cell S W P G hg hsub
    let x := Boundary.encodeExtension S W G hg hh
    have hlegal : (Boundary.system S W).Admissible x :=
      Boundary.encodeExtension_admissible S W G hg hh (safePrefix_of_safe S B (n+2)) hs
    have hcol := hP k x hm hlegal
    have hcol' := (Boundary.colour_admissible S W colour hs x hlegal).symm.trans hcol
    have hEq : Boundary.extension S W x hs hlegal = ofSafe S B (n+2) := by
      apply finiteBoringApprox_ext S
      change (Boundary.realization S W x).initialPart (n+2) = G.initialPart (n+2)
      exact Boundary.encodeExtension_prefix S W G hg hh
    exact (congrArg colour hEq) ▸ hcol'

/-- Realize a singleton admissible tuple as a finite boring tree.
The ordinary ambient cone has consecutive selected levels. -/
def singletonTree {h : ℕ} (x : S.forest.Tuple h) : StrongSubtree (T S) :=
  (identityStrongSubtree (T S)).coneStrong h (x 0).val ⟨Set.mem_univ _, (x 0).property⟩

theorem singletonTree_frontier {h : ℕ} (x : S.forest.Tuple h) :
    levelCarrier S (singletonTree S x).carrier h = S.forest.tupleSet x := by
  ext z
  rcases z with ⟨i,z⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  constructor
  · rintro ⟨w,hw,he⟩
    have he' : w = z := eq_of_heq (Sigma.mk.inj he).2
    subst w
    have hle : (x 0).val ≤ z.val := hw.2
    have heq := (T S).eq_of_le_of_level_eq hle ((x 0).property.trans z.property.symm)
    exact ⟨0,congrArg (fun y : AtLevel (T S) h => (⟨0,y⟩ : S.forest.Node h))
      (Subtype.ext heq)⟩
  · rintro ⟨j,hj⟩
    have hj' : j = 0 := Subsingleton.elim _ _
    subst j
    have he' : x 0 = z := eq_of_heq (Sigma.mk.inj hj).2
    subst z
    exact ⟨x 0,⟨Set.mem_univ _,le_rfl⟩,rfl⟩

theorem singletonTree_safePrefix {h : ℕ} (x : S.forest.Tuple h)
    (hx : S.Admissible x) : SafePrefix S (singletonTree S x) 1 := by
  constructor
  · intro _
    change S.BoringInterval 0 (levelCarrier S (singletonTree S x).carrier (h+0))
    rw [Nat.add_zero, singletonTree_frontier S x]
    exact hx
  · intro j hj
    omega

def singletonApprox {h : ℕ} (x : S.forest.Tuple h) (hx : S.Admissible x) :
    FiniteBoringApprox S 1 :=
  fromPrefix S (singletonTree S x) 1 (singletonTree_safePrefix S x hx)

theorem initialPart_one (G : StrongSubtree (T S)) :
    G.initialPart 1 = {G.root} := by
  have he : G.initialPart 1 = G.initialPart 0 ∪ G.sourceLevel 0 := G.initialPart_succ 0
  rw [G.initialPart_zero, Set.empty_union, G.sourceLevel_zero_eq_singleton] at he
  exact he

theorem singletonApprox_carrier {h : ℕ} (x : S.forest.Tuple h) (hx : S.Admissible x) :
    (singletonApprox S x hx).val.carrier = {(x 0).val} :=
  initialPart_one S (singletonTree S x)

/-- Empty stem: the colouring is just a colouring of admissible
one-coordinate level tuples. -/
theorem empty_pigeonhole {q : ℕ} (colour : FiniteBoringApprox S 1 → Fin (q+1))
    (hd : S.DenseMatrixProperty) :
    ∃ (R : S.SafeStrong) (c : Fin (q+1)), ∀ B : S.SafeStrong,
      (B.strong 0).initialPart 1 ⊆ (R.strong 0).carrier →
      colour (ofSafe S B 1) = c := by
  classical
  let col : S.LevelTuple → Fin (q+1) := fun x =>
    if hx : S.Admissible x.2 then colour (singletonApprox S x.2 hx) else 0
  obtain ⟨R,c,hR⟩ := System.strong_of_dense hd col
  refine ⟨R,c,?_⟩
  intro B hsub
  let G := B.strong 0
  have hg : G.root ∈ G.initialPart 1 := ⟨G.root_mem,0,by omega,G.root_level⟩
  obtain ⟨k,hk⟩ := (R.strong 0).carrier_levels G.root (hsub hg)
  have hheight : G.levels 0 = R.levels k :=
    G.root_level.symm.trans (hk.trans (congrFun (R.synchronized 0) k))
  let x0 : AtLevel (T S) (R.levels k) :=
    ⟨G.root,G.root_level.trans hheight⟩
  let x : S.forest.Tuple (R.levels k) :=
    fun i => (Subsingleton.elim (0 : Fin 1) i) ▸ x0
  have hx0 : x 0 = x0 := rfl
  have hmem (i : Fin 1) : (x i).val ∈ (R.strong i).carrier := by
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    exact hsub hg
  have hlegal : S.Admissible x := by
    have he : S.forest.tupleSet x = levelCarrier S G.carrier (R.levels k) := by
      ext z
      rcases z with ⟨i,z⟩
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      constructor
      · rintro ⟨i,hi⟩
        have hi' : i = 0 := Subsingleton.elim _ _
        subst i
        have hz : x 0 = z := eq_of_heq (Sigma.mk.inj hi).2
        refine ⟨z,?_,rfl⟩
        change z.val ∈ G.carrier
        have he' : G.root = z.val := congrArg Subtype.val hz
        rw [← he']
        exact G.root_mem
      · rintro ⟨y,hy,he⟩
        have he' : y = z := eq_of_heq (Sigma.mk.inj he).2
        subst y
        have hroot : G.root = z.val :=
          (T S).eq_of_le_of_level_eq (G.root_below z.val hy)
            (G.root_level.trans (hheight.trans z.property.symm))
        exact ⟨0,congrArg (fun u : AtLevel (T S) (R.levels k) =>
          (⟨0,u⟩ : S.forest.Node (R.levels k))) (Subtype.ext hroot)⟩
    have h := (safePrefix_of_safe S B 1).1 (by omega)
    have htransport : ∀ l : ℕ, G.levels 0 = l →
        S.BoringInterval 0 (levelCarrier S G.carrier l) := by
      intro l hl
      subst l
      exact h
    exact (congrArg (S.BoringInterval 0) he).mpr (htransport _ hheight)
  have hc := hR k x hmem hlegal
  change col ⟨R.levels k,x⟩ = c at hc
  have hc' : colour (singletonApprox S x hlegal) = c :=
    (show col ⟨R.levels k,x⟩ = colour (singletonApprox S x hlegal) from dif_pos hlegal).symm.trans hc
  have he : singletonApprox S x hlegal = ofSafe S B 1 := by
    apply finiteBoringApprox_ext S
    rw [singletonApprox_carrier S x hlegal, ofSafe_carrier S B 1, initialPart_one S G] <;> rfl
  exact (congrArg colour he) ▸ hc'

theorem relativePigeonhole_of_dense
    (hd : ∀ d : ℕ, ∀ T : System d, T.DenseMatrixProperty) :
    RelativePigeonholeProperty S := by
  intro k q A colour
  cases k with
  | zero =>
      obtain ⟨R,c,hR⟩ := empty_pigeonhole S colour (hd 1 S)
      refine ⟨R,c,?_,?_⟩
      · intro h
        omega
      · intro B _ hB
        exact hR B hB
  | succ n =>
      obtain ⟨R,c,hR,hcol⟩ := positive_pigeonhole S A colour hd
      refine ⟨R,c,?_,hcol⟩
      intro _
      simpa only [Nat.succ_sub_one] using hR

end SingleTree
end
end AxiomatizedMilliken
