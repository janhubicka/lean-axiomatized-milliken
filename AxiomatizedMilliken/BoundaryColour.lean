import AxiomatizedMilliken.FinitePrefix
import AxiomatizedMilliken.ConeSystem
import Milliken.GeneralTree.BoundaryTupleRealization
import Milliken.GeneralTree.BoundaryIndex

/-!
# The colour of an admissible boundary-cone cell

Complete a nonempty finite stem by its consecutive terminal cones.
The next source frontier of that completion is exactly the actual
mandatory child frontier. Reuse the ordinary boundary-tuple realization
theorem for this completed tree. The only new requirement is that
the new frontier has a jointly boring interval after the boundary.

No Ramsey hypothesis enters this construction.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace SingleTree.Boundary

variable (S : System 1) {n : ℕ} (W : IntrinsicFiniteWitness (T S) (n+1))

abbrev completed := FiniteCompletion.extend W
abbrev Base := SourceBoundary (completed S W) (n+1)
noncomputable local instance : Fintype (Base S W) := Fintype.ofFinite _

def dim : ℕ := Fintype.card (Base S W)
def enumeration : Fin (dim S W) ≃ Base S W :=
  (Fintype.equivFin (Base S W)).symm

def height : ℕ := FiniteCompletion.last W + 1

theorem completed_height (h : ℕ) :
    (completed S W).levels (n+1+h) = height S W + h := by
  change FiniteCompletion.levels W (n+1+h) = _
  rw [FiniteCompletion.levels_tail W (by omega : n ≤ n+1+h)]
  unfold height
  omega

def roots (i : Fin (dim S W)) : S.forest.Node (height S W) :=
  ⟨0, ⟨((enumeration S W) i).val,
    ((enumeration S W) i).property.2.trans (by
      simpa only [Nat.add_zero] using completed_height S W 0)⟩⟩

theorem roots_injective : Function.Injective (roots S W) := by
  intro i j he
  apply (enumeration S W).injective
  apply Subtype.ext
  have hh : (roots S W i).2.val = (roots S W j).2.val := by
    have h := eq_of_heq (Sigma.mk.inj he).2
    exact congrArg (fun x : AtLevel (T S) (height S W) => x.val) h
  exact hh

def system := Cone.system S (roots S W)

/-- Decode a cone cell to the old boundary index type required by
the ordinary strong-subtree realization theorem. -/
def rawTuple {h : ℕ} (x : (system S W).forest.Tuple h) :
    Base S W → T S :=
  fun b => (Cone.decode S.forest (roots S W ((enumeration S W).symm b))
    (x ((enumeration S W).symm b))).val.val

theorem rawTuple_mem {h : ℕ} (x : (system S W).forest.Tuple h) (b : Base S W) :
    rawTuple S W x b ∈ (boundaryCones (completed S W) (n+1) b).sourceLevel h := by
  let i := (enumeration S W).symm b
  let y := Cone.decode S.forest (roots S W i) (x i)
  have hb : (roots S W i).2.val = b.val := by
    change ((enumeration S W) ((enumeration S W).symm b)).val = b.val
    exact congrArg Subtype.val ((enumeration S W).apply_symm_apply b)
  have hby : b.val ≤ y.val.val := by
    have hh : (roots S W i).2.val ≤ y.val.val := y.property
    exact (congrArg (fun a : T S => a ≤ y.val.val) hb).mp hh
  have hblev : (T S).level b.val = height S W :=
    b.property.2.trans (by simpa only [Nat.add_zero] using completed_height S W 0)
  have hbl : FiniteCompletion.last W ≤ (T S).level b.val := by
    rw [hblev]
    exact Nat.le_succ _
  obtain ⟨p, hp, hpb⟩ := FiniteCompletion.tail_of_mem_last_le W b.property.1 hbl
  rw [boundaryCones_sourceLevel]
  exact ⟨⟨Or.inr ⟨p, hp, hpb.trans hby⟩,
    y.val.property.trans (completed_height S W h).symm⟩, hby⟩

theorem rawTuple_synchronized {h : ℕ} (x : (system S W).forest.Tuple h) :
    IsSynchronizedBoundaryTuple (completed S W) (n+1) (rawTuple S W x) :=
  ⟨h, rawTuple_mem S W x⟩

def realization {h : ℕ} (x : (system S W).forest.Tuple h) :
    StrongSubtree (T S) :=
  boundaryTupleRealization (completed S W) (n+1) (rawTuple S W x)
    (rawTuple_synchronized S W x)

theorem realization_stem {h : ℕ} (x : (system S W).forest.Tuple h) :
    (realization S W x).initialPart (n+1) = W.carrier :=
  (congrArg FiniteApprox.carrier
    (boundaryTupleRealization_spec (completed S W) (n+1) (rawTuple S W x)
      (rawTuple_synchronized S W x)).2.1).trans
    (FiniteCompletion.extend_initialPart W)

theorem realization_top {h : ℕ} (x : (system S W).forest.Tuple h) :
    (realization S W x).sourceLevel (n+1) = Set.range (rawTuple S W x) :=
  (boundaryTupleRealization_spec (completed S W) (n+1) (rawTuple S W x)
    (rawTuple_synchronized S W x)).2.2

theorem realization_height {h : ℕ} (x : (system S W).forest.Tuple h) :
    (realization S W x).levels (n+1) = height S W + h := by
  obtain ⟨b⟩ := (inferInstance : Nonempty (Base S W))
  have hy : rawTuple S W x b ∈ (realization S W x).sourceLevel (n+1) :=
    (congrArg (fun A : Set (T S) => rawTuple S W x b ∈ A)
      (realization_top S W x)).mpr ⟨b, rfl⟩
  have hh : (T S).level (rawTuple S W x b) = height S W + h :=
    (Cone.decode S.forest (roots S W ((enumeration S W).symm b))
      (x ((enumeration S W).symm b))).val.property
  exact hy.2.symm.trans hh

/-- The tagged endpoint set of the cone cell is exactly the
new full frontier of its ordinary realization, at the same height. -/
theorem realization_frontier {h : ℕ} (x : (system S W).forest.Tuple h) :
    levelCarrier S (realization S W x).carrier (height S W + h) =
      Cone.decodeTupleSet S (roots S W) x := by
  ext z
  rcases z with ⟨i,z⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  constructor
  · rintro ⟨y, hy, he⟩
    have he' : y = z := eq_of_heq (Sigma.mk.inj he).2
    subst y
    have hm : z.val ∈ (realization S W x).sourceLevel (n+1) :=
      ⟨hy, z.property.trans (realization_height S W x).symm⟩
    obtain ⟨b, hb⟩ := (congrArg (fun A : Set (T S) => z.val ∈ A)
      (realization_top S W x)).mp hm
    let j := (enumeration S W).symm b
    refine ⟨j, ?_⟩
    exact congrArg (fun y : AtLevel (T S) (height S W+h) =>
      (⟨0,y⟩ : S.forest.Node (height S W+h))) (Subtype.ext hb)
  · rintro ⟨j, he⟩
    let b := (enumeration S W) j
    have hb : rawTuple S W x b =
        (Cone.decode S.forest (roots S W j) (x j)).val.val := by
      unfold rawTuple
      rw [(enumeration S W).symm_apply_apply j]
    have hz : (Cone.decode S.forest (roots S W j) (x j)).val = z :=
      eq_of_heq (Sigma.mk.inj he).2
    have hm : z.val ∈ (realization S W x).sourceLevel (n+1) :=
      (congrArg (fun A : Set (T S) => z.val ∈ A) (realization_top S W x)).mpr
        ⟨b, hb.trans (congrArg Subtype.val hz)⟩
    exact ⟨z, hm.1, rfl⟩

/-- Joint boringness of the entire new frontier is equivalent
to admissibility of the cone tuple. -/
theorem realization_boring_iff {h : ℕ} (x : (system S W).forest.Tuple h)
    (hs : SafePrefix S (completed S W) (n+1)) :
    SafePrefix S (realization S W x) (n+2) ↔ (system S W).Admissible x := by
  let G := realization S W x
  have he : G.initialPart (n+1) = (completed S W).initialPart (n+1) :=
    (realization_stem S W x).trans (FiniteCompletion.extend_initialPart W).symm
  have hstem : SafePrefix S G (n+1) := (safePrefix_congr S he).mpr hs
  have hprev : G.levels n = FiniteCompletion.last W :=
    (prefix_height_eq S he (Nat.lt_succ_self n)).trans
      (FiniteCompletion.levels_old W le_rfl)
  have htop : G.levels (n+1) = height S W+h := realization_height S W x
  have hgap : S.BoringInterval (G.levels n+1)
        (levelCarrier S G.carrier (G.levels (n+1))) ↔
      S.BoringInterval (height S W) (Cone.decodeTupleSet S (roots S W) x) := by
    have aux : ∀ (a b : ℕ), a = FiniteCompletion.last W → b = height S W+h →
        (S.BoringInterval (a+1) (levelCarrier S G.carrier b) ↔
          S.BoringInterval (height S W) (Cone.decodeTupleSet S (roots S W) x)) := by
      intro a b ha hb
      subst a
      subst b
      exact Iff.of_eq (congrArg (S.BoringInterval (height S W))
        (realization_frontier S W x))
    exact aux _ _ hprev htop
  have he' := safePrefix_succ_iff S G (Nat.succ_pos n)
  change SafePrefix S G (n+2) ↔ _
  calc
    SafePrefix S G (n+2) ↔
        S.BoringInterval (G.levels n+1) (levelCarrier S G.carrier (G.levels (n+1))) :=
      he'.trans (and_iff_right hstem)
    _ ↔ S.BoringInterval (height S W) (Cone.decodeTupleSet S (roots S W) x) := hgap
    _ ↔ (system S W).Admissible x := (Cone.admissible_iff S (roots S W) x).symm

def extension {h : ℕ} (x : (system S W).forest.Tuple h)
    (hs : SafePrefix S (completed S W) (n+1))
    (hx : (system S W).Admissible x) : FiniteBoringApprox S (n+2) :=
  fromPrefix S (realization S W x) (n+2)
    ((realization_boring_iff S W x hs).mpr hx)

theorem extension_carrier {h : ℕ} (x : (system S W).forest.Tuple h)
    (hs : SafePrefix S (completed S W) (n+1))
    (hx : (system S W).Admissible x) :
    (extension S W x hs hx).val.carrier = W.carrier ∪ Set.range (rawTuple S W x) := by
  change (realization S W x).initialPart (n+2) = _
  rw [StrongSubtree.initialPart_succ, realization_stem S W x, realization_top S W x]

def colour {q : ℕ} (c : FiniteBoringApprox S (n+2) → Fin (q+1))
    (hs : SafePrefix S (completed S W) (n+1)) :
    (system S W).LevelTuple → Fin (q+1) := by
  classical
  exact fun x => if hx : (system S W).Admissible x.2 then
    c (extension S W x.2 hs hx) else 0

theorem colour_admissible {q h : ℕ} (c : FiniteBoringApprox S (n+2) → Fin (q+1))
    (hs : SafePrefix S (completed S W) (n+1))
    (x : (system S W).forest.Tuple h) (hx : (system S W).Admissible x) :
    colour S W c hs ⟨h,x⟩ = c (extension S W x hs hx) := by
  classical
  unfold colour
  exact dif_pos hx

end SingleTree.Boundary
end
end AxiomatizedMilliken
