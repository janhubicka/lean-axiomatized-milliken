import AxiomatizedMilliken.BoundaryColour
import AxiomatizedMilliken.GraftAgreement
import Milliken.GeneralTree.BoundaryTuple

/-!
# Every permitted one-step extension comes from its boundary cell

Use the ordinary boundary bijection for the completion of the stem.
Its carrier contains every strong tree with the same initial stem,
because it contains all descendants of the terminal frontier.
Exact cone-graft agreement then identifies every extension retained
in the graft with a cell of the selected safe cone family.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace SingleTree.Boundary

variable (S : System 1) {n : ℕ}
    (W : IntrinsicFiniteWitness (T S) (n + 1))

theorem refines_completed (G : StrongSubtree (T S))
    (hs : G.initialPart (n+1) = W.carrier) :
    G.Refines (completed S W) := by
  have he : G.initialPart (n+1) = (completed S W).initialPart (n+1) :=
    hs.trans (FiniteCompletion.extend_initialPart W).symm
  intro z hz
  obtain ⟨j, hj⟩ := G.carrier_levels z hz
  by_cases h : j < n+1
  · have hz' : z ∈ G.initialPart (n+1) := ⟨hz,j,h,hj⟩
    exact Or.inl ((congrArg (fun X : Set (T S) => z ∈ X) hs).mp hz')
  · have hnj : n ≤ j := by omega
    have hz' : z ∈ G.sourceLevel j := ⟨hz,hj⟩
    let p := G.sourceAncestorAt hnj hz'
    have hp := G.sourceAncestorAt_spec hnj hz'
    have hsource := prefix_sourceLevel_eq S he (Nat.lt_succ_self n)
    have hpc : p ∈ (completed S W).sourceLevel n :=
      (congrArg (fun X : Set (T S) => p ∈ X) hsource).mp hp.1
    have hpl : (T S).level p = FiniteCompletion.last W :=
      hpc.2.trans (FiniteCompletion.levels_old W le_rfl)
    have hpW : p ∈ W.carrier := FiniteCompletion.old_of_mem_le_last W hpc.1 hpl.le
    exact Or.inr ⟨p,⟨hpW,hpl⟩,hp.2⟩

theorem same_stem (G : StrongSubtree (T S)) (hs : G.initialPart (n+1) = W.carrier) :
    r (n+1) G = r (n+1) (completed S W) :=
  FiniteApprox.ext_carrier (hs.trans (FiniteCompletion.extend_initialPart W).symm)

def oldBoundaryTuple (G : StrongSubtree (T S)) (hs : G.initialPart (n+1) = W.carrier) :
    Base S W → T S :=
  G.boundaryTuple (completed S W) (refines_completed S W G hs)
    (n+1) (same_stem S W G hs)

theorem oldBoundaryTuple_range (G : StrongSubtree (T S))
    (hs : G.initialPart (n+1) = W.carrier) :
    Set.range (oldBoundaryTuple S W G hs) = G.sourceLevel (n+1) :=
  G.boundaryTuple_range (completed S W) (refines_completed S W G hs)
    (n+1) (same_stem S W G hs)

theorem oldBoundaryTuple_mem (G : StrongSubtree (T S))
    (hs : G.initialPart (n+1) = W.carrier) (b : Base S W) :
    oldBoundaryTuple S W G hs b ∈ G.sourceLevel (n+1) :=
  (congrArg (fun X : Set (T S) => oldBoundaryTuple S W G hs b ∈ X)
    (oldBoundaryTuple_range S W G hs)).mp ⟨b,rfl⟩

theorem oldBoundaryTuple_above (G : StrongSubtree (T S))
    (hs : G.initialPart (n+1) = W.carrier) (b : Base S W) :
    b.val ≤ oldBoundaryTuple S W G hs b := by
  have h := G.boundaryTuple_mem_cone (completed S W)
    (refines_completed S W G hs) (n+1) (same_stem S W G hs) b
  exact h.1.2

/-- The inverse cell at a specified common height. -/
def encodeExtension (G : StrongSubtree (T S))
    (hs : G.initialPart (n+1) = W.carrier) {h : ℕ}
    (hh : G.levels (n+1) = height S W + h) :
    (system S W).forest.Tuple h :=
  fun i => Cone.encode S.forest (roots S W i)
    ⟨⟨oldBoundaryTuple S W G hs ((enumeration S W) i),
      (oldBoundaryTuple_mem S W G hs ((enumeration S W) i)).2.trans hh⟩,
      oldBoundaryTuple_above S W G hs ((enumeration S W) i)⟩

theorem encodeExtension_decode (G : StrongSubtree (T S))
    (hs : G.initialPart (n+1) = W.carrier) {h : ℕ}
    (hh : G.levels (n+1) = height S W + h) (i : Fin (dim S W)) :
    (Cone.decode S.forest (roots S W i) (encodeExtension S W G hs hh i)).val.val =
      oldBoundaryTuple S W G hs ((enumeration S W) i) := by
  let x : Cone.Level S.forest (roots S W i) h :=
    ⟨⟨oldBoundaryTuple S W G hs ((enumeration S W) i),
      (oldBoundaryTuple_mem S W G hs ((enumeration S W) i)).2.trans hh⟩,
      oldBoundaryTuple_above S W G hs ((enumeration S W) i)⟩
  exact congrArg (fun z : Cone.Level S.forest (roots S W i) h => z.val.val)
    (Cone.decode_encode S.forest (roots S W i) x)

theorem encodeExtension_rawTuple (G : StrongSubtree (T S))
    (hs : G.initialPart (n+1) = W.carrier) {h : ℕ}
    (hh : G.levels (n+1) = height S W + h) :
    rawTuple S W (encodeExtension S W G hs hh) = oldBoundaryTuple S W G hs := by
  funext b
  let i := (enumeration S W).symm b
  calc
    rawTuple S W (encodeExtension S W G hs hh) b =
        oldBoundaryTuple S W G hs ((enumeration S W) i) :=
      encodeExtension_decode S W G hs hh i
    _ = oldBoundaryTuple S W G hs b :=
      congrArg (oldBoundaryTuple S W G hs) ((enumeration S W).apply_symm_apply b)

theorem encodeExtension_prefix (G : StrongSubtree (T S))
    (hs : G.initialPart (n+1) = W.carrier) {h : ℕ}
    (hh : G.levels (n+1) = height S W + h) :
    (realization S W (encodeExtension S W G hs hh)).initialPart (n+2) =
      G.initialPart (n+2) := by
  let x := encodeExtension S W G hs hh
  calc
    (realization S W x).initialPart (n+2) =
        W.carrier ∪ Set.range (rawTuple S W x) := by
      rw [StrongSubtree.initialPart_succ, realization_stem S W x,
        realization_top S W x]
    _ = G.initialPart (n+1) ∪ G.sourceLevel (n+1) := by
      rw [encodeExtension_rawTuple S W G hs hh, oldBoundaryTuple_range S W G hs, hs]
    _ = G.initialPart (n+2) := (G.initialPart_succ (n+1)).symm

theorem encodeExtension_admissible (G : StrongSubtree (T S))
    (hs : G.initialPart (n+1) = W.carrier) {h : ℕ}
    (hh : G.levels (n+1) = height S W + h)
    (hG : SafePrefix S G (n+2))
    (hW : SafePrefix S (completed S W) (n+1)) :
    (system S W).Admissible (encodeExtension S W G hs hh) :=
  (realization_boring_iff S W _ hW).mp
    ((safePrefix_congr S (encodeExtension_prefix S W G hs hh)).mpr hG)

/-- A retained finite extension has its top at a selected cone level;
all its endpoints lie in the prescribed active cone sectors. -/
theorem exists_retained_cell (R : (system S W).SafeStrong)
    (G : StrongSubtree (T S)) (hs : G.initialPart (n+1) = W.carrier)
    (hsub : G.initialPart (n+2) ⊆
      ((Cone.graft S (roots S W) R (Nat.succ_pos _)).strong 0).carrier) :
    ∃ (k : ℕ) (hh : G.levels (n+1) = height S W + R.levels k),
      ∀ i, (encodeExtension S W G hs hh i).val ∈ (R.strong i).carrier := by
  let Q := Cone.graft S (roots S W) R (Nat.succ_pos _)
  have he : G.initialPart (n+1) = (completed S W).initialPart (n+1) :=
    hs.trans (FiniteCompletion.extend_initialPart W).symm
  have hprev : G.levels n = FiniteCompletion.last W :=
    (prefix_height_eq S he (Nat.lt_succ_self n)).trans (FiniteCompletion.levels_old W le_rfl)
  have htop : height S W ≤ G.levels (n+1) := by
    have hlt : G.levels n < G.levels (n+1) := G.levels_strictMono (Nat.lt_succ_self n)
    unfold height
    omega
  obtain ⟨z,hz⟩ := G.sourceLevel_nonempty (n+1)
  have hzm : z ∈ G.initialPart (n+2) := ⟨hz.1,n+1,Nat.lt_succ_self _,hz.2⟩
  obtain ⟨j,hj⟩ := (Q.strong 0).carrier_levels z (hsub hzm)
  have hj' : G.levels (n+1) = Cone.graftLevels S (roots S W) R j :=
    hz.2.symm.trans (hj.trans (congrFun (Q.synchronized 0) j))
  have hjm : height S W ≤ j := by
    by_contra hn
    have hh := Cone.graftLevels_before S (roots S W) R (Nat.lt_of_not_ge hn)
    omega
  let k := j - height S W
  have hk : j = height S W + k := by dsimp [k]; omega
  have hh : G.levels (n+1) = height S W + R.levels k :=
    hj'.trans ((congrArg (Cone.graftLevels S (roots S W) R) hk).trans
      (Cone.graftLevels_after S (roots S W) R k))
  refine ⟨k,hh,?_⟩
  intro i
  let x := encodeExtension S W G hs hh i
  have hmem := oldBoundaryTuple_mem S W G hs ((enumeration S W) i)
  have hmem' : oldBoundaryTuple S W G hs ((enumeration S W) i) ∈ G.initialPart (n+2) :=
    ⟨hmem.1,n+1,Nat.lt_succ_self _,hmem.2⟩
  have hQ : (Cone.decode S.forest (roots S W i) x).val.val ∈ (Q.strong 0).carrier := by
    have hval := encodeExtension_decode S W G hs hh i
    exact (congrArg (fun v : T S => v ∈ (Q.strong 0).carrier) hval).mpr (hsub hmem')
  exact (Cone.graft_agrees S (roots S W) R (Nat.succ_pos _)
    (roots_injective S W) i k x).mp hQ

end SingleTree.Boundary
end
end AxiomatizedMilliken
