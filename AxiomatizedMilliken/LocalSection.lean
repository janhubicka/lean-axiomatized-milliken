import AxiomatizedMilliken.EraseConstraint
import AxiomatizedMilliken.ConeSystem
import AxiomatizedMilliken.StrongFromDensity

/-!
# Local preliminary stabilization using the lower-dimensional theorem

Use one cone above each coordinate of a legal base tuple. Temporarily
erase the spectator's constraint and colour the product by evaluation
against its original zero path. The spectator's actual choice in the
lower-dimensional theorem is immaterial. Restoring literal-zero
padding at the selected levels gives a safe local family, homogeneous
for every legal evaluation along the specified spectator ray.

This is the finite local Ramsey step of preliminary stabilization.
It does not assume the original-dimensional dense-matrix theorem.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree
noncomputable section

namespace LocalSection

variable {d m : ℕ} (S : System d) (star : Fin d)
    (u : S.forest.Tuple m)

def roots (u : S.forest.Tuple m) (i : Fin d) : S.forest.Node m :=
  ⟨i, u i⟩

theorem roots_injective : Function.Injective (roots S u) := by
  intro i j h
  exact congrArg Sigma.fst h

def local : System d := Cone.system S (roots S u)

theorem local_profiled : (local S u).profiled = S.profiled := by
  ext i
  exact Cone.profiled_iff S (roots S u) i

def erased : System d := (local S u).eraseConstraint star

theorem erased_card (hs : star ∈ S.profiled) :
    (erased S star u).profiled.card + 1 = S.profiled.card := by
  have he : star ∈ (local S u).profiled := by
    rw [local_profiled S u]
    exact hs
  have h := (local S u).erase_card star he
  rw [local_profiled S u] at h
  exact h

def sectionTuple {n : ℕ} (x : (local S u).forest.Tuple n) :
    S.forest.Tuple (m + n) :=
  fun i => if i = star then
    S.forest.zeroTo i (show m ≤ m + n by omega) (u i)
  else (Cone.decode S.forest (roots S u i) (x i)).val

theorem sectionTuple_star {n : ℕ} (x : (local S u).forest.Tuple n) :
    sectionTuple S star u x star =
      S.forest.zeroTo star (show m ≤ m + n by omega) (u star) := by
  simp [sectionTuple]

theorem sectionTuple_other {n : ℕ} (x : (local S u).forest.Tuple n)
    (i : Fin d) (hi : i ≠ star) :
    sectionTuple S star u x i =
      (Cone.decode S.forest (roots S u i) (x i)).val := by
  simp [sectionTuple, hi]

theorem sectionTuple_congr {n : ℕ} (x y : (local S u).forest.Tuple n)
    (he : ∀ i, i ≠ star → x i = y i) :
    sectionTuple S star u x = sectionTuple S star u y := by
  funext i
  by_cases hi : i = star
  · subst i
    rw [sectionTuple_star S star u x, sectionTuple_star S star u y]
  · rw [sectionTuple_other S star u x i hi, sectionTuple_other S star u y i hi,
      he i hi]

theorem decode_withoutRow {n : ℕ} (x : (local S u).forest.Tuple n) :
    Cone.decodeNode S.forest (roots S u) ''
        (local S u).withoutRow star ((local S u).forest.tupleSet x) =
      S.withoutRow star (S.forest.tupleSet (sectionTuple S star u x)) := by
  ext z
  constructor
  · rintro ⟨_, ⟨⟨i, rfl⟩, hi⟩, rfl⟩
    change i ≠ star at hi
    refine ⟨⟨i, ?_⟩, hi⟩
    exact congrArg (fun w : AtLevel (S.forest.tree i) (m + n) =>
      (⟨i, w⟩ : S.forest.Node (m + n))) (sectionTuple_other S star u x i hi)
  · rintro ⟨⟨i, rfl⟩, hi⟩
    change i ≠ star at hi
    refine ⟨⟨i, x i⟩, ⟨⟨i, rfl⟩, hi⟩, ?_⟩
    exact congrArg (fun w : AtLevel (S.forest.tree i) (m + n) =>
      (⟨i, w⟩ : S.forest.Node (m + n))) (sectionTuple_other S star u x i hi).symm

theorem sectionTuple_base {n : ℕ} (x : (local S u).forest.Tuple n) :
    S.forest.ancestor (show m ≤ m + n by omega) ''
        S.forest.tupleSet (sectionTuple S star u x) = S.forest.tupleSet u := by
  have he (i : Fin d) :
      AtLevel.ancestor (S.forest.tree i) (show m ≤ m + n by omega)
        (sectionTuple S star u x i) = u i := by
    by_cases hi : i = star
    · subst i
      rw [sectionTuple_star S star u x]
      exact S.forest.ancestor_zeroTo star _ (u star)
    · rw [sectionTuple_other S star u x i hi]
      exact AtLevel.ancestor_eq_of_le _ _ _ _
        (Cone.decode S.forest (roots S u i) (x i)).property
  ext z
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨i, ?_⟩
    exact congrArg (fun w : AtLevel (S.forest.tree i) m =>
      (⟨i, w⟩ : S.forest.Node m)) (he i).symm
  · rintro ⟨i, rfl⟩
    refine ⟨⟨i, sectionTuple S star u x i⟩, ⟨i, rfl⟩, ?_⟩
    exact congrArg (fun w : AtLevel (S.forest.tree i) m =>
      (⟨i, w⟩ : S.forest.Node m)) (he i)

/-- The legal-base condition is essential: the cone rule deliberately
forgets the history before its root. After the base, the spectator
takes only zero endpoints. -/
theorem section_admissible_iff (hu : S.Admissible u) {n : ℕ}
    (x : (local S u).forest.Tuple n) :
    (erased S star u).Admissible x ↔ S.Admissible (sectionTuple S star u x) := by
  let L := local S u
  let X := L.forest.tupleSet x
  let Y := S.forest.tupleSet (sectionTuple S star u x)
  have hfront : (erased S star u).Admissible x ↔
      S.BoringInterval m (S.withoutRow star Y) := by
    change (L.eraseConstraint star).BoringInterval 0 X ↔ _
    calc
      (L.eraseConstraint star).BoringInterval 0 X ↔
          L.BoringInterval 0 (L.withoutRow star X) :=
        L.erase_interval_iff star X
      _ ↔ S.BoringInterval m
          (Cone.decodeNode S.forest (roots S u) '' L.withoutRow star X) :=
        Cone.boringInterval_iff S (roots S u) (n := 0) _
      _ ↔ S.BoringInterval m (S.withoutRow star Y) :=
        Iff.of_eq (congrArg (S.BoringInterval m) (decode_withoutRow S star u x))
  have hsuff : S.BoringInterval m (S.withoutRow star Y) ↔
      S.BoringInterval m Y := by
    constructor
    · intro hb
      apply S.restore_interval star Y ((S.erase_interval_iff star Y).mpr hb)
      intro t ht hmt z hz hstar
      obtain ⟨i, rfl⟩ := hz
      change i = star at hstar
      subst i
      change S.forest.ancestor (Nat.succ_le_of_lt ht)
        ⟨star, sectionTuple S star u x star⟩ ∈ S.ignored t
      rw [sectionTuple_star S star u x]
      exact S.zeroTo_ancestor_ignored star _ hmt ht (u star)
    · exact S.interval_mono (fun z hz => hz.1)
  have hprefix : S.BoringInterval 0
      (S.forest.ancestor (show m ≤ m + n by omega) '' Y) := by
    change S.BoringInterval 0 (S.forest.ancestor _ ''
      S.forest.tupleSet (sectionTuple S star u x))
    rw [sectionTuple_base S star u x]
    exact hu
  exact hfront.trans (hsuff.trans (((S.interval_split (Nat.zero_le m)
    (show m ≤ m + n by omega) Y).trans (and_iff_right hprefix)).symm))

def sectionColour {q : ℕ} (colour : S.LevelTuple → Fin (q + 1)) :
    (erased S star u).LevelTuple → Fin (q + 1) :=
  fun x => colour ⟨m + x.1, sectionTuple S star u x.2⟩

/-- The lower-dimensional dense-matrix theorem supplies a local
homogeneous family. Restore the spectator with zeros, without
changing any other row or any selected level. -/
theorem homogeneous_local {q : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (hu : S.Admissible u) (hd : (erased S star u).DenseMatrixProperty) :
    ∃ (R : (local S u).SafeStrong) (c : Fin (q + 1)),
      (local S u).ZeroPadded star R ∧
      ∀ k (x : (local S u).forest.Tuple (R.levels k)),
        (∀ i, (x i).val ∈ (R.strong i).carrier) →
        S.Admissible (sectionTuple S star u x) →
        colour ⟨m + R.levels k, sectionTuple S star u x⟩ = c := by
  classical
  obtain ⟨B, c, hB⟩ := (System.strong_of_dense hd (sectionColour S star u colour))
  let R := (local S u).restore star B
  refine ⟨R, c, (local S u).restore_padded star B, ?_⟩
  intro k x hx ha
  obtain ⟨w, hw⟩ := (B.strong star).sourceLevel_nonempty k
  let ws : AtLevel ((local S u).forest.tree star) (R.levels k) :=
    ⟨w, hw.2.trans (congrFun (B.synchronized star) k)⟩
  let y : (local S u).forest.Tuple (R.levels k) :=
    fun i => if hi : i = star then hi.symm ▸ ws else x i
  have hys : y star = ws := by
    dsimp [y]
    simp only [dif_pos rfl]
  have hyo (i : Fin d) (hi : i ≠ star) : y i = x i := by
    dsimp [y]
    exact dif_neg hi
  have hym (i : Fin d) : (y i).val ∈ (B.strong i).carrier := by
    by_cases hi : i = star
    · subst i
      rw [hys]
      exact hw.1
    · rw [hyo i hi]
      have hmem := hx i
      change (x i).val ∈ (((local S u).restore star B).strong i).carrier at hmem
      rw [(local S u).restore_other star B i hi] at hmem
      exact hmem
  have he := sectionTuple_congr S star u y x hyo
  have hy : (erased S star u).Admissible y :=
    (section_admissible_iff S star u hu y).mpr (he.symm ▸ ha)
  have hc := hB k y hym hy
  change colour ⟨m + R.levels k, sectionTuple S star u y⟩ = c at hc
  rwa [he] at hc

end LocalSection
end
end AxiomatizedMilliken
