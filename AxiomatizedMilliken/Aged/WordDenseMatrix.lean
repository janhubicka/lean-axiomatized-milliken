import AxiomatizedMilliken.Aged.WordAgeMaps

/-!
# Dense matrices in the literal word coordinates

The generic cone theorem returns a joint age map on the tagged
union of demands. Transport it through the word-tree equivalence,
then complete it on the entire level by zero padding outside that
union. The result is exactly the full-level operation required by
the coding synchronization and relative pigeonhole recursion.

Heights in the conclusion are offsets from the original cone
level m, so no subtraction of dependent Fin indices is necessary.
-/

namespace AxiomatizedMilliken.Aged
open Milliken Milliken.GeneralTree
open AxiomatizedMilliken.Applications.WordProfiles
open GoodPresentation
noncomputable section

variable {P : Palette} {K : ModelClass P}

def tagWord {n : ℕ} (w : Words P n) : (forest P.zero).Node n :=
  ⟨0,(tower P.zero).encode w⟩

def decodeWord {n : ℕ} (x : (forest P.zero).Node n) : Words P n :=
  (tower P.zero).decode x.2

theorem decodeWord_tag {n : ℕ} (w : Words P n) :
    decodeWord (tagWord w) = w := (tower P.zero).decode_encode w

theorem tagWord_decode {n : ℕ} (x : (forest P.zero).Node n) :
    tagWord (decodeWord x) = x := by
  rcases x with ⟨i,y⟩
  have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
  subst i
  exact congrArg (fun z : AtLevel (tree P.zero) n =>
    (⟨0,z⟩ : (forest P.zero).Node n)) ((tower P.zero).encode_decode y)

theorem tagWord_injective {n : ℕ} :
    Function.Injective (tagWord (P := P) (n := n)) :=
  fun _ _ h => (decodeWord_tag _).symm.trans
    ((congrArg (decodeWord (P := P)) h).trans (decodeWord_tag _))

theorem decodeWord_ancestor {n h : ℕ} (hn : n ≤ h)
    (x : (forest P.zero).Node h) :
    decodeWord ((forest P.zero).ancestor hn x) = cut hn (decodeWord x) :=
  (tower P.zero).decode_ancestor hn x.2

theorem taggedAge_word (A : GoodPresentation K) {L : Type} {n : ℕ}
    (f : L → (forest P.zero).Node n) :
    A.taggedAge f = age K (A.model.initialModel n) (fun l => decodeWord (f l)) := rfl

theorem taggedAge_tag (A : GoodPresentation K) {L : Type} {n : ℕ}
    (f : L → Words P n) :
    A.taggedAge (fun l => tagWord (f l)) =
      age K (A.model.initialModel n) f := by
  rw [taggedAge_word]
  exact congrArg (age K (A.model.initialModel n))
    (funext (fun l => decodeWord_tag (f l)))

theorem word_le_of_cut {n h : ℕ} (hn : n ≤ h)
    (w : Words P n) (v : Words P h) (he : cut hn v = w) :
    ((tower P.zero).encode w).val ≤ ((tower P.zero).encode v).val := by
  have ha : AtLevel.ancestor (tree P.zero) hn ((tower P.zero).encode v) =
      (tower P.zero).encode w := by
    apply ((tower P.zero).levelEquiv n).injective
    change (tower P.zero).decode
      (AtLevel.ancestor (tower P.zero).ambient hn ((tower P.zero).encode v)) =
        (tower P.zero).decode ((tower P.zero).encode w)
    exact ((tower P.zero).decode_ancestor hn _).trans
      ((congrArg (cut hn) ((tower P.zero).decode_encode v)).trans
        (he.trans ((tower P.zero).decode_encode w).symm))
  have hl := AtLevel.ancestor_le (tree P.zero) hn ((tower P.zero).encode v)
  rw [ha] at hl
  exact hl

def coneWord {m n : ℕ} (w : Words P m)
    (x : AtLevel (Cone.ambient (forest P.zero) (tagWord w)) n) :
    Words P (m+n) :=
  decodeWord (Cone.decodeNode (forest P.zero) (fun _ : Fin 1 => tagWord w) ⟨0,x⟩)

theorem coneWord_root {m n : ℕ} (w : Words P m)
    (x : AtLevel (Cone.ambient (forest P.zero) (tagWord w)) n) :
    cut (Nat.le_add_right m n) (coneWord w x) = w := by
  let roots : Fin 1 → (forest P.zero).Node m := fun _ => tagWord w
  let z : (Cone.forest (forest P.zero) roots).Node n := ⟨0,x⟩
  exact (decodeWord_ancestor (Nat.le_add_right m n)
    (Cone.decodeNode (forest P.zero) roots z)).symm.trans
    ((congrArg (decodeWord (P := P)) (Cone.root_of_decode (forest P.zero) roots z)).trans
      (decodeWord_tag w))

def coneEncodeWord {m n : ℕ} (w : Words P m) (v : Words P (m+n))
    (he : cut (Nat.le_add_right m n) v = w) :
    AtLevel (Cone.ambient (forest P.zero) (tagWord w)) n :=
  Cone.encode (forest P.zero) (tagWord w)
    ⟨(tower P.zero).encode v,word_le_of_cut (Nat.le_add_right m n) w v he⟩

theorem coneWord_encode {m n : ℕ} (w : Words P m) (v : Words P (m+n))
    (he : cut (Nat.le_add_right m n) v = w) :
    coneWord w (coneEncodeWord w v he) = v := by
  change (tower P.zero).decode
    (Cone.decode (forest P.zero) (tagWord w) (coneEncodeWord w v he)).val = v
  unfold coneEncodeWord
  rw [Cone.decode_encode]
  exact (tower P.zero).decode_encode v

theorem coneWord_le {m n h : ℕ} (w : Words P m)
    (x : AtLevel (Cone.ambient (forest P.zero) (tagWord w)) n)
    (y : AtLevel (Cone.ambient (forest P.zero) (tagWord w)) h)
    (hn : n ≤ h)
    (he : cut (Nat.add_le_add_left hn m) (coneWord w y) = coneWord w x) :
    x.val ≤ y.val := by
  apply (Cone.decode_le_iff (forest P.zero) (tagWord w) x y).mpr
  have hx : (tower P.zero).encode (coneWord w x) =
      (Cone.decode (forest P.zero) (tagWord w) x).val :=
    (tower P.zero).encode_decode _
  have hy : (tower P.zero).encode (coneWord w y) =
      (Cone.decode (forest P.zero) (tagWord w) y).val :=
    (tower P.zero).encode_decode _
  rw [← hx,← hy]
  exact word_le_of_cut (Nat.add_le_add_left hn m) _ _ he

/-- Full-level form of the aged dense-matrix corollary. The map
on unused words is completed by zeros, with the entire full-level
age preserved. No additional partition principle is needed. -/
theorem wordDenseMatrix (A : GoodPresentation K) (hh : Hereditary K)
    (hf : FreeClosed K) {e m : ℕ} (W : Fin e → Words P m)
    (hi : Function.Injective W) (q : ℕ)
    (χ : (Σ n : ℕ, Fin e → Words P n) → Fin (q+1)) :
    ∃ (r : ℕ) (eta : Fin e → Words P (m+r)) (c : Fin (q+1)),
      (∀ j, cut (Nat.le_add_right m r) (eta j) = W j) ∧
      age K (A.model.initialModel (m+r)) eta = age K (A.model.initialModel m) W ∧
      ∀ (n M : ℕ) (hrn : r ≤ n) (hnM : n < M),
        ∃ (H : ℕ) (hMH : M ≤ H) (g : Words P (m+n) → Words P (m+H)),
          (∀ w, cut (Nat.add_le_add_left (hnM.le.trans hMH) m) (g w) = w) ∧
          age K (A.model.initialModel (m+H)) g =
            age K (A.model.initialModel (m+n)) (id : Words P (m+n) → Words P (m+n)) ∧
          ∀ f : Fin e → Words P (m+n),
            (∀ j, cut (Nat.add_le_add_left hrn m) (f j) = eta j) →
            age K (A.model.initialModel (m+n)) f = age K (A.model.initialModel m) W →
            χ ⟨m+H,g ∘ f⟩ = c := by
  classical
  let roots : Fin e → (forest P.zero).Node m := fun j => tagWord (W j)
  let S := Cone.system (A.ageSystem hh hf) roots
  let col : (Σ n : ℕ, Fin e → (forest P.zero).Node n) → Fin (q+1) :=
    fun t => χ ⟨t.1,fun j => decodeWord (t.2 j)⟩
  have hroots : Function.Injective roots := tagWord_injective.comp hi
  obtain ⟨r,z,c,hz,hd⟩ := A.agedDenseMatrix hh hf roots hroots q col
  let eta : Fin e → Words P (m+r) := fun j => coneWord (W j) (z j)
  have he : ∀ j, cut (Nat.le_add_right m r) (eta j) = W j :=
    fun j => coneWord_root (W j) (z j)
  have ha : age K (A.model.initialModel (m+r)) eta =
      age K (A.model.initialModel m) W := by
    rw [taggedAge_word,taggedAge_tag] at hz
    exact hz
  refine ⟨r,eta,c,he,ha,?_⟩
  intro n M hrn hnM
  let X := S.coneDemands z n
  obtain ⟨H,hMH,L,hL⟩ := hd n M hrn hnM X (fun _ => Set.Subset.rfl)
  let hnH : m+n ≤ m+H := Nat.add_le_add_left (hnM.le.trans hMH) m
  let Y : Set (Words P (m+n)) :=
    {w | tagWord w ∈ Set.range (A.oldTagged hh hf roots (X := X))}
  let θ : Y → Set.range (A.oldTagged hh hf roots (X := X)) :=
    fun w => ⟨tagWord w.val,w.property⟩
  let liftWords : Y → Words P (m+H) := fun w => decodeWord (L.map (θ w))
  have hcut (w : Y) : cut hnH (liftWords w) = w.val := by
    exact (decodeWord_ancestor hnH (L.map (θ w))).symm.trans
      ((congrArg (decodeWord (P := P)) (L.ancestor (θ w))).trans (decodeWord_tag w.val))
  have hpres : age K (A.model.initialModel (m+n)) (fun w : Y => w.val) =
      age K (A.model.initialModel (m+H)) liftWords := by
    let U := Set.range (A.oldTagged hh hf roots (X := X))
    have hLage : age K (A.model.initialModel (m+H))
        (fun v : U => decodeWord (L.map v)) =
        age K (A.model.initialModel (m+n)) (fun v : U => decodeWord v.val) :=
      L.preserves
    have h := age_family_pullback (A.model.initialModel (m+H))
      (A.model.initialModel (m+n)) _ _ hLage θ
    change age K (A.model.initialModel (m+H)) liftWords =
      age K (A.model.initialModel (m+n)) (fun w : Y => decodeWord (tagWord w.val)) at h
    have hval : (fun w : Y => decodeWord (tagWord w.val)) = (fun w : Y => w.val) :=
      funext (fun w => decodeWord_tag w.val)
    exact (congrArg (age K (A.model.initialModel (m+n))) hval).symm.trans h.symm
  let g := completeWords Y liftWords
  refine ⟨H,hMH,g,completeWords_cut hnH Y liftWords hcut,
    completeWords_age hh hf A hnH Y liftWords hcut hpres,?_⟩
  intro f hprefix heAge
  have hbase (j : Fin e) : cut (Nat.le_add_right m n) (f j) = W j := by
    calc
      cut (Nat.le_add_right m n) (f j) =
          cut (Nat.le_add_right m r) (cut (Nat.add_le_add_left hrn m) (f j)) :=
        (cut_comp _ _ _).symm
      _ = cut (Nat.le_add_right m r) (eta j) := congrArg (cut _) (hprefix j)
      _ = W j := he j
  let x : (j : Fin e) → {v // v ∈ X j} := fun j =>
    ⟨coneEncodeWord (W j) (f j) (hbase j),
      coneWord_le (W j) (z j) _ hrn (by
        rw [coneWord_encode]
        exact hprefix j)⟩
  have hold (j : Fin e) : A.oldTagged hh hf roots ⟨j,x j⟩ = tagWord (f j) := by
    have hword : decodeWord (A.oldTagged hh hf roots ⟨j,x j⟩) = f j :=
      coneWord_encode (W j) (f j) (hbase j)
    exact (tagWord_decode _).symm.trans (congrArg tagWord hword)
  have hmem (j : Fin e) : f j ∈ Y := by
    change tagWord (f j) ∈ Set.range (A.oldTagged hh hf roots (X := X))
    exact ⟨⟨j,x j⟩,hold j⟩
  have holdfun : (fun j => A.oldTagged hh hf roots ⟨j,x j⟩) =
      (fun j => tagWord (f j)) := funext hold
  have hxage : A.taggedAge (fun j => A.oldTagged hh hf roots ⟨j,x j⟩) =
      A.taggedAge roots := by
    rw [holdfun,taggedAge_tag,taggedAge_tag]
    exact heAge
  have hcolour := hL x hxage
  change χ ⟨m+H,fun j => decodeWord
    (L.map ⟨A.oldTagged hh hf roots ⟨j,x j⟩,⟨⟨j,x j⟩,rfl⟩⟩)⟩ = c at hcolour
  have hnew : g ∘ f = fun j => decodeWord
      (L.map ⟨A.oldTagged hh hf roots ⟨j,x j⟩,⟨⟨j,x j⟩,rfl⟩⟩) := by
    funext j
    change completeWords Y liftWords (f j) = _
    rw [completeWords_mem Y liftWords (f j) (hmem j)]
    exact congrArg (fun w => decodeWord (L.map w)) (Subtype.ext (hold j).symm)
  rw [hnew]
  exact hcolour

end
end AxiomatizedMilliken.Aged
