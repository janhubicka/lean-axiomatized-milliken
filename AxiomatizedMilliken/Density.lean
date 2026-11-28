import AxiomatizedMilliken.Statements
import AxiomatizedMilliken.ZeroPath

/-!
# Density reduction

Failure of a monochromatic safe dense lift persists at every later
complete demand level. The arbitrarily-high-target strengthening
follows from this downward closure.
-/

namespace AxiomatizedMilliken
open Milliken Milliken.GeneralTree

namespace System
variable {d : ℕ} (S : System d)

noncomputable def identitySafeStrong : S.SafeStrong where
  levels := fun n => n
  strict := strictMono_id
  strong := fun i => identityStrongSubtree (S.forest.tree i)
  synchronized := fun i => rfl
  root_boring := S.interval_refl _
  gaps_boring := fun j => S.interval_refl _

def DenseAt {q r : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (eta : S.forest.Tuple r) (c : Fin (q + 1)) (n H : ℕ) : Prop :=
  ∃ L : S.Lift (S.coneDemands eta n) H,
    ∀ x : (i : Fin d) → {a // a ∈ S.coneDemands eta n i},
      S.Admissible (Lift.oldTuple (S := S) (X := S.coneDemands eta n) x) →
      colour ⟨H, L.newTuple x⟩ = c

theorem denseAt_down {q r n n' H : ℕ}
    (colour : S.LevelTuple → Fin (q + 1))
    (eta : S.forest.Tuple r) (c : Fin (q + 1))
    (hnn' : n ≤ n') (hn'H : n' ≤ H)
    (h : S.DenseAt colour eta c n' H) :
    S.DenseAt colour eta c n H := by
  obtain ⟨L, hL⟩ := h
  let Z := S.zeroLift hnn' (S.coneDemands eta n)
  have hmem : ∀ i x, Z.map i x ∈ S.coneDemands eta n' i := by
    intro i x
    change (eta i).val ≤ (Z.map i x).val
    exact (show (eta i).val ≤ x.val.val from x.property).trans (Z.extends_node i x)
  let C := Z.comp L hnn' hn'H hmem
  refine ⟨C, ?_⟩
  intro x hx
  let y : (i : Fin d) → {a // a ∈ S.coneDemands eta n' i} :=
    fun i => ⟨Z.map i (x i), hmem i (x i)⟩
  have hy : S.Admissible (Lift.oldTuple (S := S) (X := S.coneDemands eta n') y) :=
    (Z.admissible_iff hnn' x).2 hx
  exact hL y hy

def DenseSome {q r : ℕ} (colour : S.LevelTuple → Fin (q + 1))
    (eta : S.forest.Tuple r) (c : Fin (q + 1)) (n : ℕ) : Prop :=
  ∃ H, n < H ∧ S.DenseAt colour eta c n H

theorem denseSome_down {q r n n' : ℕ}
    (colour : S.LevelTuple → Fin (q + 1))
    (eta : S.forest.Tuple r) (c : Fin (q + 1))
    (hn : n ≤ n') (h : S.DenseSome colour eta c n') :
    S.DenseSome colour eta c n := by
  obtain ⟨H, hH, hL⟩ := h
  exact ⟨H, hn.trans_lt hH, S.denseAt_down colour eta c hn hH.le hL⟩

theorem failure_persists {q r n n' : ℕ}
    (colour : S.LevelTuple → Fin (q + 1))
    (eta : S.forest.Tuple r) (c : Fin (q + 1))
    (hn : n ≤ n') (h : ¬ S.DenseSome colour eta c n) :
    ¬ S.DenseSome colour eta c n' :=
  fun h' => h (S.denseSome_down colour eta c hn h')

theorem denseMatrixProperty_iff : S.DenseMatrixProperty ↔
    ∀ q : ℕ, ∀ colour : S.LevelTuple → Fin (q + 1),
      ∃ (r : ℕ) (eta : S.forest.Tuple r) (c : Fin (q + 1)),
        S.Admissible eta ∧ ∀ n, r ≤ n → S.DenseSome colour eta c n := by
  constructor
  · intro h q colour
    obtain ⟨r, eta, c, he, hd⟩ := h q colour
    refine ⟨r, eta, c, he, ?_⟩
    intro n hn
    obtain ⟨H, hH, L, hL⟩ := hd n (n + 1) hn (Nat.lt_succ_self n)
    exact ⟨H, (Nat.lt_succ_self n).trans_le hH, L, hL⟩
  · intro h q colour
    obtain ⟨r, eta, c, he, hd⟩ := h q colour
    refine ⟨r, eta, c, he, ?_⟩
    intro n B hn hB
    obtain ⟨H, hH, hL⟩ := hd B (hn.trans hB.le)
    obtain ⟨L, hc⟩ := S.denseAt_down colour eta c hB.le hH.le hL
    exact ⟨H, hH.le, L, hc⟩

end System
end AxiomatizedMilliken
