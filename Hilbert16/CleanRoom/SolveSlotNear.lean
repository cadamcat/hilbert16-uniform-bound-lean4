import Hilbert16.CleanRoom.SolveRootSlices
import Hilbert16.CleanRoom.RegionFamilyD
/-! # Slots of a replayed solve through the two graph maps

A slot of the solved stage is a slot of the stage before, read along the
graph of the root. If a lifted slot and the selected center slot are
compared on the frozen balls about the anchors, and the center slot grows
there with no loss, then the lifted slot along the lifted graph and the
center slot along the center graph are compared on the frozen balls about
the erased anchors, to the same order and accuracy. The difference splits
in two: the two slots along the lifted graph, which is the comparison read
through a map with bounded jets; and the center slot along the two graphs,
which are close because the roots are.
Source: `04-calculus.tex:943–953`, `05-elimination.tex:319–332,528–556`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots

/-- The positive jets of a continuous linear map are bounded by its norm. -/
theorem norm_iteratedFDeriv_clm_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) (x : E) {j : ℕ} (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j L x‖ ≤ ‖L‖ := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [← norm_iteratedFDeriv_fderiv]
  have e : fderiv ℝ (L : E → F) = fun _ => L := funext fun y => L.fderiv
  rw [e]
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0
    exact norm_iteratedFDeriv_zero.le
  · rw [iteratedFDeriv_const_of_ne hpos.ne', Pi.zero_apply, norm_zero]
    exact norm_nonneg _

section Graph

variable {n k q : ℕ}

theorem graph_map_contDiffAt {β : Space (n + k) → Space q} {y : Space (n + k)}
    {N : WithTop ℕ∞} (hβ : ContDiffAt ℝ N β y) :
    ContDiffAt ℝ N (fun y => realOrdinaryGraphInput y (β y)) y := by
  have e : (fun y => realOrdinaryGraphInput y (β y)) =
      fun y => graphSource n k q y + graphUnknown n k q (β y) :=
    funext fun y => (graphSource_add y (β y)).symm
  rw [e]
  exact (graphSource n k q).contDiff.contDiffAt.add
    ((graphUnknown n k q).contDiff.contDiffAt.comp y hβ)

/-- The positive jets of a coordinate of a graph map. -/
theorem graph_map_jets {β : Space (n + k) → Space q} {y : Space (n + k)} {j : ℕ}
    (hβ : ContDiffAt ℝ j β y) (hj : 1 ≤ j) (l : Fin ((n + q) + k)) :
    ‖iteratedFDeriv ℝ j (fun y => realOrdinaryGraphInput y (β y) l) y‖ ≤
      ‖graphSource n k q‖ + ‖graphUnknown n k q‖ * ‖iteratedFDeriv ℝ j β y‖ := by
  have e : (fun y => realOrdinaryGraphInput y (β y)) =
      fun y => graphSource n k q y + graphUnknown n k q (β y) :=
    funext fun y => (graphSource_add y (β y)).symm
  have c1 : ContDiffAt ℝ j (graphSource n k q) y := (graphSource n k q).contDiff.contDiffAt
  have c2 : ContDiffAt ℝ j (fun y => graphUnknown n k q (β y)) y :=
    (graphUnknown n k q).contDiff.contDiffAt.comp y hβ
  refine (norm_iteratedFDeriv_apply_le (graph_map_contDiffAt hβ) l).trans ?_
  rw [e]
  have e2 : iteratedFDeriv ℝ j (fun y => graphSource n k q y + graphUnknown n k q (β y)) y =
      iteratedFDeriv ℝ j (graphSource n k q) y +
        iteratedFDeriv ℝ j (fun y => graphUnknown n k q (β y)) y :=
    iteratedFDeriv_add_apply c1 c2
  rw [e2]
  refine (norm_add_le _ _).trans (add_le_add (norm_iteratedFDeriv_clm_le _ _ hj) ?_)
  exact (graphUnknown n k q).norm_iteratedFDeriv_comp_left hβ le_rfl

/-- The jets of the difference of a coordinate of two graph maps. -/
theorem graph_maps_sub_jets {β β' : Space (n + k) → Space q} {y : Space (n + k)} {j : ℕ}
    (hβ : ContDiffAt ℝ j (fun y => β y - β' y) y) (l : Fin ((n + q) + k)) :
    ‖iteratedFDeriv ℝ j
      (fun y => realOrdinaryGraphInput y (β y) l - realOrdinaryGraphInput y (β' y) l) y‖ ≤
      ‖graphUnknown n k q‖ * ‖iteratedFDeriv ℝ j (fun y => β y - β' y) y‖ := by
  have e : (fun y => realOrdinaryGraphInput y (β y) l - realOrdinaryGraphInput y (β' y) l) =
      fun y => graphUnknown n k q (β y - β' y) l := by
    funext y
    rw [← graphSource_add y (β y), ← graphSource_add y (β' y), map_sub]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [e]
  have hc : ContDiffAt ℝ j (fun y => graphUnknown n k q (β y - β' y)) y :=
    (graphUnknown n k q).contDiff.contDiffAt.comp y hβ
  exact (norm_iteratedFDeriv_apply_le hc l).trans
    ((graphUnknown n k q).norm_iteratedFDeriv_comp_left hβ le_rfl)

end Graph

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {uW : Space q} {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW uW)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}

end Hilbert16.CleanRoom
