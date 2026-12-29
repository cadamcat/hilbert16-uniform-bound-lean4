import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.SolvePoint
/-! # The two roots of a replayed solve on the frozen balls

On the frozen balls about erased anchors, the lifted root and the center
root read through the selection are close in `C^order` to the accuracy of
the slot comparisons. The hypotheses are: the center equations vanish at the
selected anchors; the lifted and the selected center fields are compared to
that accuracy on the frozen balls about the anchors; the selected center
fields grow there with no loss through one more order; the accuracy exceeds
the power of the balls; and the anchors' solved blocks converge to the
roots of both solves.

The center root stays within a fixed multiple of the source distance of
the anchor's solved block, because the center equations vanish there. So
its graph point lies in the frozen ball about the anchor, and the lifted
root is within the corrected field difference of it. Then the pointwise
comparison of the two roots applies.
Source: `04-calculus.tex:675–687,943–953`, `05-elimination.tex:319–332,528–556`. -/

noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots

/-- Components have smaller jets. -/
theorem norm_iteratedFDeriv_apply_le {N s : ℕ} {f : Space N → Space s} {x : Space N} {j : ℕ}
    (hf : ContDiffAt ℝ j f x) (l : Fin s) :
    ‖iteratedFDeriv ℝ j (fun y => f y l) x‖ ≤ ‖iteratedFDeriv ℝ j f x‖ := by
  let L : Space s →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin s => ℝ) l
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
    rw [one_mul]
    exact norm_le_pi_norm z l
  have h := L.norm_iteratedFDeriv_comp_left hf le_rfl
  calc ‖iteratedFDeriv ℝ j (fun y => f y l) x‖ = ‖iteratedFDeriv ℝ j (L ∘ f) x‖ := rfl
    _ ≤ ‖L‖ * ‖iteratedFDeriv ℝ j f x‖ := h
    _ ≤ 1 * ‖iteratedFDeriv ℝ j f x‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = _ := one_mul _

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}
  {TW : Type} {MW NW KW dW : ℕ} {GW : FlagSignature MW KW} {bW : Space NW}
  {uW : Space q} {YW : Fin (dW + 1) → RealPacketField TW GW (NW + q) (Fin.append bW uW)}
  {idxW : Fin q → Fin (dW + 1)} {readyW : Stage.SolverReady YW} {regW : Stage.Regular YW idxW}

end Hilbert16.CleanRoom
