import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchGraph
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.SolveFrozen
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.SolveRootsAt
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The center root near a zero of the center equations

If the center equations vanish at a graph point over a lifted source
point, the center root read through the selection stays within a fixed
multiple of the distance from that point, as long as the center fields at
the same solved block have bounded first derivatives in the source. This
needs no bound at the roots themselves, so it places the center graph
points in the lifted regions before any root bound is known.
Source: `04-calculus.tex:675–687`, `05-elimination.tex:319–332,528–556`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}

/-- The center root read through the selection is near a zero of the
center equations over a nearby lifted source point. -/
theorem center_root_near_zero (JU : Stage.Solution YU idx readyU regU) {NW KW : ℕ}
    (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW) {z α : Space (NW + KW)} {v : Space q}
    (hz : select σ τF z ∈ JU.1.problem.sourceDomain)
    (hv : v ∈ closedBall JU.1.problem.root JU.1.problem.radius)
    (zero : solveFields YU idx readyU regU
      (select (passiveSigma σ q) τF (realOrdinaryGraphInput α v)) = 0)
    {S : Set (Space (NW + KW))} (hS : Convex ℝ S) (hαS : α ∈ S) (hzS : z ∈ S) {M : ℝ}
    (diff : ∀ y ∈ S, DifferentiableAt ℝ
      (fun y => solveFields YU idx readyU regU
        (select (passiveSigma σ q) τF (realOrdinaryGraphInput y v))) y)
    (bound : ∀ y ∈ S, ‖fderiv ℝ
      (fun y => solveFields YU idx readyU regU
        (select (passiveSigma σ q) τF (realOrdinaryGraphInput y v))) y‖ ≤ M) :
    ‖v - JU.2.1.value (select σ τF z)‖ ≤
      2 * ‖JU.1.problem.linearization.symm.toContinuousLinearMap‖ * (M * ‖z - α‖) := by
  have res := branch_dist_le_residual JU.2.1 hz hv
  rw [solution_equation_append, ← select_graphInput] at res
  refine res.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  refine (JU.1.problem.linearization.symm.toContinuousLinearMap.le_opNorm _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have mvt := hS.norm_image_sub_le_of_norm_fderiv_le diff bound hαS hzS
  simp only [zero, sub_zero] at mvt
  exact mvt

#print axioms center_root_near_zero

end Hilbert16.CleanRoom
