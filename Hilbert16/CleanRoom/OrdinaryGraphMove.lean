import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.BranchGraph
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.PowerMove
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.SolveGraphs
import Hilbert16.CleanRoom.SolveRootSlices
import Hilbert16.CleanRoom.SolveRootsAt
import Hilbert16.CleanRoom.SolveStage
import Hilbert16.CleanRoom.SolvedPrefix
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.TrackedRegime
/-! # The ordinary displacement from a trial point to the old graph

Project the new solved input before reading the old equations.
The projected unknown tends to their regular root. The corrected
residual in the old equation then bounds the distance to the
actual old graph at the same independent coordinates.
Source: `04-calculus.tex:675–687,943–953`,
`05-elimination.tex:319–332,475–493,528–573`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage.Solution

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots

variable {T : Type} {m n k q d accuracy : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField T F (n + q) (Fin.append b u)}
  {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
  (J : Stage.Solution Y idx ready reg)

theorem trial_distance {x : Space ((n + q) + k)}
    (inside : x ∈ (Y 0).core.realDomain)
    (source : eraseGraphState x ∈ (J.scalar 0).core.realDomain)
    (small : graphState x ∈ closedBall J.1.problem.root J.1.problem.radius) :
    dist (J.input (eraseGraphState x)) x ≤
      ‖graphUnknown n k q‖ * (2 * ‖J.1.problem.linearization.symm.toContinuousLinearMap‖ *
        ‖(fun j => (Y (idx j)).value x : Space q)‖) := by
  let y := eraseGraphState x
  have residual := branch_dist_le_residual J.2.1 (J.source_of_scalar source) small
  have eq : J.1.problem.equation (Fin.append y (graphState x)) =
      (fun j => (Y (idx j)).value x : Space q) := by
    rw [solution_equation_append, show realOrdinaryGraphInput y (graphState x) = x
      from graphInput_erase x]
    exact funext (solveFields_eq inside)
  rw [eq] at residual
  have root := residual.trans (mul_le_mul_of_nonneg_left
    (J.1.problem.linearization.symm.toContinuousLinearMap.le_opNorm _) zero_le_two)
  have bound := graphInput_sub_norm_le y y (graphState x) (J.2.1.value y)
  rw [show realOrdinaryGraphInput y (graphState x) = x from graphInput_erase x,
    sub_self, norm_zero, mul_zero, zero_add] at bound
  rw [dist_comm, dist_eq_norm]
  exact bound.trans (mul_le_mul_of_nonneg_left (root.trans_eq (mul_assoc _ _ _).symm)
    (norm_nonneg _))

theorem ordinary_graph_move {w : ℕ → ℝ} {a : ℕ → Space ((n + q) + k)}
    {s : ℕ → ℕ} {x : ℕ → Space ((n + q) + k)}
    (lim : Tendsto w atTop (𝓝 0)) (pos : ∀ᶠ i in atTop, 0 < w i)
    (track : Tracks a (Fin.append b u) x s)
    (inside : ∀ᶠ i in atTop, x i ∈ (Y 0).core.realDomain)
    (source : ∀ᶠ i in atTop, eraseGraphState (x i) ∈ (J.scalar 0).core.realDomain)
    {K : ℝ} (residual : ∀ᶠ i in atTop, ‖(fun j => (Y (idx j)).value (x i) : Space q)‖ ≤
      K * w i ^ (accuracy + 1)) :
    PowerMove x (J.input ∘ eraseGraphState ∘ x) w accuracy := by
  have limit := graphState_tendsto track.2.1
  rw [← J.1.root_eq] at limit
  have small := limit.eventually (closedBall_mem_nhds _ J.1.problem.radius_positive)
  let L := ‖graphUnknown n k q‖ * (2 * ‖J.1.problem.linearization.symm.toContinuousLinearMap‖)
  refine PowerMove.of_power (Nat.lt_succ_self _) lim pos (K := L * K) ?_
  filter_upwards [inside, source, small, residual] with i hi hs ht hr
  have d := J.trial_distance hi hs ht
  rw [← mul_assoc] at d
  exact d.trans ((mul_le_mul_of_nonneg_left hr (show 0 ≤ L by unfold L; positivity)).trans_eq
    (mul_assoc L K _).symm)

#print axioms trial_distance
#print axioms ordinary_graph_move

end Hilbert16.CleanRoom.Stage.Solution
