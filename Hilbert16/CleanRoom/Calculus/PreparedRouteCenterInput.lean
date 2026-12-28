import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketOrdinaryInput
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealSquarePacketSystem
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Calculus.BranchLimit
import Hilbert16.CleanRoom.Calculus.PreparedRouteExactEquations
import Hilbert16.CleanRoom.Calculus.PreparedRouteGraphMap
import Hilbert16.CleanRoom.Calculus.PreparedRouteRawLibrary
import Hilbert16.CleanRoom.Calculus.PreparedRouteRegularStep
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.SolveAnchor
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The physical anchors and their selected prepared graph inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.PreparedRegularStep

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.Stage
open scoped Topology

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {B : PacketRegimeWitness (Y 0).core} {later : LaterWordsFamily}
  {idx : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y idx}
  (step : PreparedRegularStep (@later m n k b) (Stage.system Y idx ready reg) Y B)

def centerInput (a : ℕ) : Space ((n + q) + k) :=
  (step.scalarMap 0).map (step.regime.point a)

theorem centerInput_free (a : ℕ) (j : Fin k) :
    step.centerInput a (Fin.natAdd (n + q) j) = B.point (step.clock a) (Fin.natAdd (n + q) j) := by
  change realOrdinaryGraphInput (step.regime.point a) (step.branch.value (step.regime.point a))
      (Fin.natAdd (n + q) j) = _
  rw [step.regime_point]
  simp only [realOrdinaryGraphInput, eraseGraphState, packetFreeInput, Fin.append_right]

theorem centerInput_retained (a : ℕ) (j : Fin n) :
    step.centerInput a (Fin.castAdd k (Fin.castAdd q j)) =
      B.point (step.clock a) (Fin.castAdd k (Fin.castAdd q j)) := by
  change realOrdinaryGraphInput (step.regime.point a) (step.branch.value (step.regime.point a))
      (Fin.castAdd k (Fin.castAdd q j)) = _
  rw [step.regime_point]
  simp only [realOrdinaryGraphInput, eraseGraphState, packetOrdinaryInput, Fin.append_left]

/-- The gap to the selected center tends to zero when the equation
residual at the physical anchors tends to zero.
Source: `04-calculus.tex:675–687,943–953`; `05-elimination.tex:737–748`. -/
theorem centerInput_sub_tends
    (zeroLimit : ∀ i, Tendsto (fun a => (Y (idx i)).value (B.point a)) atTop (𝓝 0)) :
    Tendsto (fun a => B.point (step.clock a) - step.centerInput a) atTop (𝓝 0) := by
  let R := step.room.problem
  let y (a : ℕ) := B.point (step.clock a)
  let x (a : ℕ) := step.regime.point a
  let z (a : ℕ) := graphState (y a)
  have old : Tendsto z atTop (𝓝 u) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have coord := tendsto_pi_nhds.mp B.ordinary_converges (Fin.natAdd n i)
    rw [Fin.append_right] at coord
    refine (coord.comp step.strict.tendsto_atTop).congr ?_
    intro a
    rfl
  have residual (a : ℕ) : R.equation (Fin.append (x a) (z a)) =
      fun i => (Y (idx i)).value (y a) := by
    change step.room.problem.equation (Fin.append (step.regime.point a) (graphState (y a))) = _
    rw [step.regime_point, step.room.actual_equation]
    funext i
    rw [RealSquarePacketSystem.equation_append, Stage.graphInput_erase,
      Stage.equation_value Y idx ready reg i _ (B.admissible (step.clock a))]
  have converges : Tendsto (fun a => R.equation (Fin.append (x a) (z a))) atTop (𝓝 0) := by
    simp only [residual]
    exact tendsto_pi_nhds.mpr fun i => (zeroLimit i).comp step.strict.tendsto_atTop
  have near : ∀ᶠ a in atTop, z a ∈ closedBall R.root R.radius := by
    change ∀ᶠ a in atTop, z a ∈ closedBall step.room.problem.root step.room.problem.radius
    rw [step.room.root_eq]
    exact old.eventually (closedBall_mem_nhds _ R.radius_positive)
  have gap : Tendsto (fun a => z a - step.branch.value (x a)) atTop (𝓝 0) := by
    have correction := (R.linearization.symm.continuous.tendsto 0).comp converges
    rw [map_zero] at correction
    have bound := correction.norm.const_mul 2
    rw [norm_zero, mul_zero] at bound
    refine squeeze_zero_norm' ?_ bound
    filter_upwards [near] with a ha
    have admitted := (step.pulled 0).room (step.regime.admissible a)
    exact realBranch_dist_le_residual step.branch (step.graph.source_room _ admitted.1 admitted.2) ha
  apply tendsto_pi_nhds.mpr
  intro i
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.addCases with
    | left j =>
      simp only [Pi.sub_apply, step.centerInput_retained, sub_self, Pi.zero_apply]
      exact tendsto_const_nhds
    | right j =>
      simpa only [z, y, x, graphState, centerInput, PreparedRegularStep.scalarMap,
        Stage.PulledSlot.realPacketMap, realOrdinaryGraphInput, Fin.append_left, Fin.append_right,
        Pi.sub_apply, Pi.zero_apply] using tendsto_pi_nhds.mp gap j
  | right j =>
    simp only [Pi.sub_apply, step.centerInput_free, sub_self, Pi.zero_apply]
    exact tendsto_const_nhds

#print axioms centerInput_free
#print axioms centerInput_retained
#print axioms centerInput_sub_tends

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft.PreparedRegularStep
