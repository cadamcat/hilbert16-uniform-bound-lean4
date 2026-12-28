import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.EquationAppend
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RootRoom
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchGraph
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
import Hilbert16.ImplicitRoots.ImplicitBounds
import Hilbert16.LocalElimination.TestLaws
/-! # The implicit graphs of a replayed solve

The branch of a solve is an implicit graph of its slot fields along the
graph insertion. The center solve read through the selection is an
implicit graph on the lifted source with the same linear parts as the
lifted solve. So the pointwise comparison of implicit graphs applies to
the two roots at every lifted source point.
Source: `04-calculus.tex:675–687,943–953`, `05-elimination.tex:319–332,528–556`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.ImplicitRoots

section Solution

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}
  {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y indices}

/-- The fields of the solved equations. -/
def solveFields (Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u))
    (indices : Fin q → Fin (d + 1)) (ready : Stage.SolverReady Y) (reg : Stage.Regular Y indices)
    (z : Space ((n + q) + k)) : Space q :=
  fun l => ((Stage.system Y indices ready reg).field l).value z

theorem solveFields_contDiffOn (order : ℕ) :
    ContDiffOn ℝ order (solveFields Y indices ready reg) (Y 0).core.realDomain := by
  refine contDiffOn_pi.2 fun l => ?_
  intro z hz
  have hz' : z ∈ (Y (indices l)).core.realDomain := (ready.2.2.2 (indices l)).symm.subset hz
  exact (((Stage.system Y indices ready reg).field l).analytic z hz').contDiffAt.contDiffWithinAt

/-- On the room of the chart, the fields of the solved equations are the
slots they read. -/
theorem solveFields_eq {z : Space ((n + q) + k)} (hz : z ∈ (Y 0).core.realDomain) (l : Fin q) :
    solveFields Y indices ready reg z l = (Y (indices l)).value z :=
  Stage.equation_value Y indices ready reg l z hz

/-- The branch of a solve as an implicit graph of its slot fields. -/
def solutionGraph (J : Stage.Solution Y indices ready reg) (order : ℕ) (ho : 1 ≤ order) :
    ImplicitGraph (Space (n + k)) (Space q) (Space ((n + q) + k)) :=
  branchGraph J.2.1 (graphSource n k q) (graphUnknown n k q) (solveFields Y indices ready reg)
    (Y 0).core.realDomain (Y 0).core.realDomain_open order ho (solveFields_contDiffOn order)
    (fun y x => by
      rw [J.1.actual_equation]
      funext l
      rw [RealSquarePacketSystem.equation_append, graphSource_add]
      rfl)
    (fun y hy => by
      rw [graphSource_add]
      exact J.1.context_room y hy _ (J.1.root_room J.2.1 hy))

end Solution

section Replay

variable {TU : Type} {MU NU KU dU q : ℕ} {GU : FlagSignature MU KU} {bU : Space NU}
  {u : Space q} {YU : Fin (dU + 1) → RealPacketField TU GU (NU + q) (Fin.append bU u)}
  {idx : Fin q → Fin (dU + 1)} {readyU : Stage.SolverReady YU} {regU : Stage.Regular YU idx}

/-- The center solve read through the selection, as an implicit graph on
the lifted source with the linear parts of the lifted solve. -/
def selectGraph (J : Stage.Solution YU idx readyU regU) (order : ℕ) (ho : 1 ≤ order)
    {NW KW : ℕ} (σ : Fin NU → Fin NW) (τF : Fin KU → Fin KW) :
    ImplicitGraph (Space (NW + KW)) (Space q) (Space ((NW + q) + KW)) :=
  pullGraph (solutionGraph J order ho) ho (select σ τF) (select (passiveSigma σ q) τF)
    (graphSource NW KW q) (graphUnknown NW KW q) (select_graphSource σ τF)
    (select_graphUnknown σ τF)

end Replay

#print axioms solveFields_contDiffOn
#print axioms solutionGraph
#print axioms selectGraph

end Hilbert16.CleanRoom
