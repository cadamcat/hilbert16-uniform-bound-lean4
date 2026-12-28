import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealOrdinaryBranch
import Hilbert16.Blueprint.FlagCalculus.RealImplicit.RealRegularImplicitProblem
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Equation
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.RealOrdinaryGraphInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BranchCenter
import Hilbert16.CleanRoom.FormulaSelect
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.GraphInsert
import Hilbert16.CleanRoom.ReplayPassive
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SolveRootNear
import Hilbert16.CleanRoom.SolveTrack
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # The solved equations read with frozen free inputs

A solve of the center chart is replayed by the solve of the lifted chart
on the image slots. Read with the frozen free inputs of a lifted anchor,
the lifted equations are the lifted slots along the frozen graph map, and
the center equations, read through the selection, are the center slots
along the selected frozen graph map. The selection extends by the identity
on the solved block.
Source: `04-calculus.tex:675–687`, `05-elimination.tex:319–332,475–571`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The extended selection reads a graph input as the graph input of the
selected source point. -/
theorem select_graphInput {n n' k k' q : ℕ} (σ : Fin n → Fin n') (τ : Fin k → Fin k')
    (y : Space (n' + k')) (v : Space q) :
    select (passiveSigma σ q) τ (realOrdinaryGraphInput y v) =
      realOrdinaryGraphInput (select σ τ y) v :=
  select_passiveInsert σ τ y v

/-- The selected frozen graph reading is the graph reading along the
selected frozen map. -/
theorem select_frozenGraph {nW kW q k₁ n kU : ℕ} (σ : Fin n → Fin nW) (τF : Fin kU → Fin kW)
    (freeW : Fin k₁ → Fin kW) (c : Space (nW + kW)) (z : Space ((nW + kW) + q)) :
    select (passiveSigma σ q) τF (frozenGraph freeW z + graphInsert nW kW q (Fin.append c 0)) =
      graphInsert n kU q (sourceAlong ((select σ τF).comp (freezeLin (n := nW) freeW)) z +
        Fin.append (select σ τF c) 0) := by
  have hz : z = Fin.append (fun j => z (Fin.castAdd q j)) (fun j => z (Fin.natAdd (nW + kW) j)) :=
    Fin.append_castAdd_natAdd.symm
  rw [frozenGraph, ContinuousLinearMap.comp_apply, ← map_add]
  conv_lhs => rw [hz]
  conv_rhs => rw [hz]
  rw [along_append, along_append, graphInsert_append, graphInsert_append, select_graphInput,
    ContinuousLinearMap.comp_apply, map_add]

/-- The equation of a solve, read along an affine map of the source, is
the vector of its slot fields along the graph insertion. -/
theorem alongField_solution {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n}
    {u : Space q} {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
    {indices : Fin q → Fin (d + 1)} {ready : Stage.SolverReady Y} {reg : Stage.Regular Y indices}
    (J : Stage.Solution Y indices ready reg) {p : ℕ} (Φ : Space p →L[ℝ] Space (n + k))
    (c : Space (n + k)) (z : Space (p + q)) :
    alongField J.1.problem.equation Φ c z =
      fun l => ((Stage.system Y indices ready reg).field l).value
        (graphInsert n k q (sourceAlong Φ z + Fin.append c 0)) := by
  rw [alongField, J.1.actual_equation]
  funext l
  simp only [RealSquarePacketSystem.equation, graphInsert_apply]
  rfl

#print axioms select_graphInput
#print axioms select_frozenGraph
#print axioms alongField_solution

end Hilbert16.CleanRoom
