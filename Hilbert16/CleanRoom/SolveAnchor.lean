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
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.TestedSheets
import Hilbert16.CleanRoom.Graph
import Hilbert16.CleanRoom.Square
import Hilbert16.CleanRoom.Store
/-! # Zeros of a solved system lie on its graph

The graph input at the erased point of a zero of the equations whose
solved coordinates lie in the unknown ball is the zero itself, by the
uniqueness of the real ordinary branch.
Source: `04-calculus.tex:675–687`, `05-elimination.tex:256–262,319–332`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Stage

open Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k q d : ℕ} {F : FlagSignature m k} {b : Space n} {u : Space q}

/-- The solved ordinary coordinates of a point. -/
def graphState (z : Space ((n + q) + k)) : Space q := fun j => z (Fin.castAdd k (Fin.natAdd n j))

theorem graphInput_erase (z : Space ((n + q) + k)) :
    realOrdinaryGraphInput (eraseGraphState z) (graphState z) = z := by
  funext i
  induction i using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left l =>
      simp only [realOrdinaryGraphInput, eraseGraphState, packetOrdinaryInput, Fin.append_left]
    | right l =>
      simp only [realOrdinaryGraphInput, graphState, Fin.append_left, Fin.append_right]
  | right j =>
    simp only [realOrdinaryGraphInput, eraseGraphState, packetFreeInput, Fin.append_right]

namespace Solution

variable {Y : Fin (d + 1) → RealPacketField Tag F (n + q) (Fin.append b u)}
  {indices : Fin q → Fin (d + 1)} {ready : SolverReady Y} {reg : Regular Y indices}
  (J : Solution Y indices ready reg)

/-- A zero of the equations near the root lies on the solved graph. -/
theorem input_of_zero {z : Space ((n + q) + k)}
    (source : eraseGraphState z ∈ J.1.problem.sourceDomain)
    (near : graphState z ∈ closedBall u J.1.problem.radius)
    (room : z ∈ (Y 0).core.realDomain)
    (zero : ∀ i, (Y (indices i)).value z = 0) :
    J.input (eraseGraphState z) = z := by
  have eq : J.1.problem.equation (Fin.append (eraseGraphState z) (graphState z)) = 0 := by
    rw [J.1.actual_equation]
    funext i
    rw [RealSquarePacketSystem.equation_append, graphInput_erase,
      equation_value Y indices ready reg i z room]
    exact zero i
  have nearRoot : graphState z ∈ closedBall J.1.problem.root J.1.problem.radius := by
    rw [J.1.root_eq]
    exact near
  have same := J.2.1.unique _ source _ nearRoot eq
  show realOrdinaryGraphInput (eraseGraphState z) (J.2.1.value (eraseGraphState z)) = z
  rw [← same, graphInput_erase]

end Solution

#print axioms graphInput_erase
#print axioms Solution.input_of_zero

end Hilbert16.CleanRoom.Stage
