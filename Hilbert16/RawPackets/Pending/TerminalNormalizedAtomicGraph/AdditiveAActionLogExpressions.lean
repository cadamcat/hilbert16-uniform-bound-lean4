import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ActionLogTriangular
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Finite equations for the actual logarithmic action graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.MatchingSystems

def terminalExpCoordinateExpression {D : ℕ} (j : Fin D) : CallFreeTerminalExpression D :=
  .affineExponential 0 (Pi.single j 1)

theorem terminalExpCoordinateExpression_eval {D : ℕ} (j : Fin D) (z : Space D) :
    (terminalExpCoordinateExpression j).eval z = Real.exp (z j) := by
  simp [terminalExpCoordinateExpression, TerminalExpression.eval, Pi.single_apply]

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAActionLogOldExpression (e : CallFreeTerminalExpression a) : CallFreeTerminalExpression (a + 3) :=
  liftCallFreeTerminal _ (Fin.castAddEmb 3) e

theorem additiveAActionLogOldExpression_eval (e : CallFreeTerminalExpression a) (z : Space (a + 3)) :
    (additiveAActionLogOldExpression e).eval z = e.eval (Hilbert16.Graphs.firstBlockCLM a 3 z) :=
  liftCallFreeTerminal_eval _ _ _ _

def additiveAActionLogExpressions (A : ℝ) : Fin 3 → CallFreeTerminalExpression (a + 3) :=
  let q := additiveAActionLogOldExpression (additiveAActionInnerExpression C)
  let Q := additiveAActionLogOldExpression (additiveAActionOuterExpression C)
  let γ := TerminalExpression.mul (additiveAActionLogOldExpression (additiveAActionDeltaExpression C)) q
  let logdiff := fun j : Fin 3 => TerminalExpression.add (.coordinate (j.natAdd a))
    (.mul (.constant (-1)) (.coordinate ((0 : Fin 3).natAdd a)))
  ![.add (terminalExpCoordinateExpression ((0 : Fin 3).natAdd a)) (.mul (.constant (-1)) q),
    .add (.add (terminalExpCoordinateExpression ((1 : Fin 3).natAdd a)) (.mul γ (logdiff 1))) (.mul (.constant (-1)) Q),
    .add (.add (terminalExpCoordinateExpression ((2 : Fin 3).natAdd a)) (.mul γ (logdiff 2))) (.mul (.constant (-A⁻¹)) Q)]

def additiveAActionLogEquation (A : ℝ) (z : Space (a + 3)) : Space 3 :=
  let x := Hilbert16.Graphs.firstBlockCLM a 3 z
  actionLogEquation (C.layout x).1 ((C.layout x).2.2.1 * (C.layout x).1)
    (C.layout x).2.1 ((C.layout x).2.1 / A) (Hilbert16.Graphs.lastBlockCLM a 3 z)

theorem additiveAActionLogExpressions_eval (A : ℝ) (z : Space (a + 3)) (j : Fin 3) :
    (additiveAActionLogExpressions C A j).eval z = additiveAActionLogEquation C A z j := by
  fin_cases j <;>
    simp [additiveAActionLogExpressions, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, TerminalExpression.eval, terminalExpCoordinateExpression_eval,
      additiveAActionLogOldExpression_eval, additiveAActionInnerExpression_eval,
      additiveAActionOuterExpression_eval, additiveAActionDeltaExpression_eval,
      additiveAActionLogEquation, actionLogEquation, Hilbert16.Graphs.lastBlockCLM,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply] <;> ring

theorem additiveAActionLogExpressions_regular (A : ℝ) (z : Space (a + 3)) (j : Fin 3) :
    (additiveAActionLogExpressions C A j).RegularAt z := by
  have hreg (e : CallFreeTerminalExpression a) (he : ∀ x, e.RegularAt x) :
      (additiveAActionLogOldExpression e).RegularAt z :=
    (liftCallFreeTerminal_regular _ _ _ _).mpr (he _)
  have hq := hreg (additiveAActionInnerExpression C) (terminalLinearExpression_regular _)
  have hQ := hreg (additiveAActionOuterExpression C) (terminalLinearExpression_regular _)
  have hδ := hreg (additiveAActionDeltaExpression C) (terminalLinearExpression_regular _)
  fin_cases j <;> simp [additiveAActionLogExpressions, TerminalExpression.RegularAt,
    terminalExpCoordinateExpression, hq, hQ, hδ]

theorem additiveAActionLogEquation_analytic (A : ℝ) :
    AnalyticOnNhd ℝ (additiveAActionLogEquation C A) Set.univ := by
  intro z hz
  apply AnalyticAt.pi
  intro j
  have hfun : (fun z => additiveAActionLogEquation C A z j) = (additiveAActionLogExpressions C A j).eval :=
    funext fun z => (additiveAActionLogExpressions_eval C A z j).symm
  rw [hfun]
  exact TerminalExpression.analyticAt_eval _ (additiveAActionLogExpressions_regular C A z j)

end Hilbert16.RawPackets
