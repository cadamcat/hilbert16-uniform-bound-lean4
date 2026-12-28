import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockBranch
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.ClockJacobian
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CutClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Finite expressions for the independent cut and log equations

Both cut times have polynomial ties. Every exponential has fixed affine
coefficients in the independent log coordinates, including off the graph.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.MatchingSystems

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def largeInnerClockOldExpression (L : Space a →L[ℝ] ℝ) : CallFreeTerminalExpression (a + 8) :=
  terminalLinearExpression (L.comp (firstBlockCLM a 8))

theorem largeInnerClockOldExpression_eval (L : Space a →L[ℝ] ℝ) (z : Space (a + 8)) :
    (largeInnerClockOldExpression L).eval z = L (firstBlockCLM a 8 z) :=
  terminalLinearExpression_eval _ _

def largeInnerClockExpExpression (j : Fin 8) : CallFreeTerminalExpression (a + 8) :=
  linearExponential 0 (ContinuousLinearMap.proj (j.natAdd a))

theorem largeInnerClockExpExpression_eval (j : Fin 8) (z : Space (a + 8)) :
    (largeInnerClockExpExpression j).eval z = Real.exp (z (j.natAdd a)) := by
  rw [largeInnerClockExpExpression, linearExponential_eval]
  simp

def largeInnerClockExpressions (c T : ℝ) : Fin 8 → CallFreeTerminalExpression (a + 8) :=
  let q := largeInnerClockOldExpression (innerMap C)
  let Q := largeInnerClockOldExpression (outerMap C)
  let γ := TerminalExpression.mul (largeInnerClockOldExpression (deltaMap C)) q
  let cutLeft := TerminalExpression.add (.mul (.constant (c - 1)) q)
    (.mul (.constant (Real.log c)) γ)
  let cutRight := TerminalExpression.add (.mul (.constant c⁻¹) Q)
    (.add (.mul (.constant (Real.log c)) γ) (.mul (.constant (-1)) q))
  let Y := fun j : Fin 8 => TerminalExpression.coordinate (j.natAdd a)
  let difference := fun j : Fin 8 => TerminalExpression.add (Y j) (.mul (.constant (-1)) (Y 2))
  let sub := fun f g : CallFreeTerminalExpression (a + 8) =>
    TerminalExpression.add f (.mul (.constant (-1)) g)
  let residual := fun (j : Fin 8) (v : CallFreeTerminalExpression (a + 8)) =>
    sub (.add (largeInnerClockExpExpression j) (.mul γ (difference j))) v
  ![sub (Y 0) cutLeft, sub (Y 1) cutRight,
    sub (largeInnerClockExpExpression 2) q, sub (largeInnerClockExpExpression 3) Q,
    residual 4 (.add q (.constant T)), residual 5 (.add q (Y 1)),
    residual 6 (.add Q (.constant (-T))), residual 7 Q]

def largeInnerClockFullEquation (c T : ℝ) (z : Space (a + 8)) : Space 8 :=
  let x := firstBlockCLM a 8 z
  largeInnerClockEquation (C.layout x).1 (C.layout x).2.1
    ((C.layout x).2.2.1 * (C.layout x).1) T (largeInnerClockCuts C c x) (lastBlockCLM a 8 z)

theorem largeInnerClockExpressions_eval (c T : ℝ) (z : Space (a + 8)) (j : Fin 8) :
    (largeInnerClockExpressions C c T j).eval z = largeInnerClockFullEquation C c T z j := by
  fin_cases j <;>
    simp [largeInnerClockExpressions, TerminalExpression.eval, largeInnerClockOldExpression_eval,
      largeInnerClockExpExpression_eval, largeInnerClockFullEquation, largeInnerClockEquation,
      largeInnerClockCuts, multiplicativeLeftCut, multiplicativeRightCut,
      innerMap, outerMap, deltaMap, firstMap, restMap, lastBlockCLM, div_eq_mul_inv] <;> ring

theorem largeInnerClockExpressions_regular (c T : ℝ) (z : Space (a + 8)) (j : Fin 8) :
    (largeInnerClockExpressions C c T j).RegularAt z := by
  have hreg (L : Space a →L[ℝ] ℝ) : (largeInnerClockOldExpression L).RegularAt z :=
    terminalLinearExpression_regular _ _
  fin_cases j <;> simp [largeInnerClockExpressions, largeInnerClockExpExpression,
    linearExponential, TerminalExpression.RegularAt, hreg]

theorem largeInnerClockFullEquation_analytic (c T : ℝ) :
    AnalyticOnNhd ℝ (largeInnerClockFullEquation C c T) univ := by
  intro z hz
  apply AnalyticAt.pi
  intro j
  have he : (fun z => largeInnerClockFullEquation C c T z j) =
      (largeInnerClockExpressions C c T j).eval :=
    funext fun z => (largeInnerClockExpressions_eval C c T z j).symm
  rw [he]
  exact TerminalExpression.analyticAt_eval _ (largeInnerClockExpressions_regular C c T z j)

end Hilbert16.RawPackets.AdditiveBActionNormalization
