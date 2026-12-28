import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.MatchingSystems.TerminalCalculus
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.OldLinearCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.ClockAnalytic
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogBranch
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CutLogJacobian
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBMiddleReference
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Finite exponential equations for all original action cuts

Unbounded logarithms occur as graph coordinates. The equations use only
fixed affine exponentials and algebraic operations on independent inputs.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.MatchingSystems

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec} (C : AdditiveBCertificate K S)

def cutLogOldExpression (L : Space a →L[ℝ] ℝ) : CallFreeTerminalExpression (a + 7) :=
  terminalLinearExpression (L.comp (firstBlockCLM a 7))

theorem cutLogOldExpression_eval (L : Space a →L[ℝ] ℝ) (z : Space (a + 7)) :
    (cutLogOldExpression L).eval z = L (firstBlockCLM a 7 z) :=
  terminalLinearExpression_eval _ _

def cutLogExpExpression (j : Fin 7) : CallFreeTerminalExpression (a + 7) :=
  linearExponential 0 (ContinuousLinearMap.proj (j.natAdd a))

theorem cutLogExpExpression_eval (j : Fin 7) (z : Space (a + 7)) :
    (cutLogExpExpression j).eval z = Real.exp (z (j.natAdd a)) := by
  rw [cutLogExpExpression, linearExponential_eval]
  simp

def cutLogExpressions (k : ℕ) (T : ℝ) : Fin 7 → CallFreeTerminalExpression (a + 7) :=
  let q := cutLogOldExpression (innerMap C)
  let Q := cutLogOldExpression (outerMap C)
  let γ := TerminalExpression.mul (cutLogOldExpression (deltaMap C)) q
  let L := cutLogOldExpression (outerMap C - innerMap C)
  let B := TerminalExpression.mul (.constant (k : ℝ)⁻¹) L
  let difference := fun j : Fin 7 => TerminalExpression.add (.coordinate (j.natAdd a))
    (.mul (.constant (-1)) (.coordinate ((0 : Fin 7).natAdd a)))
  let residual := fun (j : Fin 7) (u : CallFreeTerminalExpression (a + 7)) =>
    TerminalExpression.add (.add (cutLogExpExpression j) (.mul γ (difference j)))
      (.mul (.constant (-1)) (.add q u))
  ![.add (cutLogExpExpression 0) (.mul (.constant (-1)) q),
    .add (cutLogExpExpression 1) (.mul (.constant (-1)) Q),
    residual 2 (.constant T), residual 3 B,
    residual 4 (.add L (.constant (-T))), residual 5 L,
    .add (.add (cutLogExpExpression 6) (.mul (.constant (-1)) (cutLogExpExpression 2)))
      (.add (.mul (.constant (-1)) B) (.constant T))]

def cutLogFullEquation (k : ℕ) (T : ℝ) (z : Space (a + 7)) : Space 7 :=
  let x := firstBlockCLM a 7 z
  cutLogEquation (C.layout x).1 (C.layout x).2.1 ((C.layout x).2.2.1 * (C.layout x).1)
    (cutActions k T (additiveBActionLength C x)) (additiveBActionLength C x / k - T)
    (lastBlockCLM a 7 z)

theorem cutLogExpressions_eval (k : ℕ) (T : ℝ) (z : Space (a + 7)) (j : Fin 7) :
    (cutLogExpressions C k T j).eval z = cutLogFullEquation C k T z j := by
  fin_cases j <;>
    simp [cutLogExpressions, TerminalExpression.eval, cutLogOldExpression_eval,
      cutLogExpExpression_eval, cutLogFullEquation, cutLogEquation, cutActions,
      innerMap, outerMap, deltaMap, firstMap, restMap, additiveBActionLength, lastBlockCLM] <;> ring

theorem cutLogExpressions_regular (k : ℕ) (T : ℝ) (z : Space (a + 7)) (j : Fin 7) :
    (cutLogExpressions C k T j).RegularAt z := by
  have hreg (L : Space a →L[ℝ] ℝ) : (cutLogOldExpression L).RegularAt z :=
    terminalLinearExpression_regular _ _
  fin_cases j <;> simp [cutLogExpressions, cutLogExpExpression, linearExponential,
    TerminalExpression.RegularAt, hreg]

theorem cutLogFullEquation_analytic (k : ℕ) (T : ℝ) :
    AnalyticOnNhd ℝ (cutLogFullEquation C k T) univ := by
  intro z hz
  apply AnalyticAt.pi
  intro j
  have he : (fun z => cutLogFullEquation C k T z j) = (cutLogExpressions C k T j).eval :=
    funext fun z => (cutLogExpressions_eval C k T z j).symm
  rw [he]
  exact TerminalExpression.analyticAt_eval _ (cutLogExpressions_regular C k T z j)

end Hilbert16.RawPackets.AdditiveBActionNormalization
