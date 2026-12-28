import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLogPartials
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAmplitudeExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointLengthExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPowerExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AnalyticGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PositiveTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # All independent endpoint action parameters as finite expressions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAEndpointParameterExpressions (A : ℝ) (right : Bool) :
    Fin (S.ordinaryDimension + S.slow.count + 3) → CallFreeTerminalExpression ((a + 3) + 2) :=
  let lo := additiveAEndpointLiftExpression (additiveAEndpointInnerExpression C right)
  let T := additiveAEndpointLiftExpression (additiveAEndpointLengthExpression C A right)
  let γ := additiveAEndpointLiftExpression (additiveAActionLogGammaExpression C)
  Fin.append (Fin.append (fun j => additiveAEndpointOldExpression (additiveAActionParameterExpression C j))
    (additiveAEndpointAmplitudeExpression C right))
    ![.mul γ (.inv lo), .mul T (.inv lo), T]

theorem additiveAEndpointParameterExpressions_regular (A : ℝ) (right : Bool)
    {z : Space ((a + 3) + 2)} (hz : z ∈ (additiveAEndpointRatioGraph C A).ambient) :
    ∀ j, (additiveAEndpointParameterExpressions C A right j).RegularAt z := by
  have hT : (additiveAEndpointLiftExpression (additiveAEndpointLengthExpression C A right)).RegularAt z :=
    (liftCallFreeTerminal_regular _ _ _ _).mpr (additiveAEndpointLengthExpression_regular C A right _)
  have hγ : (additiveAEndpointLiftExpression (additiveAActionLogGammaExpression C)).RegularAt z :=
    (liftCallFreeTerminal_regular _ _ _ _).mpr (additiveAActionLogGammaExpression_regular C _)
  have hlo : (additiveAEndpointLiftExpression (additiveAEndpointInnerExpression C right)).RegularAt z :=
    (liftCallFreeTerminal_regular _ _ _ _).mpr (additiveAEndpointInnerExpression_regular C right _)
  have hn : (additiveAEndpointLiftExpression (additiveAEndpointInnerExpression C right)).eval z ≠ 0 := by
    rw [additiveAEndpointLiftExpression, liftCallFreeTerminal_eval]
    cases right
    · rw [additiveAEndpointInnerExpression, if_neg Bool.false_ne_true,
        additiveAActionLogOldExpression_eval, additiveAActionInnerExpression_eval]
      exact (additiveAAction_admitted C hz.1.1.1.1).1.ne'
    · rw [additiveAEndpointInnerExpression, if_pos rfl, terminalExpCoordinateExpression_eval]
      exact (Real.exp_pos _).ne'
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [additiveAEndpointParameterExpressions, Fin.append_left]
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [Fin.append_left]
      exact additiveAEndpointOldExpression_regular _ (terminalLinearExpression_regular _) z
    · simp only [Fin.append_right]
      exact additiveAEndpointAmplitudeExpression_regular C A right i hz
  · simp only [additiveAEndpointParameterExpressions, Fin.append_right]
    fin_cases i
    · change TerminalExpression.RegularAt (.mul _ (.inv _)) z
      exact ⟨hγ, hlo, hn⟩
    · change TerminalExpression.RegularAt (.mul _ (.inv _)) z
      exact ⟨hT, hlo, hn⟩
    · simpa using hT

/-- The finite expressions recover every actual independent endpoint
parameter, including the separate action ratio, damping, signed powers,
and all ordinary coordinates, on the original open argument domain.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem additiveAEndpointParameterExpressions_eval (A : ℝ) (hA : 1 < A) (right : Bool)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (fun j => (additiveAEndpointParameterExpressions C A right j).eval (additiveAEndpointGraphLift C A x)) =
      additiveAEndpointActionParameters C A right x := by
  have hlo := additiveAEndpointInnerExpression_eval C A hA right hx
  have hT := additiveAEndpointLengthExpression_eval C A hA right hx
  have hγ : (additiveAActionLogGammaExpression C).eval (terminalBranchLift (additiveAActionLogBranch C A) x) =
      (C.layout x).2.2.1 * (C.layout x).1 := by
    rw [additiveAActionLogGammaExpression_eval]
    have hf : firstBlockCLM a 3 (terminalBranchLift (additiveAActionLogBranch C A) x) = x := by
      ext j
      exact Fin.append_left _ _ j
    rw [hf]
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [additiveAEndpointParameterExpressions, Fin.append_left, additiveAEndpointOldExpression_eval,
        additiveAActionParameterExpression_eval, additiveAEndpointActionParameters, additiveASegmentActionParameters,
        actionParameter]
    · simp only [additiveAEndpointParameterExpressions, Fin.append_left, Fin.append_right,
        additiveAEndpointAmplitudeExpression_eval C A hA right i hx,
        additiveAEndpointActionParameters, additiveASegmentActionParameters, actionParameter]
  · simp only [additiveAEndpointParameterExpressions, Fin.append_right,
      additiveAEndpointActionParameters, additiveASegmentActionParameters, actionParameter]
    fin_cases i <;> simp [TerminalExpression.eval, additiveAEndpointLiftExpression_eval,
      hlo, hT, hγ, div_eq_mul_inv, additiveAEndpointActionLength]

end Hilbert16.RawPackets
