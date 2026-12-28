import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionSlowExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
/-! # Explicit finite arguments of the actual additive action source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.MatchingSystems

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAActionResidualExpressions (A : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) :
    Fin (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1) → CallFreeTerminalExpression a :=
  Fin.snoc (n := (S.ordinaryDimension + S.slow.count + 2 + 1) + 1)
    (Fin.cons (n := S.ordinaryDimension + S.slow.count + 2 + 1)
      (.add (additiveAActionLengthExpression C) (.constant (-A)))
      (Fin.append (m := S.ordinaryDimension + S.slow.count + 2) (n := 1) (additiveAActionSlowExpressions C)
        (fun _ : Fin 1 => .mul (.constant A) (.inv (additiveAActionLengthExpression C)))))
    (.analytic _ op (additiveAActionFastExpressions C))

/-- The actual independent residual arguments are finite expressions in
original coordinates, declared nonzero clocks and the SAME bounded
initial operation. Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem additiveAActionResidualExpressions_eval (A : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) (x : Space a) :
    terminalExplicitBranch (additiveAActionResidualExpressions C A op) x =
      additiveAActionOrdinaryResidualArguments C A op x := by
  change ((fun e : CallFreeTerminalExpression a => e.eval x) ∘ Fin.snoc _ _) = _
  rw [Fin.comp_snoc, Fin.comp_cons]
  simp only [TerminalExpression.eval, additiveAActionLengthExpression_eval]
  have hp : ((fun e : CallFreeTerminalExpression a => e.eval x) ∘
      Fin.append (additiveAActionSlowExpressions C)
        (fun _ : Fin 1 => .mul (.constant A) (.inv (additiveAActionLengthExpression C)))) =
          stableResidualParameter (additiveAActionSlowParameters C x) (A / additiveAActionLength C x) := by
    ext j
    refine Fin.addCases (m := S.ordinaryDimension + S.slow.count + 2) (n := 1)
      (fun i => ?_) (fun i => ?_) j
    · simp only [Function.comp_apply, stableResidualParameter, Fin.append_left]
      exact congrFun (additiveAActionSlowExpressions_eval C x) i
    · simp only [Function.comp_apply, stableResidualParameter, Fin.append_right,
        TerminalExpression.eval, additiveAActionLengthExpression_eval, div_eq_mul_inv]
  rw [hp]
  change (Fin.snoc (Fin.cons (additiveAActionLength C x + -A)
    (stableResidualParameter (additiveAActionSlowParameters C x) (A / additiveAActionLength C x)))
      (op.value (terminalExplicitBranch (additiveAActionFastExpressions C) x)) :
        Space (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1)) = _
  rw [additiveAActionFastExpressions_eval]
  rfl

theorem additiveAActionResidualExpressions_regular (A : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) (x : Space a)
    (hq : (C.layout x).1 ≠ 0) (hT : additiveAActionLength C x ≠ 0)
    (hop : additiveAActionFastArguments C x ∈ Metric.ball op.center op.radius) :
    ∀ j, (additiveAActionResidualExpressions C A op j).RegularAt x := by
  intro j
  refine Fin.lastCases (n := (S.ordinaryDimension + S.slow.count + 2 + 1) + 1) ?_ (fun i => ?_) j
  · simp only [additiveAActionResidualExpressions, Fin.snoc_last]
    exact ⟨additiveAActionFastExpressions_regular C x hq hT,
      by
        change terminalExplicitBranch (additiveAActionFastExpressions C) x ∈ Metric.ball op.center op.radius
        rwa [additiveAActionFastExpressions_eval]⟩
  · simp only [additiveAActionResidualExpressions, Fin.snoc_castSucc]
    refine Fin.cases (n := S.ordinaryDimension + S.slow.count + 2 + 1) ?_ (fun k => ?_) i
    · simp only [Fin.cons_zero]
      exact ⟨additiveAActionLengthExpression_regular C x, trivial⟩
    · simp only [Fin.cons_succ]
      refine Fin.addCases (m := S.ordinaryDimension + S.slow.count + 2) (n := 1)
        (fun l => ?_) (fun l => ?_) k
      · simp only [Fin.append_left]
        exact additiveAActionSlowExpressions_regular C x hq l
      · simp only [Fin.append_right]
        exact ⟨trivial, additiveAActionLengthExpression_regular C x,
          by rwa [additiveAActionLengthExpression_eval]⟩

end Hilbert16.RawPackets
