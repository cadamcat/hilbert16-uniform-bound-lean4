import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedSlowCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.TerminalModels.StableCoordinates
/-! # Finite expressions for actual mixed residual arguments -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.MatchingSystems Hilbert16.TerminalModels

def mixedDampedInverseClockExpressions {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) : Fin (mixedDampedParameterCount S + 1 + 1) → CallFreeTerminalExpression a :=
  Fin.snoc (Fin.cons (.inv (mixedDampedClockExpression C)) (mixedDampedParameterExpression C))
    (mixedDampedInputExpression C)

theorem mixedDampedInverseClockExpressions_eval {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) (hx : x ∈ K.domain) :
    (fun j => (mixedDampedInverseClockExpressions C j).eval x) = mixedDampedFastArguments C x := by
  change ((fun e : CallFreeTerminalExpression a => e.eval x) ∘ Fin.snoc _ _) = _
  rw [Fin.comp_snoc, Fin.comp_cons]
  simp only [TerminalExpression.eval, mixedDampedClockExpression_eval, mixedDampedInputExpression_eval,
    Function.comp_def, mixedDampedParameterExpression_eval]
  rw [mixedDampedFastArguments, C.input_identity x hx]
  rfl

theorem mixedDampedInverseClockExpressions_regular {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (x : Space a) (hq : (C.layout x).2.1 ≠ 0) :
    ∀ j, (mixedDampedInverseClockExpressions C j).RegularAt x := by
  intro j
  simp only [mixedDampedInverseClockExpressions]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [Fin.snoc_last]
    exact terminalLinearExpression_regular _ _
  · simp only [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.cons_zero]
      exact ⟨terminalLinearExpression_regular _ _, by rwa [mixedDampedClockExpression_eval]⟩
    · simp only [Fin.cons_succ]
      exact terminalLinearExpression_regular _ _

def mixedDampedResidualArgumentExpressions {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (A : ℝ)
    (op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1)) :
    Fin ((mixedDampedParameterCount S + 1) + 1 + 1) → CallFreeTerminalExpression a :=
  Fin.snoc
    (Fin.cons (.add (mixedDampedClockExpression C) (.constant (-A)))
      (Fin.append (mixedDampedParameterExpression C)
        (fun _ : Fin 1 => .mul (.constant A) (.inv (mixedDampedClockExpression C)))))
    (.analytic _ op (mixedDampedInverseClockExpressions C))

/-- The exact residual arguments use only finite linear operations, a
declared nonzero inverse clock and the ordinary analytic initial segment, retaining all original mixed coefficients.
The original certificate layout is retained without a coordinate convention.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–767. -/
theorem mixedDampedResidualArgumentExpressions_eval {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (A : ℝ)
    (op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1)) (x : Space a)
    (hx : x ∈ K.domain) :
    terminalExplicitBranch (mixedDampedResidualArgumentExpressions C A op) x =
      (stableLayout (mixedDampedParameterCount S + 1)).symm
        ((C.layout x).2.1 - A, op.value (mixedDampedFastArguments C x),
          stableResidualParameter (mixedDampedSlowParameters C x) (A / (C.layout x).2.1)) := by
  change ((fun e : CallFreeTerminalExpression a => e.eval x) ∘ Fin.snoc _ _) = _
  rw [Fin.comp_snoc, Fin.comp_cons]
  simp only [TerminalExpression.eval, mixedDampedClockExpression_eval, mixedDampedInputExpression_eval,
    mixedDampedParameterExpression_eval, mixedDampedInverseClockExpressions_eval C x hx]
  have hparameters : ((fun e : CallFreeTerminalExpression a => e.eval x) ∘
      Fin.append (mixedDampedParameterExpression C)
        (fun _ : Fin 1 => .mul (.constant A) (.inv (mixedDampedClockExpression C)))) =
          stableResidualParameter (mixedDampedSlowParameters C x) (A / (C.layout x).2.1) := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Function.comp_apply, stableResidualParameter, Fin.append_left,
        mixedDampedParameterExpression_eval]
    · simp only [Function.comp_apply, stableResidualParameter, Fin.append_right,
        TerminalExpression.eval, mixedDampedClockExpression_eval, div_eq_mul_inv]
  rw [hparameters]
  rfl

theorem mixedDampedResidualArgumentExpressions_regular {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (A : ℝ)
    (op : BoundedAnalyticOperation (mixedDampedParameterCount S + 1 + 1)) (x : Space a)
    (hx : x ∈ K.domain) (hq : (C.layout x).2.1 ≠ 0)
    (hop : mixedDampedFastArguments C x ∈ Metric.ball op.center op.radius) :
    ∀ j, (mixedDampedResidualArgumentExpressions C A op j).RegularAt x := by
  intro j
  simp only [mixedDampedResidualArgumentExpressions]
  refine Fin.lastCases ?_ (fun k => ?_) j
  · simp only [Fin.snoc_last]
    exact ⟨mixedDampedInverseClockExpressions_regular C x hq,
      by rwa [mixedDampedInverseClockExpressions_eval C x hx]⟩
  · simp only [Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.cons_zero]
      exact ⟨terminalLinearExpression_regular _ _, trivial⟩
    · simp only [Fin.cons_succ]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) k
      · simp only [Fin.append_left]
        exact terminalLinearExpression_regular _ _
      · simp only [Fin.append_right]
        exact ⟨trivial, terminalLinearExpression_regular _ _, by rwa [mixedDampedClockExpression_eval]⟩

end Hilbert16.RawPackets
