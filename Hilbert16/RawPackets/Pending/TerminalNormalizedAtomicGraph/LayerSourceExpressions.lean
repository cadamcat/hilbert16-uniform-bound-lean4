import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
/-! # Call-free graphs of the actual rectified layer source arguments -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : LayerSpec} (C : LayerCertificate K S)

def layerRectifiedParameterExpressions (A : ℝ) :
    Fin (S.ordinaryDimension + 1) → CallFreeTerminalExpression a :=
  Fin.cons (.mul (.constant A) (.inv (layerClockExpression C))) (layerParameterExpression C)

theorem layerRectifiedParameterExpressions_eval (A : ℝ) (x : Space a) :
    (fun j => (layerRectifiedParameterExpressions C A j).eval x) =
      layerRectifiedParameter (C.layout x).2.2.2.2 (A / (C.layout x).1) := by
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [layerRectifiedParameterExpressions, Fin.cons_zero, TerminalExpression.eval,
      layerClockExpression_eval, layerRectifiedParameter, div_eq_mul_inv]
  · exact layerParameterExpression_eval C j x

theorem layerRectifiedParameterExpressions_regular (A : ℝ) (x : Space a) (hq : (C.layout x).1 ≠ 0) :
    ∀ j, (layerRectifiedParameterExpressions C A j).RegularAt x := by
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · exact ⟨trivial, terminalLinearExpression_regular _ _, by rwa [layerClockExpression_eval]⟩
  · exact terminalLinearExpression_regular _ _

variable {η : Space S.ordinaryDimension} {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
  {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (R : LayerRectifiedFieldRoom S η W V)

def layerRectifiedSourceExpressions (v A : ℝ)
    (L : BoundedAnalyticOperation (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension))))) :
    Fin (1 + (S.left.count + (S.right.count + (1 + (S.ordinaryDimension + 1))))) →
      CallFreeTerminalExpression a :=
  layerExpressionPack (.add (layerClockExpression C) (.constant (-(2 * A))))
    (fun j => .mul (layerLeftExpression C j) (.constant (Real.exp (-(S.left.weight j : ℝ) * A))))
    (fun j => .mul (layerRightExpression C j) (.constant (Real.exp (-(S.right.weight j : ℝ) * A))))
    (.add (.analytic _ L (layerLeftStripExpressions C A)) (.constant (-S.base.stateCenter - v)))
    (layerRectifiedParameterExpressions C A)

/-- The graph contains the actual same-source input computed from the
left ordinary operation; no original solution is hidden in an expression.
Source: 10-terminal.tex:846–945; 11-counting.tex:742–778. -/
theorem layerRectifiedSourceExpressions_eval (v A : ℝ)
    (L : BoundedAnalyticOperation (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
    (x : Space a) :
    terminalExplicitBranch (layerRectifiedSourceExpressions C v A L) x =
      layerRectifiedCompositeArguments C R v A L x := by
  unfold terminalExplicitBranch
  rw [layerRectifiedSourceExpressions, layerExpressionPack_eval]
  simp only [TerminalExpression.eval, layerClockExpression_eval, layerLeftExpression_eval,
    layerRightExpression_eval]
  rw [show (fun j => (layerLeftStripExpressions C A j).eval x) = layerLeftOperationArguments C A x
    from layerLeftStripExpressions_eval C A x, layerRectifiedParameterExpressions_eval]
  unfold layerRectifiedCompositeArguments
  congr 1
  ext j <;> simp only [layerProfiles, mul_one] <;> ring

theorem layerRectifiedSourceExpressions_regular (v A : ℝ)
    (L : BoundedAnalyticOperation (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
    (x : Space a) (hq : (C.layout x).1 ≠ 0)
    (hL : layerLeftOperationArguments C A x ∈ Metric.ball L.center L.radius) :
    ∀ j, (layerRectifiedSourceExpressions C v A L j).RegularAt x := by
  apply layerExpressionPack_regular
  · exact ⟨terminalLinearExpression_regular _ _, trivial⟩
  · intro j
    exact ⟨terminalLinearExpression_regular _ _, trivial⟩
  · intro j
    exact ⟨terminalLinearExpression_regular _ _, trivial⟩
  · refine ⟨⟨layerLeftStripExpressions_regular C A x hq, ?_⟩, trivial⟩
    change terminalExplicitBranch (layerLeftStripExpressions C A) x ∈ _
    rwa [layerLeftStripExpressions_eval]
  · exact layerRectifiedParameterExpressions_regular C A x hq

end Hilbert16.RawPackets
