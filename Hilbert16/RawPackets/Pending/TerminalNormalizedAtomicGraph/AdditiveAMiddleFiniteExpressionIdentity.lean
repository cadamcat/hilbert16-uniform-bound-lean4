import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFiniteExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GraphExtensionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
/-! # Exact middle arguments on the positive action-ratio graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {d calls : ℕ} (P : Fin calls → PrimitiveCall (a + (d + 1)))

theorem additiveAMiddleAmplitudeExpression_eval (A : ℝ) (j : Fin S.slow.count)
    (z : Space (a + (d + 1)))
    (hq : (C.layout (firstBlockCLM a (d + 1) z)).1 ≠ 0)
    (htie : terminalExtensionNewProjection a d 1 z 0 =
      (additiveAMiddleRatioExpression C A).eval (firstBlockCLM a (d + 1) z)) :
    (additiveAMiddleAmplitudeExpression C P A j).eval z =
      (additiveAMiddleTuple C A (firstBlockCLM a (d + 1) z) 0).2.2.2.1 j := by
  simp only [additiveAMiddleAmplitudeExpression, TerminalExpression.eval,
    additiveAMiddleOldExpression_eval, additiveAActionProfileExpression_eval, additiveAMiddleTuple,
    additiveReanchoredSlow]
  split_ifs with hn
  · rw [additiveMiddleInner, mul_div_cancel_right₀ _ hq]
    rfl
  · simp only [TerminalExpression.eval]
    have hcoord := terminalStateCoordinate_eval P (0 : Fin 1) z
    change z (terminalFlattenEmbedding a d 1 ((0 : Fin 1).natAdd (a + d))) = _ at hcoord
    rw [hcoord, htie, additiveAMiddleRatioExpression_eval]

/-- All independent middle arguments are recovered through the SAME
source layout, including its independent input-state coordinate. Signed
multipliers remain algebraic and positive powers use the retained ratio tie.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem additiveAMiddleFiniteExpressions_eval
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (v : TerminalExpression P) (z : Space (a + (d + 1)))
    (hq : (C.layout (firstBlockCLM a (d + 1) z)).1 ≠ 0)
    (htie : terminalExtensionNewProjection a d 1 z 0 =
      (additiveAMiddleRatioExpression C A).eval (firstBlockCLM a (d + 1) z)) :
    (fun j => (additiveAMiddleFiniteExpressions C P Q A v j).eval z) =
      additiveAMiddleArguments C Q A (firstBlockCLM a (d + 1) z) (v.eval z) := by
  let x := firstBlockCLM a (d + 1) z
  have hvec : (fun j => (additiveAMiddleFlatExpressions C P A v j).eval z) =
      Fin.append ![additiveMiddleInner A (C.layout x).1,
        additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1,
        additiveMiddleDelta A (C.layout x).2.2.1]
        (Fin.append (additiveAMiddleTuple C A x 0).2.2.2.1
          (Fin.append ![v.eval z] (C.layout x).2.2.2.2.2)) := by
    ext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp only [additiveAMiddleFlatExpressions, Fin.append_left]
      fin_cases i <;> simp [TerminalExpression.eval, additiveAMiddleOldExpression_eval,
        additiveAMiddleInnerExpression_eval, additiveAMiddleOuterExpression_eval,
        additiveAActionDeltaExpression_eval, additiveMiddleDelta, x, div_eq_mul_inv, mul_comm]
    · simp only [additiveAMiddleFlatExpressions, Fin.append_right]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]
        exact additiveAMiddleAmplitudeExpression_eval C P A i z hq htie
      · simp only [Fin.append_right]
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · fin_cases i
          rfl
        · simp only [Fin.append_right, additiveAMiddleOldExpression_eval, additiveAActionParameterExpression_eval]
          rfl
  ext j
  rw [additiveAMiddleFiniteExpressions, terminalLinearCombination_eval, hvec]
  exact congrArg (fun b : AdditiveAArguments S.slow.count S.ordinaryDimension =>
    Q.room.certificate.layout.symm b j) (terminalAdditiveArgumentDecode_append
      (additiveMiddleInner A (C.layout x).1)
      (additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1)
      (additiveMiddleDelta A (C.layout x).2.2.1) (additiveAMiddleTuple C A x 0).2.2.2.1
      (v.eval z) (C.layout x).2.2.2.2.2)

end Hilbert16.RawPackets
