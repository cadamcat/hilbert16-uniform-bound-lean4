import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Finite expressions for the actual middle action clocks and ratio -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAMiddleInnerExpression (A : ℝ) : CallFreeTerminalExpression a :=
  .mul (.constant A) (additiveAActionInnerExpression C)

def additiveAMiddleOuterExpression (A : ℝ) : CallFreeTerminalExpression a :=
  .add (.mul (.constant A⁻¹) (additiveAActionOuterExpression C))
    (.mul (.constant (-Real.log A)) (.mul (additiveAActionDeltaExpression C) (additiveAActionInnerExpression C)))

def additiveAMiddleRatioExpression (A : ℝ) : CallFreeTerminalExpression a :=
  .mul (additiveAMiddleOuterExpression C A) (.inv (additiveAActionOuterExpression C))

theorem additiveAMiddleInnerExpression_eval (A : ℝ) (x : Space a) :
    (additiveAMiddleInnerExpression C A).eval x = additiveMiddleInner A (C.layout x).1 := by
  simp [additiveAMiddleInnerExpression, TerminalExpression.eval, additiveAActionInnerExpression_eval, additiveMiddleInner]

theorem additiveAMiddleOuterExpression_eval (A : ℝ) (x : Space a) :
    (additiveAMiddleOuterExpression C A).eval x =
      additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 := by
  simp only [additiveAMiddleOuterExpression, TerminalExpression.eval, additiveAActionInnerExpression_eval,
    additiveAActionOuterExpression_eval, additiveAActionDeltaExpression_eval, additiveMiddleOuter]
  ring

theorem additiveAMiddleRatioExpression_eval (A : ℝ) (x : Space a) :
    (additiveAMiddleRatioExpression C A).eval x =
      additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 / (C.layout x).2.1 := by
  simp only [additiveAMiddleRatioExpression, TerminalExpression.eval, additiveAMiddleOuterExpression_eval,
    additiveAActionOuterExpression_eval, div_eq_mul_inv]

theorem additiveAMiddleInnerExpression_regular (A : ℝ) (x : Space a) :
    (additiveAMiddleInnerExpression C A).RegularAt x := ⟨trivial, terminalLinearExpression_regular _ _⟩

theorem additiveAMiddleOuterExpression_regular (A : ℝ) (x : Space a) :
    (additiveAMiddleOuterExpression C A).RegularAt x :=
  ⟨⟨trivial, terminalLinearExpression_regular _ _⟩, trivial,
    terminalLinearExpression_regular _ _, terminalLinearExpression_regular _ _⟩

theorem additiveAMiddleRatioExpression_regular (A : ℝ) {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (additiveAMiddleRatioExpression C A).RegularAt x := by
  refine ⟨additiveAMiddleOuterExpression_regular C A x, terminalLinearExpression_regular _ _, ?_⟩
  rw [additiveAActionOuterExpression_eval]
  have hq := (additiveAAction_admitted C hx.1).1
  have hQ : 4 * (C.layout x).1 < (C.layout x).2.1 := ((C.admitted x).mp hx.1).2.1
  exact (show 0 < (C.layout x).2.1 by linarith).ne'

/-- The middle action ratio has a positive graph coordinate throughout
the actual open cut domain. This is an independent positivity restriction
for rational powers and requires no uniform lower bound.
Source: 10-terminal.tex:316–330,916–945; 11-counting.tex:742–778. -/
theorem additiveAMiddleRatioExpression_positive (A : ℝ) (hA : 1 < A)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    0 < (additiveAMiddleRatioExpression C A).eval x := by
  rw [additiveAMiddleRatioExpression_eval]
  have hq := (additiveAAction_admitted C hx.1).1
  have hi : 0 < additiveMiddleInner A (C.layout x).1 := mul_pos (zero_lt_one.trans hA) hq
  have hQ : 4 * (C.layout x).1 < (C.layout x).2.1 := ((C.admitted x).mp hx.1).2.1
  exact div_pos (by linarith only [hx.2, hi]) (by linarith only [hQ, hq])

end Hilbert16.RawPackets
