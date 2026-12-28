import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSmallExponential
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripExpressions
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # The full mixed transfer expression on one actual middle-argument graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (N : MixedChargeNormalization S)

def mixedInverseCutGaugeExpression (A : ℝ) : CallFreeTerminalExpression a :=
  if S.damped then .mul (terminalLinearExponential 0 (-(mixedSecondClockLinear C)))
    (mixedCutGaugeExpression C N A) else .constant 1

theorem mixedInverseCutGaugeExpression_eval (A : ℝ) (x : Space a) :
    (mixedInverseCutGaugeExpression C N A).eval x =
      if S.damped then Real.exp (-(C.layout x).2.1*(1-A/N.clock (C.layout x).1)) else 1 := by
  cases h : S.damped
  · simp only [mixedInverseCutGaugeExpression,h,Bool.false_eq_true,ite_false,TerminalExpression.eval]
  · simp only [mixedInverseCutGaugeExpression,h,ite_true,TerminalExpression.eval,
      terminalLinearExponential_eval,mixedCutGaugeExpression_eval,h,ite_true,
      ContinuousLinearMap.neg_apply,zero_add]
    change Real.exp (-(C.layout x).2.1)*Real.exp ((C.layout x).2.1*(A/N.clock (C.layout x).1)) = _
    rw [← Real.exp_add]
    congr 1
    ring

theorem mixedInverseCutGaugeExpression_regular (A : ℝ) (x : Space a)
    (hq : N.clock (C.layout x).1 ≠ 0) (hsmall : |(A/N.clock (C.layout x).1)*(C.layout x).2.1| < 1) :
    (mixedInverseCutGaugeExpression C N A).RegularAt x := by
  cases h : S.damped
  · simp only [mixedInverseCutGaugeExpression,h,Bool.false_eq_true,ite_false]
    trivial
  · simp only [mixedInverseCutGaugeExpression,h,ite_true]
    exact ⟨trivial,mixedCutGaugeExpression_regular C N A x hq hsmall⟩

variable {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)} {R : MixedBoundedWFieldRoom S v ξ}
  (Q : MixedIntegerSource R N)

variable {N}

def mixedIntegerGraphCall : PrimitiveCall (a+MixedIntegerArity S) where
  argumentCount := MixedIntegerArity S
  primitive := Q.primitive
  slot := Fin.natAddEmb a
def mixedIntegerGraphCalls : Fin 1 → PrimitiveCall (a+MixedIntegerArity S) :=
  fun _ => mixedIntegerGraphCall (a := a) Q

theorem mixedIntegerGraphCall_arguments (x : Space a) (y : Space (MixedIntegerArity S)) :
    (mixedIntegerGraphCall (a := a) Q).arguments (Fin.append x y) = y := by
  ext j
  exact Fin.append_right x y j

variable (N)

def mixedIntegerGraphMiddleExpression (A : ℝ) : TerminalExpression (mixedIntegerGraphCalls (a := a) Q) :=
  .mul (liftCallFreeTerminal (mixedIntegerGraphCalls (a := a) Q) (Fin.castAddEmb (MixedIntegerArity S))
    (mixedInverseCutGaugeExpression C N A)) (.add (.constant v) (.primitive 0 []))

def mixedIntegerGraphTransferExpression (A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) :
    TerminalExpression (mixedIntegerGraphCalls (a := a) Q) :=
  .analytic _ (op false) (mixedStripExpressions C N (mixedIntegerGraphCalls (a := a) Q)
    (Fin.castAddEmb (MixedIntegerArity S)) A false (mixedIntegerGraphMiddleExpression C N Q A))

theorem mixedIntegerGraphMiddleExpression_eval (A : ℝ) (L : BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))))
    (x : Space a) (hL : (C.layout x).1 ≠ 0) :
    (mixedIntegerGraphMiddleExpression C N Q A).eval
      (terminalGraphLift (mixedIntegerSourceExpressions C N v A L) x) =
        mixedIntegerCompositeMiddle C N R Q A L x := by
  change (liftCallFreeTerminal _ _ _).eval (Fin.append x _) *
    (v+Q.room.kernel.transfer ((mixedIntegerGraphCall (a := a) Q).arguments (Fin.append x _))) = _
  rw [liftCallFreeTerminal_eval]
  have hold (y : Space (MixedIntegerArity S)) :
      (fun j : Fin a => Fin.append x y ((Fin.castAddEmb (MixedIntegerArity S)) j)) = x := by
    funext j
    exact Fin.append_left x y j
  rw [hold,mixedIntegerGraphCall_arguments,mixedIntegerSourceExpressions_eval C N R A L x hL,
    mixedInverseCutGaugeExpression_eval]
  rfl

/-- One SAME-source primitive call and the actual endpoint operations
give a finite expression for the entire old mixed transfer.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem mixedIntegerGraphTransferExpression_eval (A : ℝ) (op : Bool → BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))))
    (x : Space a) (hL : (C.layout x).1 ≠ 0) :
    (mixedIntegerGraphTransferExpression C N Q A op).eval
      (terminalGraphLift (mixedIntegerSourceExpressions C N v A (op true)) x) =
        mixedIntegerCompositeTransfer C N R Q A op x := by
  have hold : (fun j : Fin a => terminalGraphLift (mixedIntegerSourceExpressions C N v A (op true)) x
      ((Fin.castAddEmb (MixedIntegerArity S)) j)) = x := by
    ext j
    exact Fin.append_left _ _ j
  change (op false).value _ = _
  rw [mixedStripExpressions_eval C N _ _ A false _ _ (by rwa [hold]),
    mixedIntegerGraphMiddleExpression_eval C N Q A (op true) x hL,hold]
  rfl

end Hilbert16.RawPackets
