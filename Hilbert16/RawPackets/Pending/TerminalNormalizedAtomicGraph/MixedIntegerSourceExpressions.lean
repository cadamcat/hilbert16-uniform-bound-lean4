import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSmallExponential
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Call-free expressions for the actual integer-charge middle source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.TerminalAnnuli

abbrev MixedIntegerArity (S : MixedSpec) :=
  1+(S.left.count+(S.right.count+(1+mixedIntegerOrdinaryCount S)))

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (N : MixedChargeNormalization S)

def mixedIntegerParameterExpressions (A : ℝ) : Fin (mixedIntegerOrdinaryCount S) → CallFreeTerminalExpression a :=
  Fin.cons (mixedCutFractionExpression C N A)
    (Fin.append (fun _ : Fin 1 => mixedSecondClockExpression C)
      (Fin.append (Fin.append (mixedLeftExpression C) (mixedRightExpression C)) (mixedParameterExpression C)))

theorem mixedIntegerParameterExpressions_eval (A : ℝ) (x : Space a) :
    (fun j => (mixedIntegerParameterExpressions C N A j).eval x) =
      mixedIntegerParameter (A/N.clock (C.layout x).1) (mixedBoundedWParameters C x) := by
  ext j
  simp only [mixedIntegerParameterExpressions,mixedIntegerParameter,mixedBoundedWParameters,mixedBoundedWParameter]
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa only [Fin.cons_zero] using mixedCutFractionExpression_eval C N A x
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [Fin.cons_succ,Fin.append_left] using mixedSecondClockExpression_eval C x
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa only [Fin.cons_succ,Fin.append_left,Fin.append_right] using mixedLeftExpression_eval C j x
        · simpa only [Fin.cons_succ,Fin.append_left,Fin.append_right] using mixedRightExpression_eval C j x
      · simpa only [Fin.cons_succ,Fin.append_right] using mixedParameterExpression_eval C j x

theorem mixedIntegerParameterExpressions_regular (A : ℝ) (x : Space a)
    (hq : N.clock (C.layout x).1 ≠ 0) :
    ∀ j, (mixedIntegerParameterExpressions C N A j).RegularAt x := by
  intro j
  simp only [mixedIntegerParameterExpressions]
  refine Fin.cases ?_ (fun j => ?_) j
  · simpa only [Fin.cons_zero] using (mixedCutClockProductExpression_regular C N A x hq).1
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simp only [Fin.cons_succ,Fin.append_left]
      exact terminalLinearExpression_regular _ _
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
          simp only [Fin.cons_succ,Fin.append_left,Fin.append_right] <;> exact terminalLinearExpression_regular _ _
      · simp only [Fin.cons_succ,Fin.append_right]
        exact terminalLinearExpression_regular _ _

def mixedCutGaugeExpression (A : ℝ) : CallFreeTerminalExpression a :=
  if S.damped then terminalSmallExp 1 (mixedCutClockProductExpression C N A) else .constant 1

theorem mixedCutGaugeExpression_eval (A : ℝ) (x : Space a) :
    (mixedCutGaugeExpression C N A).eval x =
      if S.damped then Real.exp ((C.layout x).2.1*(A/N.clock (C.layout x).1)) else 1 := by
  cases h : S.damped <;> simp only [mixedCutGaugeExpression,h,Bool.false_eq_true,ite_false,ite_true,
    TerminalExpression.eval,terminalSmallExp_eval,mixedCutClockProductExpression_eval,one_mul,mul_comm]

theorem mixedCutGaugeExpression_regular (A : ℝ) (x : Space a) (hq : N.clock (C.layout x).1 ≠ 0)
    (hsmall : |(A/N.clock (C.layout x).1)*(C.layout x).2.1| < 1) :
    (mixedCutGaugeExpression C N A).RegularAt x := by
  cases h : S.damped
  · simp only [mixedCutGaugeExpression,h,Bool.false_eq_true,ite_false]
    trivial
  · simp only [mixedCutGaugeExpression,h,ite_true]
    exact terminalSmallExp_regular _ _ _ (mixedCutClockProductExpression_regular C N A x hq)
      (by rwa [mixedCutClockProductExpression_eval])

def mixedIntegerSourceExpressions (v A : ℝ) (L : BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension)))))) :
    Fin (MixedIntegerArity S) → CallFreeTerminalExpression a :=
  layerExpressionPack (.add (mixedIntegerClockExpression C N) (.constant (-(2*A))))
    (fun j => if 0 < S.left.intercept j then
      .mul (mixedLeftExpression C j) (.constant (Real.exp (-(N.left.weight j : ℝ)*A))) else .constant 0)
    (fun j => if 0 < S.right.intercept j then
      .mul (mixedRightExpression C j) (.constant (Real.exp (-(N.right.weight j : ℝ)*A))) else .constant 0)
    (.add (.mul (mixedCutGaugeExpression C N A) (.analytic _ L (mixedLeftStripExpressions C N A))) (.constant (-v)))
    (mixedIntegerParameterExpressions C N A)

/-- The middle arguments are computed from the first ordinary output,
with the SAME integer scale and center. No old solution occurs in these
finite expressions. Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem mixedIntegerSourceExpressions_eval {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)}
    (R : MixedBoundedWFieldRoom S v ξ) (A : ℝ) (L : BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))))
    (x : Space a) (hL : (C.layout x).1 ≠ 0) :
    terminalExplicitBranch (mixedIntegerSourceExpressions C N v A L) x =
      mixedIntegerCompositeArguments C N R A L x := by
  unfold terminalExplicitBranch
  rw [mixedIntegerSourceExpressions,layerExpressionPack_eval]
  simp only [TerminalExpression.eval,mixedIntegerClockExpression_eval,mixedCutGaugeExpression_eval,
    mixedLeftExpression_eval,mixedRightExpression_eval]
  rw [show (fun j => (mixedLeftStripExpressions C N A j).eval x) = mixedLeftOperationArguments C N A x
    from mixedLeftStripExpressions_eval C N A x hL,mixedIntegerParameterExpressions_eval]
  have hE : (fun j => (if 0 < S.left.intercept j then
      TerminalExpression.mul (mixedLeftExpression C j)
        (.constant (Real.exp (-(N.left.weight j : ℝ)*A))) else .constant 0).eval x) =
      layerProfiles N.left A 1 (mixedPositiveAmplitudes S.left (C.layout x).2.2.1) := by
    ext j
    by_cases hp : 0 < S.left.intercept j <;>
      simp only [hp,ite_true,ite_false,TerminalExpression.eval,mixedLeftExpression_eval,
        layerProfiles,mixedPositiveAmplitudes,mul_one,zero_mul]
  have hH : (fun j => (if 0 < S.right.intercept j then
      TerminalExpression.mul (mixedRightExpression C j)
        (.constant (Real.exp (-(N.right.weight j : ℝ)*A))) else .constant 0).eval x) =
      layerProfiles N.right A 1 (mixedPositiveAmplitudes S.right (C.layout x).2.2.2.1) := by
    ext j
    by_cases hp : 0 < S.right.intercept j <;>
      simp only [hp,ite_true,ite_false,TerminalExpression.eval,mixedRightExpression_eval,
        layerProfiles,mixedPositiveAmplitudes,mul_one,zero_mul]
  unfold mixedIntegerCompositeArguments
  rw [hE,hH]
  simp only [sub_eq_add_neg]

theorem mixedIntegerSourceExpressions_regular (v A : ℝ) (L : BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))))
    (x : Space a) (hL : (C.layout x).1 ≠ 0) (hq : N.clock (C.layout x).1 ≠ 0)
    (hsmall : |(A/N.clock (C.layout x).1)*(C.layout x).2.1| < 1)
    (hop : mixedLeftOperationArguments C N A x ∈ Metric.ball L.center L.radius) :
    ∀ j, (mixedIntegerSourceExpressions C N v A L j).RegularAt x := by
  apply layerExpressionPack_regular
  · exact ⟨⟨trivial,terminalLinearExpression_regular _ _⟩,trivial⟩
  · intro j
    split_ifs <;> first | exact ⟨terminalLinearExpression_regular _ _,trivial⟩ | trivial
  · intro j
    split_ifs <;> first | exact ⟨terminalLinearExpression_regular _ _,trivial⟩ | trivial
  · refine ⟨⟨mixedCutGaugeExpression_regular C N A x hq hsmall,
      mixedLeftStripExpressions_regular C N A x hq hsmall,?_⟩,trivial⟩
    change terminalExplicitBranch (mixedLeftStripExpressions C N A) x ∈ _
    rwa [mixedLeftStripExpressions_eval C N A x hL]
  · exact mixedIntegerParameterExpressions_regular C N A x hq

end Hilbert16.RawPackets
