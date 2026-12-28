import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Subdivision.LiteralCharts
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLargeCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Finite linear expressions for the original additive action coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.MatchingSystems

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAActionInnerExpression : CallFreeTerminalExpression a :=
  terminalLinearExpression ((ContinuousLinearMap.fst ℝ ℝ _).comp C.layout.toContinuousLinearMap)

def additiveAActionOuterExpression : CallFreeTerminalExpression a :=
  terminalLinearExpression ((ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp C.layout.toContinuousLinearMap))

def additiveAActionDeltaExpression : CallFreeTerminalExpression a :=
  terminalLinearExpression ((ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp C.layout.toContinuousLinearMap)))

def additiveAActionProfileExpression (j : Fin S.slow.count) : CallFreeTerminalExpression a :=
  terminalLinearExpression ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.fst ℝ _ _).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp C.layout.toContinuousLinearMap)))))

def additiveAActionInputExpression : CallFreeTerminalExpression a :=
  terminalLinearExpression ((ContinuousLinearMap.fst ℝ ℝ _).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp C.layout.toContinuousLinearMap)))))

def additiveAActionParameterExpression (j : Fin S.ordinaryDimension) : CallFreeTerminalExpression a :=
  terminalLinearExpression ((ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp
      ((ContinuousLinearMap.snd ℝ ℝ _).comp ((ContinuousLinearMap.snd ℝ ℝ _).comp
        ((ContinuousLinearMap.snd ℝ ℝ _).comp C.layout.toContinuousLinearMap))))))

theorem additiveAActionInnerExpression_eval (x : Space a) :
    (additiveAActionInnerExpression C).eval x = (C.layout x).1 := terminalLinearExpression_eval _ _

theorem additiveAActionOuterExpression_eval (x : Space a) :
    (additiveAActionOuterExpression C).eval x = (C.layout x).2.1 := terminalLinearExpression_eval _ _

theorem additiveAActionDeltaExpression_eval (x : Space a) :
    (additiveAActionDeltaExpression C).eval x = (C.layout x).2.2.1 := terminalLinearExpression_eval _ _

theorem additiveAActionProfileExpression_eval (j : Fin S.slow.count) (x : Space a) :
    (additiveAActionProfileExpression C j).eval x = (C.layout x).2.2.2.1 j := terminalLinearExpression_eval _ _

theorem additiveAActionInputExpression_eval (x : Space a) :
    (additiveAActionInputExpression C).eval x = (C.layout x).2.2.2.2.1 := terminalLinearExpression_eval _ _

theorem additiveAActionParameterExpression_eval (j : Fin S.ordinaryDimension) (x : Space a) :
    (additiveAActionParameterExpression C j).eval x = (C.layout x).2.2.2.2.2 j := terminalLinearExpression_eval _ _

def additiveAActionLengthExpression : CallFreeTerminalExpression a :=
  .add (additiveAActionOuterExpression C) (.mul (.constant (-1)) (additiveAActionInnerExpression C))

def additiveAActionRatioExpression : CallFreeTerminalExpression a :=
  .mul (additiveAActionLengthExpression C) (.inv (additiveAActionInnerExpression C))

theorem additiveAActionLengthExpression_eval (x : Space a) :
    (additiveAActionLengthExpression C).eval x = additiveAActionLength C x := by
  simp only [additiveAActionLengthExpression, TerminalExpression.eval,
    additiveAActionOuterExpression_eval, additiveAActionInnerExpression_eval, additiveAActionLength]
  ring

theorem additiveAActionRatioExpression_eval (x : Space a) :
    (additiveAActionRatioExpression C).eval x = additiveAActionLength C x / (C.layout x).1 := by
  simp only [additiveAActionRatioExpression, TerminalExpression.eval, additiveAActionLengthExpression_eval,
    additiveAActionInnerExpression_eval, div_eq_mul_inv]

theorem additiveAActionLengthExpression_regular (x : Space a) :
    (additiveAActionLengthExpression C).RegularAt x :=
  ⟨terminalLinearExpression_regular _ _, trivial, terminalLinearExpression_regular _ _⟩

theorem additiveAActionRatioExpression_regular (x : Space a) (hq : (C.layout x).1 ≠ 0) :
    (additiveAActionRatioExpression C).RegularAt x :=
  ⟨additiveAActionLengthExpression_regular C x, terminalLinearExpression_regular _ _,
    by rwa [additiveAActionInnerExpression_eval]⟩

end Hilbert16.RawPackets
