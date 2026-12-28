import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
/-! # Independent slow and initial ordinary arguments as finite expressions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels Hilbert16.MatchingSystems

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAActionSlowExpressions :
    Fin (S.ordinaryDimension + S.slow.count + 2) → CallFreeTerminalExpression a :=
  Fin.append (Fin.append (additiveAActionParameterExpression C) (additiveAActionProfileExpression C))
    ![additiveAActionDeltaExpression C, additiveAActionRatioExpression C]

theorem additiveAActionSlowExpressions_eval (x : Space a) :
    terminalExplicitBranch (additiveAActionSlowExpressions C) x = additiveAActionSlowParameters C x := by
  ext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [terminalExplicitBranch, additiveAActionSlowExpressions, additiveAActionSlowParameters,
        slowActionParameter, Fin.append_left, additiveAActionParameterExpression_eval]
    · simp only [terminalExplicitBranch, additiveAActionSlowExpressions, additiveAActionSlowParameters,
        slowActionParameter, Fin.append_left, Fin.append_right, additiveAActionProfileExpression_eval]
  · simp only [terminalExplicitBranch, additiveAActionSlowExpressions,
      additiveAActionSlowParameters, slowActionParameter, Fin.append_right]
    fin_cases i <;> simp [additiveAActionDeltaExpression_eval, additiveAActionRatioExpression_eval]

theorem additiveAActionSlowExpressions_regular (x : Space a) (hq : (C.layout x).1 ≠ 0) :
    ∀ j, (additiveAActionSlowExpressions C j).RegularAt x := by
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [additiveAActionSlowExpressions, Fin.append_left]
      exact terminalLinearExpression_regular _ _
    · simp only [additiveAActionSlowExpressions, Fin.append_left, Fin.append_right]
      exact terminalLinearExpression_regular _ _
  · fin_cases i
    · simp only [additiveAActionSlowExpressions, Fin.append_right, Matrix.cons_val_zero]
      exact terminalLinearExpression_regular _ _
    · simp only [additiveAActionSlowExpressions, Fin.append_right, Matrix.cons_val_one]
      exact additiveAActionRatioExpression_regular C x hq

def additiveAActionFastExpressions :
    Fin ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1) → CallFreeTerminalExpression a :=
  Fin.snoc (Fin.cons (.inv (additiveAActionLengthExpression C)) (additiveAActionSlowExpressions C))
    (additiveAActionInputExpression C)

theorem additiveAActionFastExpressions_eval (x : Space a) :
    terminalExplicitBranch (additiveAActionFastExpressions C) x = additiveAActionFastArguments C x := by
  change ((fun e : CallFreeTerminalExpression a => e.eval x) ∘ Fin.snoc _ _) = _
  rw [Fin.comp_snoc, Fin.comp_cons]
  simp only [TerminalExpression.eval, additiveAActionLengthExpression_eval, additiveAActionInputExpression_eval]
  change (Fin.snoc (Fin.cons ((additiveAActionLength C x)⁻¹)
    (terminalExplicitBranch (additiveAActionSlowExpressions C) x)) (C.layout x).2.2.2.2.1 :
      Space ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) = _
  rw [additiveAActionSlowExpressions_eval]
  rfl

theorem additiveAActionFastExpressions_regular (x : Space a)
    (hq : (C.layout x).1 ≠ 0) (hT : additiveAActionLength C x ≠ 0) :
    ∀ j, (additiveAActionFastExpressions C j).RegularAt x := by
  intro j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [additiveAActionFastExpressions, Fin.snoc_last]
    exact terminalLinearExpression_regular _ _
  · simp only [additiveAActionFastExpressions, Fin.snoc_castSucc]
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [Fin.cons_zero]
      exact ⟨additiveAActionLengthExpression_regular C x,
        by rwa [additiveAActionLengthExpression_eval]⟩
    · simp only [Fin.cons_succ]
      exact additiveAActionSlowExpressions_regular C x hq k

end Hilbert16.RawPackets
