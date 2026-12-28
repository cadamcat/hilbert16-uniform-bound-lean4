import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LinearCallFreePullback
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedAuxiliaryGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedLinearPullbackCompatibility
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalFirstEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalProfileExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalRatioGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSmallExponential
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedSourceLinearPullbackCompatibility
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualExpressions
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Linear substitution preserves the independent reciprocal-cut formulas -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

theorem mixedReciprocalRatios_linearCompatible :
    ∀ j, linearPullbackCompatible (mixedReciprocalRatios C j) := by
  intro j
  fin_cases j <;> exact ⟨terminalLinearExpression_linearCompatible _,
    terminalLinearExpression_linearCompatible _⟩

theorem mixedReciprocalRatios_regular_of_nonzero (x : Space a)
    (hL : (C.layout x).1 ≠ 0) (hW : (C.layout x).2.1 ≠ 0) :
    ∀ j, (mixedReciprocalRatios C j).RegularAt x := by
  intro j
  fin_cases j
  · exact ⟨terminalLinearExpression_regular _ _,terminalLinearExpression_regular _ _,
      (mixedSecondClockExpression_eval C x).trans_ne hW⟩
  · exact ⟨terminalLinearExpression_regular _ _,terminalLinearExpression_regular _ _,
      (mixedLengthExpression_eval C x).trans_ne hL⟩

theorem mixedReciprocalProfileExpression_linearCompatible (A : ℝ) (R : MixedRateList)
    (j : Fin R.count) (opposite : Bool) (e : CallFreeTerminalExpression a)
    (he : linearPullbackCompatible e) :
    linearPullbackCompatible (mixedReciprocalProfileExpression C A R j opposite e) :=
  ⟨liftCallFreeTerminal_linearCompatible (Fin.castAddEmb 2) e he,trivial⟩

/-- The reciprocal-cut endpoint formula keeps its independent incoming
state and every old coefficient under any linear coordinate change.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixedReciprocalEndpointExpressions_linearCompatible (A : ℝ) (left : Bool)
    (v : CallFreeTerminalExpression (a+2)) (hv : linearPullbackCompatible v) :
    ∀ j, linearPullbackCompatible (mixedReciprocalEndpointExpressions C A left v j) := by
  intro j
  apply terminalLinearCombination_linearCompatible
  apply mixedExpressionPack_linearCompatible
  · exact ⟨trivial,trivial,trivial⟩
  · exact ⟨trivial,trivial,trivial⟩
  · intro j
    cases left
    · exact mixedReciprocalProfileExpression_linearCompatible C A _ j true _
        (terminalLinearExpression_linearCompatible _)
    · exact liftCallFreeTerminal_linearCompatible (Fin.castAddEmb 2) _
        (terminalLinearExpression_linearCompatible _)
  · intro j
    cases left
    · exact liftCallFreeTerminal_linearCompatible (Fin.castAddEmb 2) _
        (terminalLinearExpression_linearCompatible _)
    · exact mixedReciprocalProfileExpression_linearCompatible C A _ j true _
        (terminalLinearExpression_linearCompatible _)
  · exact hv
  · exact fun _ => liftCallFreeTerminal_linearCompatible (Fin.castAddEmb 2) _
      (terminalLinearExpression_linearCompatible _)

theorem mixedReciprocalFirstEndpointExpressions_linearCompatible (A : ℝ) :
    ∀ j, linearPullbackCompatible (mixedReciprocalFirstEndpointExpressions C A j) :=
  mixedReciprocalEndpointExpressions_linearCompatible C A true _
    (liftCallFreeTerminal_linearCompatible (Fin.castAddEmb 2) _
      (terminalLinearExpression_linearCompatible _))

end Hilbert16.RawPackets
