import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalFirstEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionStateDerivatives
/-! # The actual first endpoint argument vector as a regular triangular graph -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs Hilbert16.MatchingSystems

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)

def mixedReciprocalFirstArgumentGraph (A : ℝ) : RegularGraph a (2+a) :=
  terminalExpressionGraphExtension (mixedReciprocalRatioGraph C)
    (mixedReciprocalFirstEndpointExpressions C A)
    (fun z _ j => mixedReciprocalFirstEndpointExpressions_regular C A z j)

theorem mixedReciprocalFirstArgumentGraph_branch (A : ℝ) {x : Space a} (hx : x ∈ K.domain) :
    (mixedReciprocalFirstArgumentGraph C A).branch x =
      Fin.append ((mixedReciprocalRatioGraph C).branch x) (mixedDampedEndpointArguments C A true x) := by
  rw [mixedReciprocalFirstArgumentGraph,terminalExpressionGraphExtension_branch]
  apply congrArg (Fin.append ((mixedReciprocalRatioGraph C).branch x))
  exact mixedReciprocalFirstEndpointExpressions_eval C A hx

def mixedReciprocalFirstArgumentEquations (A : ℝ) :=
  terminalStateEquationExpressions (mixedReciprocalRatioEquations C)
    (mixedReciprocalFirstEndpointExpressions C A)

theorem mixedReciprocalFirstArgumentEquations_finite (A : ℝ)
    {z : Space (a+(2+a))} (hz : z ∈ (mixedReciprocalFirstArgumentGraph C A).ambient) :
    ∀ j, (mixedReciprocalFirstArgumentEquations C A j).RegularAt z ∧
      (mixedReciprocalFirstArgumentEquations C A j).eval z =
        (mixedReciprocalFirstArgumentGraph C A).equation z j :=
  terminalStateEquationExpressions_finite (mixedReciprocalRatioGraph C) (mixedReciprocalRatioEquations C)
    (fun _ hy => mixedReciprocalRatioEquations_finite C hy)
    (mixedReciprocalFirstEndpointExpressions C A)
    (fun z _ j => mixedReciprocalFirstEndpointExpressions_regular C A z j) z hz

end Hilbert16.RawPackets
