import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFiniteArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointArgumentComponents
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointLocalJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointResidualExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointStateExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointTerminalJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
/-! # Finite old jets of the actual first-endpoint call arguments -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {calls : ℕ} (P : Fin calls → PrimitiveCall (a + (3 + 2)))

theorem additiveAFirstEndpointFiniteJet_eval (A : ℝ) (hA : 1 < A)
    (word : List (Fin a)) (j : Fin (S.ordinaryDimension + S.slow.count + 3 + 1)) :
    ∀ x ∈ additiveAMiddleCutDomain C A,
      (additiveAExtendedEndpointTerminalJet C P A word
        (additiveAExtendedEndpointFiniteExpressions C P A (additiveAFirstEndpoint S)
          (additiveAExtendedOriginalInputExpression C P) j)).eval
            (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
              independentJet word (fun y => additiveAEndpointFiniteArguments C A (additiveAFirstEndpoint S) y j) x := by
  apply additiveAExtendedEndpointTerminalJet_evalOn_eq C P A hA word _ _ (additiveAMiddleCutDomain_open C A) Subset.rfl
  · exact fun x hx => additiveAExtendedEndpointFiniteExpressions_regular C P A hA _ _
      ((additiveAExtendedEndpointGraph C A hA).tied x hx).1 (additiveAExtendedOriginalInputExpression_regular C P _) j
  · exact fun x hx => congrFun (additiveAFirstEndpointFiniteExpressions_eval C P A hA hx) j

theorem additiveAFirstEndpointFastJet_eval (A : ℝ) (hA : 1 < A)
    (word : List (Fin a)) (j : Fin ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) :
    ∀ x ∈ additiveAMiddleCutDomain C A,
      (additiveAExtendedEndpointTerminalJet C P A word
        (additiveAExtendedEndpointFastExpressions C P A (additiveAFirstEndpoint S)
          (additiveAExtendedOriginalInputExpression C P) j)).eval
            (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
              independentJet word (fun y => additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) y j) x := by
  apply additiveAExtendedEndpointTerminalJet_evalOn_eq C P A hA word _ _ (additiveAMiddleCutDomain_open C A) Subset.rfl
  · exact fun x hx => additiveAExtendedEndpointFastExpressions_branch_regular C P A hA _ _ hx
      (additiveAExtendedOriginalInputExpression_regular C P _) j
  · exact fun x hx => congrFun (additiveAFirstEndpointFastExpressions_eval C P A hA hx) j

/-- Actual residual arguments and every finite old derivative use the
chosen fast operation on its admitted open domain. The endpoint clock
divisor is positive there by the original action-interval construction.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem additiveAFirstEndpointResidualJet_eval (A : ℝ) (hA : 1 < A) (D : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1))
    (word : List (Fin a)) (j : Fin (((S.ordinaryDimension + S.slow.count + 2) + 1) + 1 + 1))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hop : ∀ x ∈ U, additiveAEndpointFastArguments C A (additiveAFirstEndpoint S) x ∈ Metric.ball op.center op.radius) :
    ∀ x ∈ U, (additiveAExtendedEndpointTerminalJet C P A word
      (additiveAExtendedEndpointResidualExpressions C P A (additiveAFirstEndpoint S) D op
        (additiveAExtendedOriginalInputExpression C P) j)).eval
          (Fin.append x ((additiveAExtendedEndpointGraph C A hA).branch x)) =
            independentJet word (fun y => additiveAEndpointOrdinaryResidualArguments C A (additiveAFirstEndpoint S) D op y j) x := by
  apply additiveAExtendedEndpointTerminalJet_evalOn_eq C P A hA word _ U hU hsub
  · intro x hx
    apply additiveAExtendedEndpointResidualExpressions_regular C P A hA _ D op _
      ((additiveAExtendedEndpointGraph C A hA).tied x (hsub hx)).1
      (additiveAExtendedOriginalInputExpression_regular C P _) ?_ ?_ j
    · rw [additiveAExtendedEndpointClockExpression_eval C P A hA _ (hsub hx)]
      exact (additiveAEndpointActionLength_positive C A hA _ (hsub hx)).ne'
    · rw [additiveAFirstEndpointFastExpressions_eval C P A hA (hsub hx)]
      exact hop x hx
  · exact fun x hx => congrFun (additiveAFirstEndpointResidualExpressions_eval C P A hA D op (hsub hx)) j

end Hilbert16.RawPackets
