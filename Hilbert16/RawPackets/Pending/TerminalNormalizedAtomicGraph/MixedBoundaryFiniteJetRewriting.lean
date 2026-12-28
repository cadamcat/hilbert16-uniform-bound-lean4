import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteScalarExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Every original independent jet on the actual shifted source graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryFiniteSource D limit)

namespace MixedBoundaryFiniteSource

/-- The explicit graph compiler differentiates the full old independent
identity before any graph tie, retaining the SAME source kernel and all
requested old jets. Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
def finiteJetRewriting (A : ℝ) (hA : 0 ≤ A)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) (words : Finset (List (Fin a))) :
    KernelJetRewriting K words :=
  terminalExplicitKernelJetRewriting K words (F.finiteSourceDomain A O) (F.finiteSourceDomain_open A O)
    (fun _ hx => hx.1.1) (F.sourceExpressions A O) (fun _ hx => F.sourceExpressions_regular A O hx)
    (mixedIntegerGraphCalls (a := a) F.source) (fun _ hx _ => F.sourceGraph_call_admitted A hA O hx)
    (F.scalarExpression A O) (fun _ hx => F.scalarExpression_regular A hA O hx)
    (fun x hx => ((F.scalarExpression_eval A O ((C.admitted x).mp hx.1.1).1.ne').trans
      (F.series_identity A hA O hx.1)).symm)

theorem finiteJetRewriting_graph (A : ℝ) (hA : 0 ≤ A)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) (words : Finset (List (Fin a))) :
    (F.finiteJetRewriting A hA O words).graph = F.sourceGraph A O := rfl

end MixedBoundaryFiniteSource
end Hilbert16.RawPackets
