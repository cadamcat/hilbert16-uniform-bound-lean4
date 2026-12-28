import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitGraphDerivative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerEndpointOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerGraphRegularity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerOrdinaryComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripOperation
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Exact finite original layer jets on the same normalized source graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-- The original full-transfer identity supplies every requested old
independent derivative on one finite explicit regular graph. The actual
source and all three ordinary argument rooms are retained before the old
variables are differentiated. Source: 10-terminal.tex:890–945;
11-counting.tex:742–778. -/
def layerRectifiedKernelRewriting {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) {η : Space S.ordinaryDimension}
    {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
    {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ} (R : LayerRectifiedFieldRoom S η W V)
    (Q : LayerRectifiedSource R) (v A : ℝ) (hA : 0 < A)
    (op : Bool → BoundedAnalyticOperation
      (1 + (S.left.count + (S.right.count + (1 + S.ordinaryDimension)))))
    (B : BoundedAnalyticOperation (S.ordinaryDimension + 2))
    (identities : ∀ x ∈ layerRectifiedOrdinaryDomain C R Q v A op B,
      layerRectifiedCompositeArguments C R v A (op true) x = layerRectifiedArguments C R v A x ∧
      layerStripStateArguments C A false x
        (layerRectifiedOrdinaryMiddle C R Q v A (op true) B x) =
          layerStripOrdinaryArguments C A false x ∧
      K.transfer x = layerRectifiedOrdinaryTransfer C R Q v A op B x)
    (words : Finset (List (Fin a))) : KernelJetRewriting K words :=
  terminalExplicitKernelJetRewriting K words (layerRectifiedOrdinaryDomain C R Q v A op B)
    (layerRectifiedOrdinaryDomain_open C R Q v A hA op B) (fun _ hx => hx.1.1.1.1.1)
    (layerRectifiedSourceExpressions C v A (op true))
    (fun x hx => layerRectifiedSourceGraph_regular C R Q v A op B x hx)
    (layerRectifiedGraphCalls (a := a) Q)
    (fun x hx => layerRectifiedSourceGraph_admitted C R Q v A op B x hx (identities x hx).1)
    (layerGraphTransferExpression C Q A op B)
    (fun x hx => layerGraphTransferExpression_regular C R Q v A op B x hx
      (identities x hx).1 (identities x hx).2.1)
    (fun x hx => (identities x hx).2.2.trans (layerGraphTransferExpression_eval C Q v A op B x).symm)

end Hilbert16.RawPackets
