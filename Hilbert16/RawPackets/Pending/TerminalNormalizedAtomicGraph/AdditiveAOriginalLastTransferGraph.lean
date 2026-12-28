import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveALastEndpointArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveALastEndpointTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveALastEndpointTransferGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalLastArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
/-! # Actual last transfer at the original additive composition -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

def AdditiveALastEndpointTransferGraphAt (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (sequence : ℕ → Space a) : Prop :=
  ∃ pieces : Bool → AdditiveAEndpointPiece S,
    (∀ right, (pieces right).Realizes C A right sequence) ∧
    IsOpen (additiveACompositionDomain C Q A pieces) ∧
    (∀ᶠ n in Filter.atTop, sequence n ∈ additiveACompositionDomain C Q A pieces) ∧
    AdditiveALastEndpointTransferGraph C Q A hA (additiveACompositionDomain C Q A pieces)
      (additiveAComposedEntry C A pieces) (additiveAComposedMiddle C Q A pieces) (pieces (!additiveAFirstEndpoint S)) sequence ∧
    (∀ x ∈ additiveACompositionDomain C Q A pieces,
      additiveAComposedEntry C A pieces x = additiveAMiddleInput C A x ∧
      additiveAComposedMiddleArguments C Q A pieces x = additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x) ∧
      additiveAComposedMiddle C Q A pieces x = additiveAMiddleOutput C A x ∧
      additiveAComposedTransfer C Q A pieces x = K.transfer x) ∧
    ∀ word x, x ∈ additiveACompositionDomain C Q A pieces →
      independentJet word (additiveAComposedTransfer C Q A pieces) x = independentJet word K.transfer x

/-- The actual original pieces and their common open domain supply the
last finite operation or same-source call, with every old transfer jet.
All first, middle and last independent graph restrictions stay linked.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871. -/
theorem additiveA_last_transfer_graph_from_argument_graph (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (sequence : ℕ → Space a)
    (arguments : AdditiveALastEndpointArgumentGraphAt C Q A hA sequence) :
    AdditiveALastEndpointTransferGraphAt C Q A hA sequence := by
  obtain ⟨pieces, hpieces, hopen, htail, graph, hid, hjets⟩ := arguments
  refine ⟨pieces, hpieces, hopen, htail, ?_, hid, hjets⟩
  apply additiveA_last_transfer_from_arguments C Q A hA (additiveACompositionDomain C Q A pieces)
    (additiveAComposedEntry C A pieces) (additiveAComposedMiddle C Q A pieces)
    (pieces (!additiveAFirstEndpoint S)) sequence graph (hpieces _).1 htail
  intro x hx
  exact (hid x hx).2.2.1.trans (additiveAEndpointActionState_ordered C A hA hx.1.1).2.2.1.symm

end Hilbert16.RawPackets
