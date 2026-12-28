import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
/-! # The actual first endpoint output as a regular graph coordinate -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

def AdditiveAFirstEndpointStateGraphAt (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (sequence : ℕ → Space a) : Prop :=
  ∃ pieces : Bool → AdditiveAEndpointPiece S,
    (∀ right, (pieces right).Realizes C A right sequence) ∧
    IsOpen (additiveACompositionDomain C Q A pieces) ∧
    (∀ᶠ n in Filter.atTop, sequence n ∈ additiveACompositionDomain C Q A pieces) ∧
    TerminalTransferStateGraph (additiveAExtendedEndpointGraph C A hA)
      (additiveACompositionDomain C Q A pieces) (additiveAComposedEntry C A pieces) sequence ∧
    (∀ x ∈ additiveACompositionDomain C Q A pieces,
      additiveAComposedEntry C A pieces x = additiveAMiddleInput C A x ∧
      additiveAComposedMiddleArguments C Q A pieces x = additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x) ∧
      additiveAComposedMiddle C Q A pieces x = additiveAMiddleOutput C A x ∧
      additiveAComposedTransfer C Q A pieces x = K.transfer x) ∧
    ∀ word x, x ∈ additiveACompositionDomain C Q A pieces →
      independentJet word (additiveAComposedTransfer C Q A pieces) x = independentJet word K.transfer x

/-- The actual first endpoint transfer becomes a new state coordinate on
one regular graph. The SAME original source, cut, endpoint pieces, open
composition identity and all old kernel jets are retained.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem additiveA_first_state_graph_from_transfer (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (sequence : ℕ → Space a)
    (transfer : AdditiveAFirstEndpointTransferGraphAt C Q A hA sequence) :
    AdditiveAFirstEndpointStateGraphAt C Q A hA sequence := by
  obtain ⟨pieces, hpieces, hopen, htail, graph, hid, hjets⟩ := transfer
  refine ⟨pieces, hpieces, hopen, htail, ?_, hid, hjets⟩
  apply terminal_transfer_state_graph (additiveAExtendedEndpointGraph C A hA)
    (additiveAExtendedEndpointPartials C Fin.elim0 A)
    (fun z hz i j => additiveAExtendedEndpointBranchJet_regular C Fin.elim0 A hA [i] j hz)
    (fun x hx i j => additiveAExtendedEndpointPartials_derivative C Fin.elim0 A hA i j hx)
    (additiveACompositionDomain C Q A pieces) (fun _ hx => hx.1.1) _ sequence graph

end Hilbert16.RawPackets
