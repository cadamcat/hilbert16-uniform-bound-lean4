import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.BoxKernels.StableRoom.Kernel
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionStableField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointOrdinaryResidualArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstFiniteTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstLargeTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalTransferGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableResidualSpec
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # First-endpoint graphs produced from the actual original composition -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalModels
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

theorem additiveA_first_endpoint_transfer_graph (piece : AdditiveAEndpointPiece S)
    (C : AdditiveACertificate K S) (A : ℝ) (hA : 1 < A)
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ additiveAMiddleCutDomain C A)
    (hdom : ∀ x ∈ U, (x, additiveAEndpointActionState C A (additiveAFirstEndpoint S) x 0) ∈
      piece.domain C A (additiveAFirstEndpoint S))
    (sequence : ℕ → Space a) (hbase : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (normalized : piece.normalized C A (additiveAFirstEndpoint S) sequence) :
    TerminalLocalTransferGraph (additiveAExtendedEndpointGraph C A hA) U
      (fun x => piece.value C A (additiveAFirstEndpoint S) (x, K.input x)) sequence := by
  cases piece with
  | finite op =>
      exact additiveA_first_finite_transfer_graph C A hA op U hU hsub (fun x hx => (hdom x hx).2) sequence
  | large center b B Q D op =>
      obtain ⟨_, _, ⟨room⟩⟩ := normalized
      exact additiveA_first_large_transfer_graph C b B Q A hA D op U hU hsub
        (fun x hx => (hdom x hx).1.1.2) (fun x hx => (hdom x hx).2) sequence hbase room

def AdditiveAFirstEndpointTransferGraphAt (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (sequence : ℕ → Space a) : Prop :=
  ∃ pieces : Bool → AdditiveAEndpointPiece S,
    (∀ right, (pieces right).Realizes C A right sequence) ∧
    IsOpen (additiveACompositionDomain C Q A pieces) ∧
    (∀ᶠ n in atTop, sequence n ∈ additiveACompositionDomain C Q A pieces) ∧
    TerminalLocalTransferGraph (additiveAExtendedEndpointGraph C A hA)
      (additiveACompositionDomain C Q A pieces) (additiveAComposedEntry C A pieces) sequence ∧
    (∀ x ∈ additiveACompositionDomain C Q A pieces,
      additiveAComposedEntry C A pieces x = additiveAMiddleInput C A x ∧
      additiveAComposedMiddleArguments C Q A pieces x = additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x) ∧
      additiveAComposedMiddle C Q A pieces x = additiveAMiddleOutput C A x ∧
      additiveAComposedTransfer C Q A pieces x = K.transfer x) ∧
    ∀ word x, x ∈ additiveACompositionDomain C Q A pieces →
      independentJet word (additiveAComposedTransfer C Q A pieces) x = independentJet word K.transfer x

/-- The actual endpoint alternatives and their common open composition
domain determine the first transfer graph, its finite equations, full old
jets and actual source-backed primitive calls.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem additiveA_first_transfer_graph_from_composition (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (sequence : ℕ → Space a)
    (hbase : ∀ n, sequence n ∈ additiveAMiddleCutDomain C A)
    (full : AdditiveAFullCompositionAt C Q A sequence) :
    AdditiveAFirstEndpointTransferGraphAt C Q A hA sequence := by
  obtain ⟨pieces, hpieces, hopen, _, _, _, _, htail, hid, hjets⟩ := full
  refine ⟨pieces, hpieces, hopen, htail, ?_, hid, hjets⟩
  exact additiveA_first_endpoint_transfer_graph (pieces (additiveAFirstEndpoint S)) C A hA
    (additiveACompositionDomain C Q A pieces) hopen (fun _ hx => hx.1.1)
    (fun x hx => additiveACompositionDomain_endpoint C Q A pieces hx (additiveAFirstEndpoint S))
    sequence hbase (hpieces (additiveAFirstEndpoint S)).1

end Hilbert16.RawPackets
