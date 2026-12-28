import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalFirstStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
/-! # Actual middle argument graphs at the original additive caller -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

def AdditiveAMiddleArgumentGraphAt (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (sequence : ℕ → Space a) : Prop :=
  ∃ pieces : Bool → AdditiveAEndpointPiece S,
    (∀ right, (pieces right).Realizes C A right sequence) ∧
    IsOpen (additiveACompositionDomain C Q A pieces) ∧
    (∀ᶠ n in Filter.atTop, sequence n ∈ additiveACompositionDomain C Q A pieces) ∧
    AdditiveAMiddleArgumentGraph C Q A hA (additiveACompositionDomain C Q A pieces)
      (additiveAComposedEntry C A pieces) sequence ∧
    (∀ x ∈ additiveACompositionDomain C Q A pieces,
      additiveAComposedEntry C A pieces x = additiveAMiddleInput C A x ∧
      additiveAComposedMiddleArguments C Q A pieces x = additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x) ∧
      additiveAComposedMiddle C Q A pieces x = additiveAMiddleOutput C A x ∧
      additiveAComposedTransfer C Q A pieces x = K.transfer x) ∧
    ∀ word x, x ∈ additiveACompositionDomain C Q A pieces →
      independentJet word (additiveAComposedTransfer C Q A pieces) x = independentJet word K.transfer x

/-- The original endpoint composition produces the middle argument
expressions and their positive-ratio graph without a new source or state
premise. The chosen source, open domain and old transfer identities agree.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem additiveA_middle_argument_graph_from_first_state (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (sequence : ℕ → Space a)
    (state : AdditiveAFirstEndpointStateGraphAt C Q A hA sequence) :
    AdditiveAMiddleArgumentGraphAt C Q A hA sequence := by
  obtain ⟨pieces, hpieces, hopen, htail, graph, hid, hjets⟩ := state
  refine ⟨pieces, hpieces, hopen, htail, ?_, hid, hjets⟩
  apply additiveA_middle_argument_graph_from_state C Q A hA (additiveACompositionDomain C Q A pieces)
    (fun _ hx => hx.1.1) _ sequence graph
  intro x hx
  rw [(hid x hx).1]
  exact hx.1.2

end Hilbert16.RawPackets
