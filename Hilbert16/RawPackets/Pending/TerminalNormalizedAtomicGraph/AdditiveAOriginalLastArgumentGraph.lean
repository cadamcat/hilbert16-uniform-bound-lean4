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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveALastEndpointArgumentGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveALastEndpointArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleStateGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalMiddleStateGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
/-! # Actual last arguments at the original additive composition -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}

def AdditiveALastEndpointArgumentGraphAt (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (sequence : ℕ → Space a) : Prop :=
  ∃ pieces : Bool → AdditiveAEndpointPiece S,
    (∀ right, (pieces right).Realizes C A right sequence) ∧
    IsOpen (additiveACompositionDomain C Q A pieces) ∧
    (∀ᶠ n in Filter.atTop, sequence n ∈ additiveACompositionDomain C Q A pieces) ∧
    AdditiveALastEndpointArgumentGraph C Q A hA (additiveACompositionDomain C Q A pieces)
      (additiveAComposedEntry C A pieces) (additiveAComposedMiddle C Q A pieces) (pieces (!additiveAFirstEndpoint S)) sequence ∧
    (∀ x ∈ additiveACompositionDomain C Q A pieces,
      additiveAComposedEntry C A pieces x = additiveAMiddleInput C A x ∧
      additiveAComposedMiddleArguments C Q A pieces x = additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x) ∧
      additiveAComposedMiddle C Q A pieces x = additiveAMiddleOutput C A x ∧
      additiveAComposedTransfer C Q A pieces x = K.transfer x) ∧
    ∀ word x, x ∈ additiveACompositionDomain C Q A pieces →
      independentJet word (additiveAComposedTransfer C Q A pieces) x = independentJet word K.transfer x

/-- The existing original composition supplies the last domain on the
SAME pieces and middle state. All last argument jets and independent
source restrictions are produced without a new source or flow premise.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871. -/
theorem additiveA_last_argument_graph_from_middle_state (C : AdditiveACertificate K S)
    {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))
    (A : ℝ) (hA : 1 < A) (sequence : ℕ → Space a)
    (state : AdditiveAMiddleStateGraphAt C Q A hA sequence) :
    AdditiveALastEndpointArgumentGraphAt C Q A hA sequence := by
  obtain ⟨pieces, hpieces, hopen, htail, graph, hid, hjets⟩ := state
  refine ⟨pieces, hpieces, hopen, htail, ?_, hid, hjets⟩
  apply additiveA_last_arguments_from_middle_state C Q A hA (additiveACompositionDomain C Q A pieces)
    (additiveAComposedEntry C A pieces) (additiveAComposedMiddle C Q A pieces)
    (pieces (!additiveAFirstEndpoint S)) sequence graph (fun _ hx => hx.1.1)
  intro x hx
  rw [(hid x hx).2.2.1, ← (additiveAEndpointActionState_ordered C A hA hx.1.1).2.2.1]
  exact additiveACompositionDomain_endpoint C Q A pieces hx (!additiveAFirstEndpoint S)

end Hilbert16.RawPackets
