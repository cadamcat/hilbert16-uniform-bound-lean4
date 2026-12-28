import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieceControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointPieces
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveALastEndpointArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveALastEndpointTransferGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AppendedSourceCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExtendedCallCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArgumentData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointProjection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointTransfer
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointTransferData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.TransferStateGraphDefs
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Completing the last transfer on the same original sequential graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
  (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))

/-- The actual last arguments and normalized endpoint produce the last
finite expression or residual source call. All original middle graphs,
finite equations, branch derivatives and source regimes remain linked.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:742–778,838–871. -/
theorem additiveA_last_transfer_from_arguments (A : ℝ) (hA : 1 < A)
    (U : Set (Space a)) (value output : Space a → ℝ) (piece : AdditiveAEndpointPiece S)
    (sequence : ℕ → Space a)
    (graph : AdditiveALastEndpointArgumentGraph C Q A hA U value output piece sequence)
    (normalized : piece.normalized C A (!additiveAFirstEndpoint S) sequence)
    (htail : ∀ᶠ n in atTop, sequence n ∈ U)
    (hinput : ∀ x ∈ U, output x = additiveAEndpointActionState C A (!additiveAFirstEndpoint S) x 0) :
    AdditiveALastEndpointTransferGraph C Q A hA U value output piece sequence := by
  obtain ⟨r, calls, f, G, P, E, H, args, jet, hbase, hbranch, hamb, hE, hP, hHreg, hH,
    hstate, hratio, hpositive, hargreg, hargdomain, hargs, hjetreg, hjets, sources, regimes, sourcegraph⟩ := graph
  obtain ⟨T, T_E, T_H, T_jet, hTbase, hTbranch, hTamb, hTE, hTP, hTHreg, hTH,
    hTreg, hTout, hTjets, Tsources, Tregimes, stategraph⟩ := sourcegraph
  obtain ⟨R, R_E, R_H, R_jet, hRbase, hRbranch, hRamb, hRE, hRP, hRHreg, hRH,
    hRout, hRreg, hRjets, Rsources, Rregimes, lastdata⟩ := stategraph
  have hbaseR : R.base = U := hRbase.trans (hTbase.trans hbase)
  refine ⟨r, calls, f, G, P, E, H, args, jet, hbase, hbranch, hamb, hE, hP, hHreg, hH,
    hstate, hratio, hpositive, hargreg, hargdomain, hargs, hjetreg, hjets, sources, regimes,
    T, T_E, T_H, T_jet, hTbase, hTbranch, hTamb, hTE, hTP, hTHreg, hTH, hTreg, hTout, hTjets,
    Tsources, Tregimes, R, R_E, R_H, R_jet, hRbase, hRbranch, hRamb, hRE, hRP, hRHreg, hRH,
    hRout, hRreg, hRjets, Rsources, Rregimes, ?_⟩
  apply additiveA_last_endpoint_transfer C A (!additiveAFirstEndpoint S) piece R _ R_E hRE hRP R_H hRHreg
    (fun x hx => hRH x (by rwa [← hRbase]))
    (additiveALastOriginalEmbedding a r Q.call.argumentCount) _ output sequence lastdata Rsources Rregimes normalized
  · exact htail.mono fun n hn => (hbaseR.symm ▸ hn)
  · exact fun x hx => hinput x (hbaseR ▸ hx)

end Hilbert16.RawPackets
