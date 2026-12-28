import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.Graphs.FiniteJetGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAExtendedEndpointGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArgumentGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleStateGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.CallFreeLift
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.FiniteBlockLinearMaps
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceCallGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceOutputStateGraph
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Constructing the middle output state from the same actual source call -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)
  {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
  (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))

/-- The actual middle call gives its output state and full old jets on
the SAME normalization and open base. Earlier first-state, ratio and
argument graph identities are retained at their actual chosen values.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778,838–871. -/
theorem additiveA_middle_state_graph_from_call (A : ℝ) (hA : 1 < A)
    (U : Set (Space a)) (value output : Space a → ℝ) (sequence : ℕ → Space a)
    (graph : AdditiveAMiddleCallGraph C Q A hA U value output sequence) :
    AdditiveAMiddleStateGraph C Q A hA U value output sequence := by
  obtain ⟨r, calls, f, G, P, E, H, args, jet, hbase, hbranch, hamb, hE, hP, hHreg, hH,
    hstate, hratio, hpositive, hargreg, hargdomain, hargs, hjetreg, hjets, sources, regimes, callgraph⟩ := graph
  exact ⟨r, calls, f, G, P, E, H, args, jet, hbase, hbranch, hamb, hE, hP, hHreg, hH,
    hstate, hratio, hpositive, hargreg, hargdomain, hargs, hjetreg, hjets, sources, regimes,
    terminal_source_output_state_graph G P Q.call args output sequence callgraph⟩

end Hilbert16.RawPackets
