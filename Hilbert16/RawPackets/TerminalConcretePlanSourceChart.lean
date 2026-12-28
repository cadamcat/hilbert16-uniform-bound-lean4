import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.RawPackets.ConcreteSourceAtomicNormalization
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart
import Hilbert16.RawPackets.PrimitiveLibraryConcretePlanSources
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.TerminalConcreteSourceDivergentGraph
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Terminal charts retaining concrete provenance on their selected libraries -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.RawPacketCovers

/-- Choose the exact normalized graph, its atomic presentation and its chart
while retaining concrete plan provenance on those same call libraries. Each
map and derivative word keeps its own original dispersal before restriction.
Source: 04-calculus.tex:95–158,245–313; 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–778,838–871; 02-flags.tex:92–188. -/
theorem terminal_forward_source_frame_chart_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a+n+extra)) (hzero : ∀ q, sequence q ∈ G.zeros)
    (hcorner : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)) :
    ∃ N : NormalizedTerminalAtomicGraph G sequence,
      ∃ H : AtomicFrameChart N.presentation,
        H.roomFree = H.coordinates.freeDomain ∧
        Hilbert16.LocalElimination.ForwardFreeSet H.signature H.point H.roomFree ∧
        ∀ j, PrimitiveLibraryForwardPlanSources (N.graph.call j).primitive.library := by
  obtain ⟨T, regimes, sources⟩ :=
    terminal_forward_source_divergent_graph_exists E G sequence hzero hcorner
  obtain ⟨N, concrete⟩ :=
    terminal_atomic_normalization_of_forward_plan_graph G sequence hzero T regimes sources
  obtain ⟨H, room, coverage⟩ :=
    normalized_atomic_graph_frame_chart_with_forwardFreeSet N hzero
  exact ⟨N, H, room, coverage, concrete⟩

theorem terminal_concrete_source_frame_chart_exists
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a+n+extra)) (hzero : ∀ q, sequence q ∈ G.zeros)
    (hcorner : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)) :
    ∃ N : NormalizedTerminalAtomicGraph G sequence,
      ∃ H : AtomicFrameChart N.presentation,
        ∀ j, PrimitiveLibraryConcretePlanSources (N.graph.call j).primitive.library := by
  obtain ⟨N, H, _, _, sources⟩ := terminal_forward_source_frame_chart_exists E G sequence hzero hcorner
  exact ⟨N, H, fun j => (sources j).concretePlans⟩

#print axioms terminal_forward_source_frame_chart_exists

end Hilbert16.RawPackets
