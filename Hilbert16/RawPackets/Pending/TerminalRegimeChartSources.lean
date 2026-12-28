import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
/-! # Terminal regime selection with the primitive chart sources retained -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Hilbert16.Blueprint Hilbert16.RawPacketCovers

/-- Choose the divergent graph, atomic presentation and chart together with
the concrete sources of the actual large-clock call inputs. Their raw
determinations and response recipes belong to packets on the original
canonical arrays, rather than being recovered from abstract realizations.
Each input and derivative word has its own initial chart room; finite
intersections and subsequent working requests may shrink it further.
Source: 11-counting.tex:838–871, especially 864–871;
04-calculus.tex:95–122; 10-terminal.tex:848–858;
02-flags.tex:92–188. -/
theorem terminal_regime_frame_chart_with_forward {a n m extra : ℕ}
    {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (hzero : ∀ q, sequence q ∈ G.zeros)
    (hcorner : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)) :
    ∃ T : DivergentTerminalGraph G sequence, ∃ A : TerminalAtomicPresentation T,
      ∃ H : AtomicFrameChart A, H.roomFree = H.coordinates.freeDomain ∧ H.ForwardRoom := by
  obtain ⟨N⟩ := terminal_normalized_atomic_graph_exists
    additiveB_finite_ratio_source_reduction E G sequence hzero hcorner
  exact ⟨N.graph, N.presentation, normalized_atomic_graph_frame_chart_with_forward N hzero⟩

/-- Retain the chart sources in the selected divergent terminal regime. -/
theorem terminal_regime_frame_chart_with_chartSources {a n m extra : ℕ}
    {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (hzero : ∀ q, sequence q ∈ G.zeros)
    (hcorner : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)) :
    ∃ T : DivergentTerminalGraph G sequence, ∃ A : TerminalAtomicPresentation T,
      Nonempty (AtomicFrameChart A) := by
  obtain ⟨T, A, H, _, _⟩ := terminal_regime_frame_chart_with_forward E G sequence hzero hcorner
  exact ⟨T, A, ⟨H⟩⟩

end Hilbert16.RawPackets
