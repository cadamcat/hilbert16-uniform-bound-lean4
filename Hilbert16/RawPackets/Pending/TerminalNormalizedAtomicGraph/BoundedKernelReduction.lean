import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OrdinaryKernelJets
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExpressionRooms
/-! # Exact call-free rewriting of a bounded kernel corner -/

noncomputable section

namespace Hilbert16.RawPackets

open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- The actual enlarged argument sequence of an independent kernel reduction. -/
def kernelBoundaryGraphSequence {a : ℕ} {K : ScalarKernel a}
    {words : Finset (List (Fin a))} {sequence : ℕ → Space a}
    (R : KernelBoundaryReduction K words sequence) :
    ℕ → Space (a + R.rewriting.extra) :=
  fun q => Fin.append (sequence (R.subsequence q))
    (R.rewriting.graph.branch (sequence (R.subsequence q)))

end Hilbert16.RawPackets
