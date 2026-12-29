import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.NestedGraphJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LocalRegularGraphExtension
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.GeneralGraphFlattening
/-! # Finite source-backed transfer expressions on one regular graph -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.Graphs
open scoped Topology

theorem terminalLocalGraphExtension_flatten {a d r : ℕ} (G : RegularGraph a d)
    (f : Fin r → CallFreeTerminalExpression (a + d))
    (U : Set (Space a)) (hU : IsOpen U) (hsub : U ⊆ G.base)
    (hf : ∀ x ∈ U, ∀ j, (f j).RegularAt (Fin.append x (G.branch x))) (x : Space a) :
    terminalFlattenCoordinates a d r (Fin.append x ((terminalLocalGraphExtension G f U hU hsub hf).branch x)) =
      terminalGraphLift f (terminalBranchLift G.branch x) := by
  rw [terminalLocalGraphExtension_branch, terminalFlattenCoordinates_append]
  rfl

end Hilbert16.RawPackets
