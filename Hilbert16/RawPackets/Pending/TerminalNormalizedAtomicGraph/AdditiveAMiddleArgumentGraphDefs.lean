import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAOriginalFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAFirstEndpointExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleRatioStateJets
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableFlattenedGraphRooms
/-! # Middle argument graphs retaining the first state and old endpoint coordinates -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.Graphs

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAMiddleOriginalProjection (r : ℕ) :
    Space (a + ((((3 + 2) + r) + 1) + 1)) →L[ℝ] Space (a + (3 + 2)) :=
  (terminalExtensionOldProjection a (3 + 2) r).comp
    ((terminalExtensionOldProjection a ((3 + 2) + r) 1).comp
      (terminalExtensionOldProjection a (((3 + 2) + r) + 1) 1))

end Hilbert16.RawPackets
