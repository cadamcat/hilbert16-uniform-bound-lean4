import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ExplicitTerminalGraphs
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCompositionIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerGraphExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerGraphRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSourceExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # A regular source-argument graph retaining the original independent variables -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryFiniteSource D limit)

namespace MixedBoundaryFiniteSource

def sourceGraph (A : ℝ) (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) :
    RegularGraph a (MixedIntegerArity D.spec) :=
  terminalExplicitGraph (F.finiteSourceDomain A O) (F.finiteSourceDomain_open A O)
    (F.sourceExpressions A O) (fun _ hx => F.sourceExpressions_regular A O hx)

def sourceGraphPoint (A : ℝ) (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) (x : Space a) :=
  Fin.append x ((F.sourceGraph A O).branch x)

theorem sourceGraph_arguments (A : ℝ) (hA : 0 ≤ A)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) {x : Space a}
    (hx : x ∈ F.finiteSourceDomain A O) :
    (mixedIntegerGraphCall (a := a) F.source).arguments (F.sourceGraphPoint A O x) = F.arguments A x := by
  change (mixedIntegerGraphCall F.source).arguments (Fin.append x
    (terminalExplicitBranch (F.sourceExpressions A O) x)) = _
  rw [mixedIntegerGraphCall_arguments,F.sourceExpressions_eval A O ((C.admitted x).mp hx.1.1).1.ne']
  exact (F.series_path A hA O hx.1).1

/-- Each actual graph call is admitted to the SAME original independent
source kernel. Its library and independent room are not inferred merely
from the equations on the graph. Source: 10-terminal.tex:973–1029. -/
theorem sourceGraph_call_admitted (A : ℝ) (hA : 0 ≤ A)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) {x : Space a}
    (hx : x ∈ F.finiteSourceDomain A O) :
    (mixedIntegerGraphCall (a := a) F.source).arguments (F.sourceGraphPoint A O x) ∈ F.source.room.kernel.domain := by
  change (mixedIntegerGraphCall F.source).arguments (F.sourceGraphPoint A O x) ∈ _
  rw [F.sourceGraph_arguments A hA O hx]
  have hn := hx.1.2.1.2
  change F.seriesArguments A O x ∈ F.source.room.kernel.domain at hn
  rwa [(F.series_path A hA O hx.1).1] at hn

/-- The retained source clock is a literal new graph coordinate.
Source: 10-terminal.tex:890–945; 11-counting.tex:838–871. -/
theorem sourceGraph_clock (A : ℝ) (hA : 0 ≤ A)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) {x : Space a}
    (hx : x ∈ F.finiteSourceDomain A O) :
    F.sourceGraphPoint A O x ((0 : Fin (MixedIntegerArity D.spec)).natAdd a) = F.clock x-2*A := by
  have h := congrFun (F.sourceGraph_arguments A hA O hx) (0 : Fin (MixedIntegerArity D.spec))
  change F.sourceGraphPoint A O x ((0 : Fin (MixedIntegerArity D.spec)).natAdd a) = _ at h
  exact h

end MixedBoundaryFiniteSource
end Hilbert16.RawPackets
