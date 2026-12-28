import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAuxiliarySelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeCallAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeIndependentRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeOrdinaryRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeCone
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedLayout
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The original divergent shifted source supplies its own independent call room -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryLargeSource D limit)

namespace MixedBoundaryLargeSource

def MiddleCallRoom : Prop :=
  ∃ Q : MixedBoundaryLargeAuxiliary F,
    (∀ n, sequence (F.index (Q.subsequence n)) ∈ F.commonDomain) ∧
    Nonempty (LargeTerminalCallRoom F.middleCall
      (fun n => F.middleAnchor (sequence (F.index (Q.subsequence n)))))

/-- The actual normalized auxiliary tail is selected first; the ordinary
selection and every independent clock constraint use the IDENTICAL source,
cut, library and old domain. Source: 10-terminal.tex:973–1029;
11-counting.tex:724–778,838–871. -/
theorem actual_middle_call_room (admitted : ∀ n, sequence n ∈ K.domain) : F.MiddleCallRoom := by
  obtain ⟨Q⟩ := F.auxiliary_exists admitted
  obtain ⟨cone⟩ := mixed_undamped_slope_cone_exists F.source
  obtain ⟨σ,hσ,ξ,ε,hε,hconv,htail,hball⟩ := F.actual_ordinary_room Q cone admitted
  let Q' := Q.reindex σ hσ
  have tail (n : ℕ) : sequence (F.index (Q'.subsequence n)) ∈ F.commonDomain := htail n
  exact ⟨Q',tail,F.middle_independent_room Q' cone (fun n => (tail n).1.2) ξ ε hε hconv hball⟩

theorem middleCall_sources : PrimitiveLibraryChartCohortSources F.middleCall.primitive.library :=
  F.source.primitive_sources

end MixedBoundaryLargeSource
end Hilbert16.RawPackets
