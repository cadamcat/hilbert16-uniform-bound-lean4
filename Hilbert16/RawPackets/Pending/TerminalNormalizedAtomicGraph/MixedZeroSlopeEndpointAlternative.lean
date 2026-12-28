import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.Terminal.Boundary.KernelJetRewriting
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedOriginalCompositionData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPositiveReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedResidualSlope
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointSources
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual broad endpoint sources in the remaining undamped alternatives -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def MixedUndampedZeroEndpointSourceData {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a) (limit : Space a) : Prop :=
  (∃ (rates : MixedUndampedSlopeData S 0) (V : MixedUndampedInteriorCenter C sequence)
      (U : MixedUndampedPreparedSource C V limit 0 rates),
    Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, mixedUndampedMiddleArguments (S := S) C U.cut (sequence (V.subsequence n)) ∈
      U.source.room.kernel.domain) ∧ U.WholeMiddle ∧ U.MiddleCallRoom ∧ Nonempty (MixedZeroSlopeEndpointData U)) ∨
  (∃ r : ℝ, 0 < r ∧ Tendsto
    (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r) ∧
    ((∃ j, S.left.rate r j = 0) ∨ ∃ j, S.right.rate r j = 0))

/-- Original composition data resolve positive proper slopes and
construct both zero-slope endpoint sources on the same actual working
paths and middle source. Only the positive zero-rate alternative remains
outside these constructions. Source: 10-terminal.tex:890–945,973–1029;
11-counting.tex:724–789,838–871. -/
theorem mixed_undamped_zero_endpoint_source_alternative
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    {sequence : ℕ → Space a} {limit : Space a}
    (admitted : ∀ n, sequence n ∈ K.domain)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (data : MixedUndampedOriginalCompositionData C sequence limit)
    (words : Finset (List (Fin a))) :
    (∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j) (kernelBoundaryGraphSequence B))) ∨
    MixedUndampedZeroEndpointSourceData C sequence limit := by
  obtain ⟨r,hr,ratio,hdata⟩ := data
  rcases hdata with ⟨rates,V,U,ha,whole,calls,endpoints,composition⟩ | boundary
  · by_cases hz : r = 0
    · subst r
      exact Or.inr (Or.inl ⟨rates,V,U,ratio,ha,whole,calls,
        mixed_zero_slope_actual_endpoint_sources U admitted working calls⟩)
    · have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
      exact Or.inl (mixed_undamped_actual_positive_reduction U whole (composition hp) words)
  · exact Or.inr (Or.inr ⟨r,boundary.1,ratio,boundary.2⟩)

end Hilbert16.RawPackets
