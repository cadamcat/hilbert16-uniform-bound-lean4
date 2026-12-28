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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.PrimitiveLibraryChartCohortSources
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Positive proper slopes are resolved by their actual finite graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def MixedUndampedResidualSlopeData {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a) : Prop :=
  ∃ r : ℝ, 0 ≤ r ∧ Tendsto
    (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r) ∧
    (r = 0 ∨ (0 < r ∧ ((∃ j, S.left.rate r j = 0) ∨ ∃ j, S.right.rate r j = 0)))

/-- The original source and composition construction resolve every
positive proper slope. Only a zero limiting slope or an explicit vanishing
rate at a positive boundary slope remains. Source: 10-terminal.tex:890–945;
11-counting.tex:724–778,838–871. -/
theorem mixed_undamped_composition_boundary_alternative
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    {sequence : ℕ → Space a} {limit : Space a}
    (data : MixedUndampedOriginalCompositionData C sequence limit)
    (words : Finset (List (Fin a))) :
    (∃ B : KernelBoundaryReduction K words sequence,
      (∀ j, PrimitiveLibraryChartCohortSources (B.rewriting.call j).primitive.library) ∧
      ∀ j, Nonempty (TerminalCallSequenceRegime (B.rewriting.call j) (kernelBoundaryGraphSequence B))) ∨
      MixedUndampedResidualSlopeData C sequence := by
  obtain ⟨r,hr,ratio,hdata⟩ := data
  rcases hdata with ⟨rates,V,U,ha,whole,calls,endpoints,composition⟩ | boundary
  · by_cases hz : r = 0
    · exact Or.inr ⟨r,hr,ratio,Or.inl hz⟩
    · have hp : 0 < r := lt_of_le_of_ne hr (Ne.symm hz)
      exact Or.inl (mixed_undamped_actual_positive_reduction U whole (composition hp) words)
  · exact Or.inr ⟨r,hr,ratio,Or.inr boundary⟩

end Hilbert16.RawPackets
