import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.PacketDesign.Pending.IndependentJetCongr
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryActualNormalization
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteWholeFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Every old independent path and jet agrees with the same-source three-stage formula -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryFiniteSource D limit)

namespace MixedBoundaryFiniteSource

/-- Broad old paths identify all successive arguments and the middle
state, without admission to the numerical reference kernel.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem series_path (A : ℝ) (hA : 0 ≤ A)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) {x : Space a}
    (hx : x ∈ F.seriesDomain A O) :
    F.seriesArguments A O x = F.arguments A x ∧
      F.seriesMiddle A O x = K.solution x (1-F.shift A x) ∧
      F.lastArguments A O x = F.actualEndpointArguments A false x := by
  obtain ⟨hL,hW,he,hh,hη⟩ := D.reference_bounds hx.1
  have hi : K.solution x 0 = (D.referenceCertificate.layout (D.referencePoint x)).2.2.2.2.1 := by
    rw [D.reference_layout]
    exact (K.solution_initial x hx.1).trans (C.input_identity x hx.1)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => K.solution x u-D.spec.stateCenter)
      (mixedFiniteField D.spec (D.referenceCertificate.layout (D.referencePoint x),t,
        K.solution x t-D.spec.stateCenter)) t := by
    intro t ht
    rw [D.reference_layout]
    exact (D.original_path hx.1 t ht).1
  have h := mixed_integer_series_source_path D.referenceCertificate F.fieldRoom F.normalization F.source
    D.bounded_rates rfl A hA O (D.referencePoint x) hx.2.1 hW he hh hη
      (K.solution x) hi hd (C.trajectory_room x hx.1)
  have ha : F.seriesArguments A O x = F.stateArguments A x (K.solution x (F.shift A x)) := by
    simpa only [D.reference_layout] using! h.1
  refine ⟨ha.trans (F.stateArguments_actual A x),?_,?_⟩
  · simpa only [D.reference_layout] using! h.2.1
  · simpa only [D.reference_layout] using! h.2.2

/-- The full formula is the old transfer on an OPEN old independent domain.
All state and coefficient copies are still independent here.
Source: 10-terminal.tex:846–945; 11-counting.tex:742–778. -/
theorem series_identity (A : ℝ) (hA : 0 ≤ A)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) {x : Space a}
    (hx : x ∈ F.seriesDomain A O) : F.seriesTransfer A O x = K.transfer x := by
  obtain ⟨hL,hW,he,hh,hη⟩ := D.reference_bounds hx.1
  have hi : K.solution x 0 = (D.referenceCertificate.layout (D.referencePoint x)).2.2.2.2.1 := by
    rw [D.reference_layout]
    exact (K.solution_initial x hx.1).trans (C.input_identity x hx.1)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => K.solution x u-D.spec.stateCenter)
      (mixedFiniteField D.spec (D.referenceCertificate.layout (D.referencePoint x),t,
        K.solution x t-D.spec.stateCenter)) t := by
    intro t ht
    rw [D.reference_layout]
    exact (D.original_path hx.1 t ht).1
  exact (mixed_integer_series_path_identity D.referenceCertificate F.fieldRoom F.normalization F.source
    D.bounded_rates rfl A hA O (D.referencePoint x) hW he hh hη (K.solution x) hi hd
      (C.trajectory_room x hx.1) hx.2).trans (K.transfer_identity x hx.1).symm

theorem series_old_jets (A : ℝ) (hA : 0 ≤ A)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) (word : List (Fin a))
    {x : Space a} (hx : x ∈ F.seriesDomain A O) :
    independentJet word (F.seriesTransfer A O) x = independentJet word K.transfer x := by
  apply Hilbert16.PacketDesign.independentJet_congr_of_eventuallyEq
  filter_upwards [(F.seriesDomain_open A O).mem_nhds hx] with y hy
  exact F.series_identity A hA O hy

/-- Actual source admission and both original endpoint balls imply the
successive guards of the same open independent composition.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem series_domain_admitted (A : ℝ) (hA : 0 ≤ A)
    (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) {x : Space a}
    (hx : x ∈ K.domain) (hcut : 2*A < F.clock x)
    (hn : F.arguments A x ∈ F.source.room.kernel.domain)
    (hb : ∀ b, F.actualEndpointArguments A b x ∈ ball (O b).operation.center (O b).operation.radius) :
    x ∈ F.seriesDomain A O := by
  obtain ⟨hL,hW,he,hh,hη⟩ := D.reference_bounds hx
  have hi : K.solution x 0 = (D.referenceCertificate.layout (D.referencePoint x)).2.2.2.2.1 := by
    rw [D.reference_layout]
    exact (K.solution_initial x hx).trans (C.input_identity x hx)
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun u => K.solution x u-D.spec.stateCenter)
      (mixedFiniteField D.spec (D.referenceCertificate.layout (D.referencePoint x),t,
        K.solution x t-D.spec.stateCenter)) t := by
    intro t ht
    rw [D.reference_layout]
    exact (D.original_path hx t ht).1
  refine ⟨hx,mixed_integer_series_domain_admitted D.referenceCertificate F.fieldRoom F.normalization F.source
    D.bounded_rates rfl A hA O (D.referencePoint x) hW he hh hη (K.solution x) hi hd
      (C.trajectory_room x hx) ?_ ?_ ?_⟩
  · change 0 < F.normalization.clock (D.referenceCertificate.layout (D.referencePoint x)).1 ∧
      2*A < F.normalization.clock (D.referenceCertificate.layout (D.referencePoint x)).1
    rw [D.reference_layout]
    exact ⟨F.normalization.clock_positive hL,hcut⟩
  · rw [D.reference_layout]
    change F.stateArguments A x (K.solution x (F.shift A x)) ∈ _
    rwa [F.stateArguments_actual]
  · intro b
    simpa only [D.reference_layout] using! hb b

end MixedBoundaryFiniteSource
end Hilbert16.RawPackets
