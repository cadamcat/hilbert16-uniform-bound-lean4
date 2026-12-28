import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryActualNormalization
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFinitePathRestriction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The normalized endpoint operations equal every original independent endpoint path -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryFiniteSource D limit)

namespace MixedBoundaryFiniteSource

/-- Broad independent finite-field uniqueness uses the original path,
without identifying the old kernel with the numerical reference chart.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem endpoint_value (O : MixedFiniteFlowOperation D.referenceCertificate)
    (A : ℝ) (left : Bool) {x : Space a} (hx : x ∈ K.domain)
    (hδ : F.shift A x ∈ Icc (0 : ℝ) 1)
    (hb : F.actualEndpointArguments A left x ∈ ball O.operation.center (2*O.operation.radius)) :
    O.operation.value (F.actualEndpointArguments A left x) =
      K.solution x (mixedEndpointTime (F.shift A x) left 1) := by
  apply O.path_restriction_identity (D.referencePoint x) (F.shift A x) left hδ (K.solution x) ?_ hb
  intro t ht
  rw [D.reference_layout]
  exact (D.original_path hx t ht).1

/-- Both limiting endpoint clock coordinates are the actual fixed cut
length and zero second clock, on any further selected actual subsequence.
Source: 10-terminal.tex:890–945,973–1029. -/
theorem endpoint_center_clocks (A : ℝ) (left : Bool)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (σ : ℕ → ℕ) (hσ : StrictMono σ) (ξ : MixedPoint D.spec)
    (conv : Tendsto (fun n => F.actualEndpointArguments A left (sequence (F.index (σ n))))
      atTop (𝓝 ξ)) :
    (D.referenceCertificate.layout ξ).1 = A*(F.normalization.scale : ℝ) ∧
      (D.referenceCertificate.layout ξ).2.1 = 0 := by
  have hc := D.referenceCertificate.layout.continuous.tendsto ξ |>.comp conv
  have hL : Tendsto (fun n => (D.referenceCertificate.layout
      (F.actualEndpointArguments A left (sequence (F.index (σ n))))).1)
      atTop (𝓝 (A*(F.normalization.scale : ℝ))) := by
    convert (tendsto_const_nhds (x := A*(F.normalization.scale : ℝ))) using 1
    ext n
    rw [actualEndpointArguments,F.endpoint_layout]
    exact F.endpoint_length A (admitted _)
  have hW : Tendsto (fun n => (D.referenceCertificate.layout
      (F.actualEndpointArguments A left (sequence (F.index (σ n))))).2.1)
      atTop (𝓝 0) := by
    simpa only [actualEndpointArguments,F.endpoint_layout,mixedFiniteEndpointParameters]
      using! (F.endpoint_clock_limits large A).2.comp hσ.tendsto_atTop
  exact ⟨tendsto_nhds_unique hc.fst_nhds hL,tendsto_nhds_unique hc.snd_nhds.fst_nhds hW⟩

end MixedBoundaryFiniteSource
end Hilbert16.RawPackets
