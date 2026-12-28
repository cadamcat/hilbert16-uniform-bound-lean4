import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointValues
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteWholeMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerEndpointOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
/-! # Actual ordinary shifted endpoints retain the same independent source chamber -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryFiniteSource D limit}

namespace MixedBoundaryFiniteCall

def EndpointOperations (B : MixedBoundaryFiniteCall F) : Prop :=
  ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ O : Bool → MixedFiniteFlowOperation D.referenceCertificate,
    (∀ left,
      (D.referenceCertificate.layout (O left).operation.center).1 = B.cut*(F.normalization.scale : ℝ) ∧
      (D.referenceCertificate.layout (O left).operation.center).2.1 = 0 ∧
      Tendsto (fun n => F.actualEndpointArguments B.cut left
        (sequence (F.index (B.subsequence (σ n))))) atTop (𝓝 (O left).operation.center) ∧
      (∀ x ∈ K.domain, F.shift B.cut x ∈ Icc (0 : ℝ) 1 →
        F.actualEndpointArguments B.cut left x ∈ ball (O left).operation.center (2*(O left).operation.radius) →
        (O left).operation.value (F.actualEndpointArguments B.cut left x) =
          K.solution x (mixedEndpointTime (F.shift B.cut x) left 1)) ∧
      Tendsto (fun n => K.solution (sequence (F.index (B.subsequence (σ n))))
        (mixedEndpointTime (F.shift B.cut (sequence (F.index (B.subsequence (σ n))))) left 1))
        atTop (𝓝 ((O left).operation.value (O left).operation.center))) ∧
    Nonempty (LargeTerminalCallRoom F.source.call
      (fun n => F.arguments B.cut (sequence (F.index (B.subsequence (σ n)))))) ∧
    ∀ᶠ n in atTop, sequence (F.index (B.subsequence (σ n))) ∈ F.commonDomain B.cut ∧
      ∀ left, F.actualEndpointArguments B.cut left (sequence (F.index (B.subsequence (σ n)))) ∈
        ball (O left).operation.center (O left).operation.radius

end MixedBoundaryFiniteCall

/-- The actual old caller constructs both ordinary operations and their
whole independent endpoint identities, on a further subsequence retaining
one SAME source, cut, canonical library, chamber and open middle domain.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789,838–871. -/
theorem mixed_boundary_finite_actual_endpoint_operations (B : MixedBoundaryFiniteCall F)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (whole : B.WholeMiddle) : B.EndpointOperations := by
  obtain ⟨σ,hσ,O,hconv,hball⟩ := B.endpoint_operations working admitted large
  refine ⟨σ,hσ,O,?_,?_,?_⟩
  · intro left
    obtain ⟨hL,hW⟩ := F.endpoint_center_clocks B.cut left admitted large
      (B.subsequence ∘ σ) (B.strictMono.comp hσ) (O left).operation.center (hconv left)
    refine ⟨hL,hW,hconv left,fun x hx hδ hb => F.endpoint_value (O left) B.cut left hx hδ hb,?_⟩
    have hvalue := ((O left).operation.analytic _
      (mem_ball_self (by linarith [(O left).operation.radius_positive]))).continuousAt.tendsto.comp (hconv left)
    apply hvalue.congr'
    filter_upwards [hσ.tendsto_atTop.eventually (B.strictMono.tendsto_atTop.eventually
      (F.endpoint_shifts B.cut_positive.le admitted large))] with n hn
    exact F.endpoint_value (O left) B.cut left (admitted _) hn
      (ball_subset_ball (by linarith [(O left).operation.radius_positive]) (hball n left))
  · exact B.independent_room.map fun room => mixedIntegerCallRoomSubsequence F.source
      (fun n => F.arguments B.cut (sequence (F.index (B.subsequence n)))) room σ hσ.tendsto_atTop
  · filter_upwards [hσ.tendsto_atTop.eventually whole.2.2.1] with n hn
    exact ⟨hn,hball n⟩

end Hilbert16.RawPackets
