import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteBoxes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Broad bounded-clock field rooms from original endpoint coefficient limits -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryLargeSource D limit)

namespace MixedBoundaryLargeSource

theorem endpoint_rates : MixedBoundedWRateData D.spec := by
  refine ⟨(D.zero_rates.zero rfl).1,(D.zero_rates.zero rfl).2,?_,?_⟩
  · intro j hj
    have h : D.spec.fastLower/2 ≤ (D.spec.left.intercept j : ℝ) := by
      simpa only [MixedRateList.rate,mul_zero,add_zero] using (D.zero_rates.fast).1 j hj
    exact_mod_cast (half_pos D.spec.fastLower_positive).trans_le h
  · intro j hj
    have h : D.spec.fastLower/2 ≤ (D.spec.right.intercept j : ℝ) := by
      simpa only [MixedRateList.rate,mul_zero,add_zero] using (D.zero_rates.fast).2 j hj
    exact_mod_cast (half_pos D.spec.fastLower_positive).trans_le h

/-- The coordinate chart erases only clocks; the actual parameter and
initial-state limits retain every independent original coefficient copy.
Source: 10-terminal.tex:846–889,973–1029; 11-counting.tex:724–778. -/
theorem endpoint_parameters (points : ℕ → MixedPoint D.spec) (ξ : MixedPoint D.spec)
    (converges : Tendsto (fun n => (PrimitiveCertificate.mixed D.spec D.referenceCertificate).withoutClocks
      (points n)) atTop (𝓝 ξ))
    (finite : Tendsto (fun n => (D.referenceCertificate.layout (points n)).2.1) atTop (𝓝 F.cut)) :
    Tendsto (fun n => mixedBoundedWParameters D.referenceCertificate (points n)) atTop
      (𝓝 (mixedBoundedWParameter D.spec F.cut (D.referenceCertificate.layout ξ).2.2.1
        (D.referenceCertificate.layout ξ).2.2.2.1 (D.referenceCertificate.layout ξ).2.2.2.2.2)) ∧
    Tendsto (fun n => (D.referenceCertificate.layout (points n)).2.2.2.2.1) atTop
      (𝓝 (D.referenceCertificate.layout ξ).2.2.2.2.1) := by
  let R := D.referenceCertificate
  have htuple : Tendsto (fun n => (R.layout (points n)).2.2) atTop (𝓝 (R.layout ξ).2.2) := by
    simpa only [Function.comp_def,PrimitiveCertificate.withoutClocks,R,ContinuousLinearEquiv.apply_symm_apply]
      using (R.layout.continuous.snd.snd.tendsto ξ).comp converges
  refine ⟨?_,htuple.snd_nhds.snd_nhds.fst_nhds⟩
  apply tendsto_pi_nhds.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [mixedBoundedWParameters,mixedBoundedWParameter,Fin.append_left] using finite
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simpa only [mixedBoundedWParameters,mixedBoundedWParameter,Fin.append_left,Fin.append_right]
          using tendsto_pi_nhds.mp htuple.fst_nhds j
      · simpa only [mixedBoundedWParameters,mixedBoundedWParameter,Fin.append_left,Fin.append_right]
          using tendsto_pi_nhds.mp htuple.snd_nhds.fst_nhds j
    · simpa only [mixedBoundedWParameters,mixedBoundedWParameter,Fin.append_right]
        using tendsto_pi_nhds.mp htuple.snd_nhds.snd_nhds.snd_nhds j

/-- Old coefficient bounds give strict room in the actual analytic field,
recentered at the same middle-state center. Source: 10-terminal.tex:973–1029. -/
theorem endpoint_field_room (ξ : MixedPoint D.spec) (β : ℝ)
    (box : D.referenceCertificate.layout ξ ∈ mixedFiniteParameterBox D.spec 0 0 C.amplitude β C.parameterSlack) :
    Nonempty (MixedBoundedWFieldRoom D.spec F.interior.center
      (mixedBoundedWParameter D.spec F.cut (D.referenceCertificate.layout ξ).2.2.1
        (D.referenceCertificate.layout ξ).2.2.2.1 (D.referenceCertificate.layout ξ).2.2.2.2.2)) := by
  apply mixed_bounded_W_field_room_exists D.spec (endpoint_rates (D := D)) F.interior.center F.cut F.cut_positive.le
  · exact (show ‖(D.referenceCertificate.layout ξ).2.2.1‖ ≤ C.amplitude from
      by simpa only [mem_closedBall,dist_zero_right] using box.1.2.2.1).trans_lt C.amplitude_small
  · exact (show ‖(D.referenceCertificate.layout ξ).2.2.2.1‖ ≤ C.amplitude from
      by simpa only [mem_closedBall,dist_zero_right] using box.1.2.2.2.1).trans_lt C.amplitude_small
  · exact (show ‖(D.referenceCertificate.layout ξ).2.2.2.2.2-D.spec.parameterCenter‖ ≤ C.parameterSlack from
      by simpa only [mem_closedBall,dist_eq_norm] using box.1.2.2.2.2.2).trans_lt C.parameterSlack_small
  · exact F.interior.center_room

end MixedBoundaryLargeSource
end Hilbert16.RawPackets
