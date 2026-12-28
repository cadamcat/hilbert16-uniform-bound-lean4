import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFinitePathRestriction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Successive ordinary and source values on an independent finite path -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
  (N : MixedChargeNormalization S) (Q : MixedIntegerSource R N)

/-- On successive independent admissions, the first ordinary value
supplies the actual source input and that same source supplies the last
ordinary input. This applies to broad paths outside the old input box.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_integer_series_source_path (rates : MixedBoundedWRateData S)
    (hdamp : S.damped = false) (A : ℝ) (hA : 0 ≤ A) (F : Bool → MixedFiniteFlowOperation C)
    (x : Space a) (hx : x ∈ mixedIntegerSeriesSourceDomain C R N Q A (F true).operation)
    (hW : 0 ≤ (C.layout x).2.1) (he : ‖(C.layout x).2.2.1‖ < S.profileRadius)
    (hh : ‖(C.layout x).2.2.2.1‖ < S.profileRadius)
    (hη : ‖(C.layout x).2.2.2.2.2-S.parameterCenter‖ < S.parameterRadius)
    (z : ℝ → ℝ) (initial : z 0 = (C.layout x).2.2.2.2.1)
    (derivative : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u => z u-S.stateCenter) (mixedFiniteField S (C.layout x,t,z t-S.stateCenter)) t)
    (state : ∀ t ∈ Icc (0 : ℝ) 1, |z t-S.stateCenter| < S.stateRadius) :
    mixedIntegerSeriesArguments C R N A (F true).operation x =
      mixedIntegerStateArguments C R N A x (z (A/N.clock (C.layout x).1)) ∧
    mixedIntegerSeriesMiddle C R N Q A (F true).operation x = z (1-A/N.clock (C.layout x).1) ∧
    mixedIntegerSeriesRight C R N Q A (F true).operation x =
      mixedEndpointArguments C (A/N.clock (C.layout x).1) false x
        (z (mixedEndpointTime (A/N.clock (C.layout x).1) false 0)) := by
  let δ := A/N.clock (C.layout x).1
  have hc : x ∈ mixedIntegerSeriesCutDomain C N A := hx.1.1
  have hδ₀ := layerMiddleShift_mem hA hc.1 hc.2.le
  have hδ : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ₀.1,hδ₀.2.trans (by norm_num)⟩
  have hleft : mixedIntegerSeriesLeft C N A x =
      mixedEndpointArguments C δ true x (z (mixedEndpointTime δ true 0)) := by
    change mixedEndpointArguments C δ true x _ = _
    rw [(mixedEndpointTime_endpoints δ).1,initial]
  have hfirst := (F true).path_restriction_identity x δ true hδ z derivative
    (by rw [← hleft]; exact ball_subset_ball (by linarith [(F true).operation.radius_positive]) hx.1.2)
  rw [← hleft,(mixedEndpointTime_endpoints δ).2.1] at hfirst
  have ha : mixedIntegerSeriesArguments C R N A (F true).operation x =
      mixedIntegerStateArguments C R N A x (z δ) := by
    unfold mixedIntegerSeriesArguments
    rw [hfirst]
  have hnew : mixedIntegerStateArguments C R N A x (z δ) ∈ Q.room.kernel.domain := by
    rw [← ha]
    exact hx.2
  have hflow := mixed_integer_state_flow_identity C R N Q rates hdamp A hA x
    (mixedIntegerSeriesCutDomain_length C N A hc) hW he hh hη hc.2.le z derivative state hnew
  have hm : mixedIntegerSeriesMiddle C R N Q A (F true).operation x = z (1-δ) := by
    unfold mixedIntegerSeriesMiddle
    rw [ha,Q.room.kernel.transfer_identity _ hnew,hflow (by norm_num : (1 : ℝ) ∈ Icc 0 1)]
    change z (layerMiddleTime δ 1)-v+v = z (1-δ)
    rw [(layerMiddleTime_endpoints δ).2]
    ring
  refine ⟨ha,hm,?_⟩
  unfold mixedIntegerSeriesRight
  rw [hm,(mixedEndpointTime_endpoints δ).2.2.1]

end Hilbert16.RawPackets
