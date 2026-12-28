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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # Complete three-stage identities before independent graph substitution -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
  (N : MixedChargeNormalization S) (Q : MixedIntegerSource R N)
  (rates : MixedBoundedWRateData S) (hdamp : S.damped = false)
  (A : ℝ) (hA : 0 ≤ A) (F : Bool → MixedFiniteFlowOperation C)
  (x : Space a) (hW : 0 ≤ (C.layout x).2.1)
  (he : ‖(C.layout x).2.2.1‖ < S.profileRadius)
  (hh : ‖(C.layout x).2.2.2.1‖ < S.profileRadius)
  (hη : ‖(C.layout x).2.2.2.2.2-S.parameterCenter‖ < S.parameterRadius)
  (z : ℝ → ℝ) (initial : z 0 = (C.layout x).2.2.2.2.1)
  (derivative : ∀ t ∈ Icc (0 : ℝ) 1,
    HasDerivAt (fun u => z u-S.stateCenter) (mixedFiniteField S (C.layout x,t,z t-S.stateCenter)) t)
  (state : ∀ t ∈ Icc (0 : ℝ) 1, |z t-S.stateCenter| < S.stateRadius)

include rates hdamp hA hW he hh hη initial derivative state

/-- The full independent composition agrees with the broad old path
on its open sequential domain, before any argument ties are imposed.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_integer_series_path_identity
    (hx : x ∈ mixedIntegerSeriesDomain C R N Q A (fun b => (F b).operation)) :
    mixedIntegerSeriesTransfer C R N Q A (fun b => (F b).operation) x = z 1 := by
  have hr := (mixed_integer_series_source_path C R N Q rates hdamp A hA F x hx.1
    hW he hh hη z initial derivative state).2.2
  have hc : x ∈ mixedIntegerSeriesCutDomain C N A := hx.1.1.1
  have hd := layerMiddleShift_mem hA hc.1 hc.2.le
  have hlast := (F false).path_restriction_identity x (A/N.clock (C.layout x).1) false
    ⟨hd.1,hd.2.trans (by norm_num)⟩ z derivative
    (by rw [← hr]; exact ball_subset_ball (by linarith [(F false).operation.radius_positive]) hx.2)
  change (F false).operation.value (mixedIntegerSeriesRight C R N Q A (F true).operation x) = z 1
  rw [hr]
  exact hlast.trans (congrArg z (mixedEndpointTime_endpoints _).2.2.2)

/-- Actual admissions for a broad reference path imply all successive
independent guards of the same three-stage composition.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem mixed_integer_series_domain_admitted
    (hc : x ∈ mixedIntegerSeriesCutDomain C N A)
    (hnew : mixedIntegerStateArguments C R N A x (z (A/N.clock (C.layout x).1)) ∈ Q.room.kernel.domain)
    (hb : ∀ b, mixedEndpointArguments C (A/N.clock (C.layout x).1) b x
      (z (mixedEndpointTime (A/N.clock (C.layout x).1) b 0)) ∈
        ball (F b).operation.center (F b).operation.radius) :
    x ∈ mixedIntegerSeriesDomain C R N Q A (fun b => (F b).operation) := by
  let δ := A/N.clock (C.layout x).1
  have hδ₀ := layerMiddleShift_mem hA hc.1 hc.2.le
  have hδ : δ ∈ Icc (0 : ℝ) 1 := ⟨hδ₀.1,hδ₀.2.trans (by norm_num)⟩
  have hleft : mixedIntegerSeriesLeft C N A x =
      mixedEndpointArguments C δ true x (z (mixedEndpointTime δ true 0)) := by
    change mixedEndpointArguments C δ true x _ = _
    rw [(mixedEndpointTime_endpoints δ).1,initial]
  have hfirst := (F true).path_restriction_identity x δ true hδ z derivative
    (ball_subset_ball (by linarith [(F true).operation.radius_positive]) (hb true))
  rw [← hleft,(mixedEndpointTime_endpoints δ).2.1] at hfirst
  have ha : mixedIntegerSeriesArguments C R N A (F true).operation x =
      mixedIntegerStateArguments C R N A x (z δ) := by
    unfold mixedIntegerSeriesArguments
    rw [hfirst]
  have hs : x ∈ mixedIntegerSeriesSourceDomain C R N Q A (F true).operation := by
    refine ⟨⟨hc,?_⟩,?_⟩
    · change mixedIntegerSeriesLeft C N A x ∈ ball (F true).operation.center (F true).operation.radius
      rw [hleft]
      exact hb true
    · change mixedIntegerSeriesArguments C R N A (F true).operation x ∈ Q.room.kernel.domain
      rw [ha]
      exact hnew
  have hr := (mixed_integer_series_source_path C R N Q rates hdamp A hA F x hs
    hW he hh hη z initial derivative state).2.2
  refine ⟨hs,?_⟩
  change mixedIntegerSeriesRight C R N Q A (F true).operation x ∈
    ball (F false).operation.center (F false).operation.radius
  rw [hr]
  exact hb false

end Hilbert16.RawPackets
