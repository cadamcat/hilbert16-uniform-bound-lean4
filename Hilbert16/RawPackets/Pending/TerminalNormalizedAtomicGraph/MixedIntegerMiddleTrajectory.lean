import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWActualDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOriginalField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
/-! # Actual middle trajectories in independent one-rate coordinates -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

theorem mixedIntegerMiddleArguments_original {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (N : MixedChargeNormalization S) (A v : ℝ) (x : Space a) (s : ℝ)
    (hL : (C.layout x).1 ≠ 0) :
    mixedIntegerToGauge S (mixedIntegerMiddleArguments C N A x s
      (mixedIntegerGaugeTrajectory C v x (layerMiddleTime (A/N.clock (C.layout x).1) s))) =
      mixedBoundedWActualArguments C v x (layerMiddleTime (A/N.clock (C.layout x).1) s)
        (K.solution x (layerMiddleTime (A/N.clock (C.layout x).1) s)) := by
  rw [mixedIntegerMiddleArguments_gauge C N A x s _ hL]
  rfl

/-- The actual old gauge flow on a fixed middle interval solves the SAME
shifted one-rate field with clock q-2A and reanchored endpoint amplitudes.
This is a whole-trajectory identity on the original independent domain.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixedIntegerMiddleTrajectory_derivative {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (rates : MixedBoundedWRateData S) {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) (A : ℝ) (hA : 0 ≤ A) (x : Space a) (hx : x ∈ K.domain)
    (hcut : 2*A ≤ N.clock (C.layout x).1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => mixedIntegerGaugeTrajectory C v x (layerMiddleTime (A/N.clock (C.layout x).1) u))
      ((N.clock (C.layout x).1-2*A) * (R.integerSpec N).field.realValue
        (mixedIntegerMiddleArguments C N A x s
          (mixedIntegerGaugeTrajectory C v x (layerMiddleTime (A/N.clock (C.layout x).1) s)))) s := by
  have hL := ((C.admitted x).mp hx).1
  have hq := N.clock_positive hL
  have ht := layerMiddleTime_mem (layerMiddleShift_mem hA hq hcut) hs
  let t := layerMiddleTime (A/N.clock (C.layout x).1) s
  have hfield : (R.integerSpec N).field.realValue (mixedIntegerOriginalArguments C N v x t (K.solution x t)) =
      (R.integerSpec N).field.realValue (mixedIntegerMiddleArguments C N A x s (mixedIntegerGaugeTrajectory C v x t)) := by
    change (R.integerField N).realValue _ = (R.integerField N).realValue _
    rw [R.integerField_realValue, R.integerField_realValue,
      mixedIntegerOriginalArguments_gauge, mixedIntegerMiddleArguments_original C N A v x s hL.ne']
  have hd := (mixedIntegerGaugeTrajectory_derivative C rates R N x hx t ht).comp s
    (layerMiddleTime_derivative (A/N.clock (C.layout x).1) s)
  rw [hfield] at hd
  have hclock : N.clock (C.layout x).1*(1-2*(A/N.clock (C.layout x).1)) =
      N.clock (C.layout x).1-2*A := by
    have hid : (A/N.clock (C.layout x).1)*N.clock (C.layout x).1 = A := div_mul_cancel₀ A hq.ne'
    nlinarith only [hid]
  have hid (f : ℝ) : (N.clock (C.layout x).1*f)*(1-2*(A/N.clock (C.layout x).1)) =
      (N.clock (C.layout x).1-2*A)*f := by
    calc _ = (N.clock (C.layout x).1*(1-2*(A/N.clock (C.layout x).1)))*f := by ring
      _ = _ := by rw [hclock]
  rw [hid] at hd
  simpa only [Function.comp_def, t] using hd

/-- The middle trajectory keeps both old source-domain preimages. No
entry into a new small state ball is inferred from this broad admission.
Source: 10-terminal.tex:973–1029. -/
theorem mixedIntegerMiddleTrajectory_source_domain {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (rates : MixedBoundedWRateData S) (N : MixedChargeNormalization S)
    (A v : ℝ) (hA : 0 ≤ A) (x : Space a) (hx : x ∈ K.domain)
    (hcut : 2*A ≤ N.clock (C.layout x).1) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    complexify (mixedIntegerMiddleArguments C N A x s
      (mixedIntegerGaugeTrajectory C v x (layerMiddleTime (A/N.clock (C.layout x).1) s))) ∈
      mixedIntegerToGauge S ⁻¹' mixedBoundedWDomain S v := by
  have hL := ((C.admitted x).mp hx).1
  have ht := layerMiddleTime_mem (layerMiddleShift_mem hA (N.clock_positive hL) hcut) hs
  change mixedIntegerToGauge S (complexify _) ∈ mixedBoundedWDomain S v
  rw [mixedIntegerToGauge_real, mixedIntegerMiddleArguments_original C N A v x s hL.ne']
  exact mixedBoundedWActualArguments_domain C rates v x hx _ _ ht (C.trajectory_room x hx _ ht)

end Hilbert16.RawPackets
