import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWRates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBroadBoundedWIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerBroadMiddle
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOriginalField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
/-! # Broad finite mixed paths solve the shifted integer middle equation -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-- The independent finite mixed equation transports to the same
integer-charge middle field on every broad reference path. Neither the
initial point nor the reanchored endpoint is required to be an admitted
input of the old kernel.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem mixed_integer_finite_path_middle_derivative
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    (rates : MixedBoundedWRateData S) (hdamp : S.damped = false) {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) (A : ℝ) (hA : 0 ≤ A) (x : Space a)
    (hL : 0 < (C.layout x).1) (hW : 0 ≤ (C.layout x).2.1)
    (he : ‖(C.layout x).2.2.1‖ < S.profileRadius)
    (hh : ‖(C.layout x).2.2.2.1‖ < S.profileRadius)
    (hη : ‖(C.layout x).2.2.2.2.2-S.parameterCenter‖ < S.parameterRadius)
    (hcut : 2*A ≤ N.clock (C.layout x).1) (z : ℝ → ℝ)
    (derivative : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun u => z u-S.stateCenter) (mixedFiniteField S (C.layout x,t,z t-S.stateCenter)) t)
    (state : ∀ t ∈ Icc (0 : ℝ) 1, |z t-S.stateCenter| < S.stateRadius)
    (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun u => z (layerMiddleTime (A/N.clock (C.layout x).1) u)-v)
      (mixedIntegerMiddleODEField C N A v x
        (s,z (layerMiddleTime (A/N.clock (C.layout x).1) s)-v)) s := by
  have hq := N.clock_positive hL
  have ht := layerMiddleTime_mem (layerMiddleShift_mem hA hq hcut) hs
  let t := layerMiddleTime (A/N.clock (C.layout x).1) s
  have hf : (R.integerSpec N).field.realValue (mixedIntegerMiddleArguments C N A x s (z t-v)) =
      (N.scale : ℝ)*R.field.realValue (mixedBoundedWActualArguments C v x t (z t)) := by
    change (R.integerField N).realValue _ = _
    rw [R.integerField_realValue,mixedIntegerMiddleArguments_gauge C N A x s _ hL.ne']
    simp only [mixedBoundedWActualArguments,hdamp,Bool.false_eq_true,ite_false,one_mul]
    rfl
  have hb := R.broad_undamped_field C rates hdamp x hL.ne' hW he hh hη t (z t) ht (state t ht)
  have hd := (derivative t ht).add_const (S.stateCenter-v)
  rw [hb] at hd
  have hcomp := hd.comp s (layerMiddleTime_derivative (A/N.clock (C.layout x).1) s)
  have hc : (C.layout x).1*(1-2*(A/N.clock (C.layout x).1)) =
      (N.clock (C.layout x).1-2*A)*(N.scale : ℝ) := by
    have hid := div_mul_cancel₀ A hq.ne'
    have hqclock : N.clock (C.layout x).1*(1-2*(A/N.clock (C.layout x).1)) =
        N.clock (C.layout x).1-2*A := by nlinarith only [hid]
    calc _ = ((N.scale : ℝ)*N.clock (C.layout x).1)*(1-2*(A/N.clock (C.layout x).1)) :=
          congrArg (fun L => L*(1-2*(A/N.clock (C.layout x).1))) (N.scale_mul_clock (C.layout x).1).symm
      _ = (N.scale : ℝ)*(N.clock (C.layout x).1*(1-2*(A/N.clock (C.layout x).1))) := by ring
      _ = _ := by rw [hqclock]; ring
  have hid (f : ℝ) : ((C.layout x).1*f)*(1-2*(A/N.clock (C.layout x).1)) =
      (N.clock (C.layout x).1-2*A)*((N.scale : ℝ)*f) := by
    calc _ = ((C.layout x).1*(1-2*(A/N.clock (C.layout x).1)))*f := by ring
      _ = _ := by rw [hc]; ring
  rw [hid] at hcomp
  rw [← R.middle_broad_field C N A x s _,hf]
  convert hcomp using 1
  funext u
  simp only [Function.comp_apply]
  ring

end Hilbert16.RawPackets
