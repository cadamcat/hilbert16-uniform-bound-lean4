import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerStateArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
/-! # Independent analyticity with a supplied middle input state -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

/-- Every coefficient copy and supplied incoming state varies on the
full independent domain; only the nonzero first clock is needed for the
ordinary shift. No original kernel admission is used here.
Source: 10-terminal.tex:846–945,973–1029; 11-counting.tex:724–778. -/
theorem mixedIntegerStateArguments_analytic
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
    {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
    (N : MixedChargeNormalization S) (A : ℝ) (x : Space a)
    (hne : (C.layout x).1 ≠ 0) {f : Space a → ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun y => mixedIntegerStateArguments C R N A y (f y)) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hL := analyticAt_fst.comp hl
  have hq : AnalyticAt ℝ (fun y => N.clock (C.layout y).1) x := hL.div_const (c := (N.scale : ℝ))
  have hqne : N.clock (C.layout x).1 ≠ 0 := div_ne_zero hne (Nat.cast_ne_zero.mpr N.scale_positive.ne')
  have ht : AnalyticAt ℝ (fun y => A/N.clock (C.layout y).1) x := analyticAt_const.div hq hqne
  have he := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  have hd := (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hl
  have hE : AnalyticAt ℝ (fun y => layerProfiles N.left A 1
      (mixedPositiveAmplitudes S.left (C.layout y).2.2.1)) x := by
    apply AnalyticAt.pi
    intro j
    by_cases hp : 0 < S.left.intercept j
    · simpa only [layerProfiles,mixedPositiveAmplitudes,hp,ite_true] using!
        (((ContinuousLinearMap.proj j : Space S.left.count →L[ℝ] ℝ).analyticAt _).comp he).mul analyticAt_const
    · simpa only [layerProfiles,mixedPositiveAmplitudes,hp,ite_false,zero_mul] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : Space a => (0 : ℝ)) x)
  have hH : AnalyticAt ℝ (fun y => layerProfiles N.right A 1
      (mixedPositiveAmplitudes S.right (C.layout y).2.2.2.1)) x := by
    apply AnalyticAt.pi
    intro j
    by_cases hp : 0 < S.right.intercept j
    · simpa only [layerProfiles,mixedPositiveAmplitudes,hp,ite_true] using!
        (((ContinuousLinearMap.proj j : Space S.right.count →L[ℝ] ℝ).analyticAt _).comp hd).mul analyticAt_const
    · simpa only [layerProfiles,mixedPositiveAmplitudes,hp,ite_false,zero_mul] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : Space a => (0 : ℝ)) x)
  have hα : AnalyticAt ℝ (fun y => mixedIntegerParameter (A/N.clock (C.layout y).1)
      (mixedBoundedWParameters C y)) x := by
    apply AnalyticAt.pi
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact ht
    · exact ((ContinuousLinearMap.proj j : Space (mixedBoundedWParameterCount S) →L[ℝ] ℝ).analyticAt _).comp
        (mixedBoundedWParameters_analytic C x)
  exact ((layerEquiv N.left.count N.right.count (mixedIntegerOrdinaryCount S)).symm.toContinuousLinearMap.analyticAt _).comp
    ((hq.sub analyticAt_const).prod (hE.prod (hH.prod ((hf.sub analyticAt_const).prod hα))))

end Hilbert16.RawPackets
