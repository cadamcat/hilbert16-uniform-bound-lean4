import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOperation
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Analytic mixed endpoint and middle arguments with independent inputs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

theorem mixedProfiles_coord_analytic (R : MixedRateList)
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L W t e : X → ℝ} {x : X} (j : Fin R.count)
    (hL : AnalyticAt ℝ L x) (hW : AnalyticAt ℝ W x)
    (ht : AnalyticAt ℝ t x) (he : AnalyticAt ℝ e x) (hne : L x ≠ 0) :
    AnalyticAt ℝ (fun x => mixedProfiles R (L x) (W x) (t x) (fun _ => e x) j) x := by
  exact he.mul (((analyticAt_const.add (analyticAt_const.mul (hW.div hL hne))).neg.mul hL).mul ht).rexp'

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  (N : MixedChargeNormalization S)

/-- The input of either finite endpoint operation is analytic for every
analytic independent state input. All old profile and coefficient copies
are retained, including the separate bounded damping clock.
Source: 10-terminal.tex:846–945,973–1029. -/
theorem mixed_strip_state_arguments_analytic (A : ℝ) (left : Bool) (x : Space a)
    (hx : x ∈ K.domain) {f : Space a → ℝ} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun x => mixedStripStateArguments C N A left x (f x)) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hL := analyticAt_fst.comp hl
  have hq : AnalyticAt ℝ (fun x => N.clock (C.layout x).1) x := hL.div_const (c := (N.scale : ℝ))
  have hW := (analyticAt_fst.comp analyticAt_snd).comp hl
  have he := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  have hd := (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hl
  have hη := (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
    (analyticAt_snd.comp analyticAt_snd)))).comp hl
  have hLpos := ((C.admitted x).mp hx).1
  have hqpos := N.clock_positive hLpos
  have hδ : AnalyticAt ℝ (fun x => A/N.clock (C.layout x).1) x := analyticAt_const.div hq hqpos.ne'
  have hE : AnalyticAt ℝ (fun x => mixedProfiles S.left (C.layout x).1 (C.layout x).2.1
      (1-A/N.clock (C.layout x).1) (C.layout x).2.2.1) x := by
    apply AnalyticAt.pi
    intro j
    exact mixedProfiles_coord_analytic S.left j hL hW (analyticAt_const.sub hδ)
      (((ContinuousLinearMap.proj j : Space S.left.count →L[ℝ] ℝ).analyticAt _).comp he) hLpos.ne'
  have hH : AnalyticAt ℝ (fun x => mixedProfiles S.right (C.layout x).1 (C.layout x).2.1
      (1-A/N.clock (C.layout x).1) (C.layout x).2.2.2.1) x := by
    apply AnalyticAt.pi
    intro j
    exact mixedProfiles_coord_analytic S.right j hL hW (analyticAt_const.sub hδ)
      (((ContinuousLinearMap.proj j : Space S.right.count →L[ℝ] ℝ).analyticAt _).comp hd) hLpos.ne'
  apply ((mixedEquiv S.left.count S.right.count S.ordinaryDimension).symm.toContinuousLinearMap.analyticAt _).comp
  cases left
  · exact analyticAt_const.prod ((hδ.mul hW).prod (hE.prod (hd.prod (hf.prod hη))))
  · exact analyticAt_const.prod ((hδ.mul hW).prod (he.prod (hH.prod (hf.prod hη))))

theorem mixedLeftOperationArguments_analytic (A : ℝ) (x : Space a) (hx : x ∈ K.domain) :
    AnalyticAt ℝ (mixedLeftOperationArguments C N A) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  exact mixed_strip_state_arguments_analytic C N A true x hx
    ((analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp
      (analyticAt_snd.comp analyticAt_snd)))).comp hl)

variable {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)}
  (R : MixedBoundedWFieldRoom S v ξ)

/-- The NEW middle input is analytic in all old independent arguments
where the first actual ordinary operation is admitted. No old trajectory
occurs in this expression.
Source: 10-terminal.tex:890–945; 11-counting.tex:742–778. -/
theorem mixedIntegerCompositeArguments_analytic (A : ℝ) (L : BoundedAnalyticOperation
    (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))))
    (x : Space a) (hx : x ∈ K.domain)
    (hop : mixedLeftOperationArguments C N A x ∈ Metric.ball L.center L.radius) :
    AnalyticAt ℝ (mixedIntegerCompositeArguments C N R A L) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hL := analyticAt_fst.comp hl
  have hq : AnalyticAt ℝ (fun x => N.clock (C.layout x).1) x := hL.div_const (c := (N.scale : ℝ))
  have hW := (analyticAt_fst.comp analyticAt_snd).comp hl
  have he := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  have hd := (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hl
  have hqpos := N.clock_positive ((C.admitted x).mp hx).1
  have ht : AnalyticAt ℝ (fun x => A/N.clock (C.layout x).1) x := analyticAt_const.div hq hqpos.ne'
  have hi : AnalyticAt ℝ (fun x => L.value (mixedLeftOperationArguments C N A x)) x :=
    (L.analytic _ (Metric.ball_subset_ball (by linarith [L.radius_positive]) hop)).comp
      (mixedLeftOperationArguments_analytic C N A x hx)
  have hg : AnalyticAt ℝ (fun x => if S.damped then
      Real.exp ((C.layout x).2.1*(A/N.clock (C.layout x).1)) else 1) x := by
    cases h : S.damped
    · simpa only [h,Bool.false_eq_true,ite_false] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : Space a => (1 : ℝ)) x)
    · simpa only [h,ite_true] using! (hW.mul ht).rexp'
  have hE : AnalyticAt ℝ (fun x => layerProfiles N.left A 1
      (mixedPositiveAmplitudes S.left (C.layout x).2.2.1)) x := by
    apply AnalyticAt.pi
    intro j
    by_cases hp : 0 < S.left.intercept j
    · simpa only [layerProfiles,mixedPositiveAmplitudes,hp,ite_true] using!
        (((ContinuousLinearMap.proj j : Space S.left.count →L[ℝ] ℝ).analyticAt _).comp he).mul analyticAt_const
    · simpa only [layerProfiles,mixedPositiveAmplitudes,hp,ite_false,zero_mul] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : Space a => (0 : ℝ)) x)
  have hH : AnalyticAt ℝ (fun x => layerProfiles N.right A 1
      (mixedPositiveAmplitudes S.right (C.layout x).2.2.2.1)) x := by
    apply AnalyticAt.pi
    intro j
    by_cases hp : 0 < S.right.intercept j
    · simpa only [layerProfiles,mixedPositiveAmplitudes,hp,ite_true] using!
        (((ContinuousLinearMap.proj j : Space S.right.count →L[ℝ] ℝ).analyticAt _).comp hd).mul analyticAt_const
    · simpa only [layerProfiles,mixedPositiveAmplitudes,hp,ite_false,zero_mul] using
        (analyticAt_const : AnalyticAt ℝ (fun _ : Space a => (0 : ℝ)) x)
  have hα : AnalyticAt ℝ (fun x => mixedIntegerParameter (A/N.clock (C.layout x).1)
      (mixedBoundedWParameters C x)) x := by
    apply AnalyticAt.pi
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact ht
    · exact ((ContinuousLinearMap.proj j : Space (mixedBoundedWParameterCount S) →L[ℝ] ℝ).analyticAt _).comp
        (mixedBoundedWParameters_analytic C x)
  exact ((layerEquiv N.left.count N.right.count (mixedIntegerOrdinaryCount S)).symm.toContinuousLinearMap.analyticAt _).comp
    ((hq.sub analyticAt_const).prod (hE.prod (hH.prod (((hg.mul hi).sub analyticAt_const).prod hα))))

end Hilbert16.RawPackets
