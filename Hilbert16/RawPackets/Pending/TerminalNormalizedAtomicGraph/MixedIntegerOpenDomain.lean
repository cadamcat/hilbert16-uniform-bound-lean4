import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelInteriorSolution
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWOriginalLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleTransfer
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
/-! # An open old independent domain for actual mixed middle identities -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} (C : MixedCertificate K S)
  {v : ℝ} {ξ : Space (mixedBoundedWParameterCount S)} (R : MixedBoundedWFieldRoom S v ξ)
  (N : MixedChargeNormalization S)

def mixedIntegerCutDomain (A : ℝ) : Set (Space a) :=
  {x | x ∈ K.domain ∧ 2*A < N.clock (C.layout x).1}

theorem mixedIntegerCutDomain_open (A : ℝ) : IsOpen (mixedIntegerCutDomain C N A) :=
  K.domain_open.inter (isOpen_lt continuous_const (C.layout.continuous.fst.div_const _))

theorem mixedBoundedWParameters_analytic (x : Space a) : AnalyticAt ℝ (mixedBoundedWParameters C) x := by
  have h := C.layout.toContinuousLinearMap.analyticAt x
  have hW := (analyticAt_fst.comp analyticAt_snd).comp h
  have he := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp h
  have hd := (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp h
  have hp := (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)))).comp h
  apply AnalyticAt.pi
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [mixedBoundedWParameters,mixedBoundedWParameter,Fin.append_left] using! hW
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [mixedBoundedWParameters,mixedBoundedWParameter,Fin.append_left,Fin.append_right]
        exact ((ContinuousLinearMap.proj j : Space S.left.count →L[ℝ] ℝ).analyticAt _).comp he
      · simp only [mixedBoundedWParameters,mixedBoundedWParameter,Fin.append_left,Fin.append_right]
        exact ((ContinuousLinearMap.proj j : Space S.right.count →L[ℝ] ℝ).analyticAt _).comp hd
    · simp only [mixedBoundedWParameters,mixedBoundedWParameter,Fin.append_right]
      exact ((ContinuousLinearMap.proj j : Space S.ordinaryDimension →L[ℝ] ℝ).analyticAt _).comp hp

/-- The actual cut gauge input, profile amplitudes and independent
ordinary tuple are analytic in ALL old independent arguments on the open
cut domain. No physical coefficient ties are used in differentiation.
Source: 10-terminal.tex:846–945,973–1029. -/
theorem mixed_integer_arguments_analytic (A : ℝ) (hA : 0 < A) :
    AnalyticOnNhd ℝ (mixedIntegerArguments C R N A) (mixedIntegerCutDomain C N A) := by
  intro x hx
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hL := analyticAt_fst.comp hl
  have hq : AnalyticAt ℝ (fun x => N.clock (C.layout x).1) x := hL.div_const (c := (N.scale : ℝ))
  have hW := (analyticAt_fst.comp analyticAt_snd).comp hl
  have he := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  have hd := (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hl
  have hqpos := N.clock_positive ((C.admitted x).mp hx.1).1
  have ht : AnalyticAt ℝ (fun x => A/N.clock (C.layout x).1) x := analyticAt_const.div hq hqpos.ne'
  have htime : A/N.clock (C.layout x).1 ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos hA hqpos,(div_lt_one hqpos).mpr ((by linarith : A < 2*A).trans hx.2)⟩
  have hz : AnalyticAt ℝ (fun x => K.solution x (A/N.clock (C.layout x).1)) x :=
    (kernel_interior_solution_analytic K _ ⟨hx.1,htime⟩).comp (analyticAt_id.prod ht)
  have hg : AnalyticAt ℝ (fun x => if S.damped then Real.exp ((C.layout x).2.1*(A/N.clock (C.layout x).1)) else 1) x := by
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
    ((hq.sub analyticAt_const).prod (hE.prod (hH.prod (((hg.mul hz).sub analyticAt_const).prod hα))))

def mixedIntegerCommonDomain (Q : MixedIntegerSource R N) (A : ℝ) : Set (Space a) :=
  mixedIntegerCutDomain C N A ∩ (mixedIntegerArguments C R N A) ⁻¹' Q.room.kernel.domain

/-- The exact middle identities hold on a genuine open set in the old
independent arguments for the same selected source.
Source: 10-terminal.tex:890–945. -/
theorem mixedIntegerCommonDomain_open (Q : MixedIntegerSource R N) (A : ℝ) (hA : 0 < A) :
    IsOpen (mixedIntegerCommonDomain C R N Q A) :=
  (mixed_integer_arguments_analytic C R N A hA).continuousOn.isOpen_inter_preimage
    (mixedIntegerCutDomain_open C N A) Q.room.kernel.domain_open

end Hilbert16.RawPackets
