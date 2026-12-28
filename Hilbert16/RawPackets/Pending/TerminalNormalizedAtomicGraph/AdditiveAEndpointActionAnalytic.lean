import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleProfiles
import Hilbert16.TerminalModels.BoundedActionProfiles
/-! # Independent analytic arguments for the actual additive endpoint pieces -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveASegmentActionLength_analytic {x : Space a} (hx : x ∈ K.domain)
    (lo hi : Space a → ℝ) (hlo : AnalyticAt ℝ lo x) (hhi : AnalyticAt ℝ hi x)
    (hqlo : (C.layout x).1 ≤ lo x) (hlohi : lo x < hi x) :
    AnalyticAt ℝ (fun y => additiveASegmentActionLength (C.layout y).1 (C.layout y).2.2.1 (lo y) (hi y)) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq := analyticAt_fst.comp hl
  have hδ := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  have h := additiveAAction_admitted C hx
  have hlopos := h.1.trans_le hqlo
  have hhipos := hlopos.trans hlohi
  have hlog := (analyticAt_log (div_pos hhipos hlopos)).comp
    (f := fun y => hi y / lo y) (hhi.div hlo hlopos.ne')
  exact (hhi.add ((hδ.mul hq).mul hlog)).sub hlo

theorem additiveASegmentActionAmplitudes_analytic {x : Space a} (hx : x ∈ K.domain)
    (lo hi : Space a → ℝ) (hlo : AnalyticAt ℝ lo x) (hhi : AnalyticAt ℝ hi x)
    (hqlo : (C.layout x).1 ≤ lo x) (hlohi : lo x < hi x) :
    AnalyticAt ℝ (fun y => additiveASegmentActionAmplitudes C (lo y) (hi y) y) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq := analyticAt_fst.comp hl
  have hQ := (analyticAt_fst.comp analyticAt_snd).comp hl
  have hχ := (analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))).comp hl
  have h := additiveAAction_admitted C hx
  have hd := additiveASegmentAction_data _ _ _ _ h.1 h.2.1 hqlo hlohi
  have hQpos : 0 < (C.layout x).2.1 := by
    have hh : 4 * (C.layout x).1 < (C.layout x).2.1 := ((C.admitted x).mp hx).2.1
    linarith only [hh, h.1]
  have hT := additiveASegmentActionLength_analytic C hx lo hi hlo hhi hqlo hlohi
  apply AnalyticAt.pi
  intro j
  have hj := ((ContinuousLinearMap.proj j : Space S.slow.count →L[ℝ] ℝ).analyticAt _).comp hχ
  simp only [additiveASegmentActionAmplitudes, additiveReanchoredSlow, Real.rpow_eq_pow]
  split_ifs
  · exact hj.mul (analyticAt_positive_rpow _ x _ (hlo.div hq h.1.ne') (div_pos hd.1 h.1))
  · exact hj.mul (analyticAt_positive_rpow _ x _ ((hlo.add hT).div hQ hQpos.ne')
      (div_pos (add_pos hd.1 hd.2.2) hQpos))

theorem additiveASegmentActionParameters_analytic {x : Space a} (hx : x ∈ K.domain)
    (lo hi : Space a → ℝ) (hlo : AnalyticAt ℝ lo x) (hhi : AnalyticAt ℝ hi x)
    (hqlo : (C.layout x).1 ≤ lo x) (hlohi : lo x < hi x) :
    AnalyticAt ℝ (fun y => additiveASegmentActionParameters C (lo y) (hi y) y) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq := analyticAt_fst.comp hl
  have hδ := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  have hη := (analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp
    (analyticAt_snd.comp analyticAt_snd)))).comp hl
  have h := additiveAAction_admitted C hx
  have hlopos := h.1.trans_le hqlo
  have hT := additiveASegmentActionLength_analytic C hx lo hi hlo hhi hqlo hlohi
  have hχ := additiveASegmentActionAmplitudes_analytic C hx lo hi hlo hhi hqlo hlohi
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [additiveASegmentActionParameters, actionParameter, Fin.append_left]
      exact ((ContinuousLinearMap.proj i : Space S.ordinaryDimension →L[ℝ] ℝ).analyticAt _).comp hη
    · simp only [additiveASegmentActionParameters, actionParameter, Fin.append_left, Fin.append_right]
      exact ((ContinuousLinearMap.proj i : Space S.slow.count →L[ℝ] ℝ).analyticAt _).comp hχ
  · simp only [additiveASegmentActionParameters, actionParameter, Fin.append_right]
    fin_cases i
    · exact (hδ.mul hq).div hlo hlopos.ne'
    · exact hT.div hlo hlopos.ne'
    · exact hT

/-- Every coefficient, signed amplitude, ratio and damping coordinate
of either endpoint piece is analytic on the OPEN old independent cut
domain before the subsequent flow graphs are imposed.
Source: 10-terminal.tex:890–945; 11-counting.tex:724–778. -/
theorem additiveAEndpointActionParameters_analytic (A : ℝ) (hA : 1 < A) (right : Bool) :
    AnalyticOnNhd ℝ (additiveAEndpointActionParameters C A right) (additiveAMiddleCutDomain C A) := by
  intro x hx
  have hq := analyticAt_fst.comp (C.layout.toContinuousLinearMap.analyticAt x)
  have hp := additiveAEndpoint_interval C A hA right hx
  have hlo : AnalyticAt ℝ (additiveAEndpointInner C A right) x := by
    cases right
    · exact hq
    · exact additiveAMiddlePhysicalOuter_analytic C A hA x hx
  have hhi : AnalyticAt ℝ (additiveAEndpointOuter C A right) x := by
    cases right
    · exact analyticAt_fst.comp (additiveAMiddle_clocks_analytic C A x)
    · exact C.endpoint_analytic x hx.1
  exact additiveASegmentActionParameters_analytic C hx.1 _ _ hlo hhi hp.1 hp.2.1

end Hilbert16.RawPackets
