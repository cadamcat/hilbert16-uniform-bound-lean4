import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionFastOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionLimits
import Hilbert16.TerminalModels.StableCoordinates
/-! # Independent analytic old arguments of the fixed initial operation -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

theorem additiveAActionLength_analytic (x : Space a) :
    AnalyticAt ℝ (additiveAActionLength C) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  exact (analyticAt_fst.comp (analyticAt_snd.comp hl)).sub (analyticAt_fst.comp hl)

theorem additiveAActionSlowParameters_analytic :
    AnalyticOnNhd ℝ (additiveAActionSlowParameters C) K.domain := by
  intro x hx
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq := analyticAt_fst.comp hl
  have ht := analyticAt_snd.comp (analyticAt_snd.comp hl)
  have hδ := analyticAt_fst.comp ht
  have hχ := analyticAt_fst.comp (analyticAt_snd.comp ht)
  have hη := analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp ht))
  have hM := (additiveAActionLength_analytic C x).div hq (additiveAAction_admitted C hx).1.ne'
  apply AnalyticAt.pi
  intro j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [additiveAActionSlowParameters, slowActionParameter, Fin.append_left]
      exact ((ContinuousLinearMap.proj i : Space S.ordinaryDimension →L[ℝ] ℝ).analyticAt _).comp hη
    · simp only [additiveAActionSlowParameters, slowActionParameter, Fin.append_left, Fin.append_right]
      exact ((ContinuousLinearMap.proj i : Space S.slow.count →L[ℝ] ℝ).analyticAt _).comp hχ
  · simp only [additiveAActionSlowParameters, slowActionParameter, Fin.append_right]
    fin_cases i
    · exact hδ
    · exact hM

/-- The old-to-new ordinary argument map is analytic before graph ties or
any differentiation of the transfer identity. -/
theorem additiveAActionFastArguments_analytic :
    AnalyticOnNhd ℝ (additiveAActionFastArguments C) K.domain := by
  intro x hx
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hv := analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp
    (analyticAt_snd.comp (analyticAt_snd.comp hl))))
  have hi := (additiveAActionLength_analytic C x).inv (additiveAAction_admitted C hx).2.2.ne'
  exact ((stableLayout (S.ordinaryDimension + S.slow.count + 2)).symm.toContinuousLinearMap.analyticAt _).comp (hi.prod (hv.prod (additiveAActionSlowParameters_analytic C x hx)))

def additiveAActionFastOpenDomain (A : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) : Set (Space a) :=
  (K.domain ∩ additiveAActionFastArguments C ⁻¹' Metric.ball op.center op.radius) ∩
    {x | A < additiveAActionLength C x}

theorem additiveAActionFastOpenDomain_open (A : ℝ)
    (op : BoundedAnalyticOperation ((S.ordinaryDimension + S.slow.count + 2) + 1 + 1)) :
    IsOpen (additiveAActionFastOpenDomain C A op) := by
  have ha : ContinuousOn (additiveAActionFastArguments C) K.domain := fun x hx =>
    (additiveAActionFastArguments_analytic C x hx).continuousAt.continuousWithinAt
  have hT : Continuous (additiveAActionLength C) :=
    continuous_iff_continuousAt.mpr fun x => (additiveAActionLength_analytic C x).continuousAt
  exact (ha.isOpen_inter_preimage K.domain_open Metric.isOpen_ball).inter
    (isOpen_lt continuous_const hT)

end Hilbert16.RawPackets
