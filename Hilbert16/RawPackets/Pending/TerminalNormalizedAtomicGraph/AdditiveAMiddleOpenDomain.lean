import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.BoxKernels.AdditiveKernel.Certificate
import Hilbert16.BoxKernels.AdditiveKernel.Layout
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveARecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleProfiles
import Hilbert16.TerminalModels.BoundedActionProfiles
/-! # Independent analytic middle arguments and their open transfer identity -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

/-- Every amplitude copy, clock and old ordinary parameter stays
independent in the analytic middle argument map. -/
theorem additiveAMiddleTuple_analytic (A : ℝ) (hA : 1 < A)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A)
    {v : Space a → ℝ} (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun y => additiveAMiddleTuple C A y (v y)) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq := analyticAt_fst.comp hl
  have hQ := (analyticAt_fst.comp analyticAt_snd).comp hl
  have hrest := analyticAt_snd.comp (analyticAt_snd.comp hl)
  have hδ := analyticAt_fst.comp hrest
  have hχ := analyticAt_fst.comp (analyticAt_snd.comp hrest)
  have hη := analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp hrest))
  have hc := additiveAMiddle_clocks_analytic C A x
  have hinner := analyticAt_fst.comp hc
  have houter := analyticAt_snd.comp hc
  have hqpos := (additiveAAction_admitted C hx.1).1
  have hq'pos : 0 < additiveMiddleInner A (C.layout x).1 := mul_pos (zero_lt_one.trans hA) hqpos
  have hQ'pos : 0 < additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1 := by
    linarith only [hx.2, hq'pos]
  have hQpos : 0 < (C.layout x).2.1 := by
    have hh : 4 * (C.layout x).1 < (C.layout x).2.1 := ((C.admitted x).mp hx.1).2.1
    linarith only [hh, hqpos]
  have hχ' : AnalyticAt ℝ (fun y => additiveReanchoredSlow S.slow
      (C.layout y).1 (C.layout y).2.1 (additiveMiddleInner A (C.layout y).1)
      (additiveMiddleOuter A (C.layout y).1 (C.layout y).2.1 (C.layout y).2.2.1)
      (C.layout y).2.2.2.1) x := by
    apply AnalyticAt.pi
    intro j
    have hj := ((ContinuousLinearMap.proj j : Space S.slow.count →L[ℝ] ℝ).analyticAt _).comp hχ
    simp only [additiveReanchoredSlow, Real.rpow_eq_pow]
    split_ifs
    · exact hj.mul (analyticAt_positive_rpow _ x _ (hinner.div hq hqpos.ne') (div_pos hq'pos hqpos))
    · exact hj.mul (analyticAt_positive_rpow _ x _ (houter.div hQ hQpos.ne') (div_pos hQ'pos hQpos))
  exact hinner.prod (houter.prod (hδ.div_const.prod (hχ'.prod (hv.prod hη))))

variable {η₀ : Space S.ordinaryDimension} {hη₀ : ‖η₀ - S.parameterCenter‖ ≤ C.parameterSlack}
    (Q : AdditiveAMiddleSource (additiveARecenteredSpec S η₀ C.parameterSlack C.parameterSlack_small hη₀))

theorem additiveAMiddleArguments_analytic (A : ℝ) (hA : 1 < A) :
    AnalyticOnNhd ℝ (fun x => additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x))
      (additiveAMiddleCutDomain C A) := by
  intro x hx
  exact (Q.room.certificate.layout.symm.toContinuousLinearMap.analyticAt _).comp
    (additiveAMiddleTuple_analytic C A hA hx (additiveAMiddleInput_analytic C A hA x hx))

def additiveAMiddleCommonDomain (A : ℝ) : Set (Space a) :=
  additiveAMiddleCutDomain C A ∩
    (fun x => additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x)) ⁻¹' Q.room.kernel.domain

theorem additiveAMiddleCommonDomain_open (A : ℝ) (hA : 1 < A) :
    IsOpen (additiveAMiddleCommonDomain C Q A) :=
  (additiveAMiddleArguments_analytic C Q A hA).continuousOn.isOpen_inter_preimage
    (additiveAMiddleCutDomain_open C A) Q.room.kernel.domain_open

/-- The SAME middle transfer equals the old middle output throughout
an OPEN domain of all old independent arguments, before any graph ties
or finite derivative request. Source: 10-terminal.tex:890–945. -/
theorem additiveA_middle_open_transfer_identity (A : ℝ) (hA : 1 < A) :
    ∀ x ∈ additiveAMiddleCommonDomain C Q A,
      Q.room.kernel.transfer (additiveAMiddleArguments C Q A x (additiveAMiddleInput C A x)) =
        additiveAMiddleOutput C A x := by
  intro x hx
  exact additiveA_middle_transfer_identity C Q hx.1.1 A hA hx.2

end Hilbert16.RawPackets
