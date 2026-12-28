import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleFlowIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleInputSmall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddlePhysicalEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalState
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalStateAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.TerminalModels.BoundedActionInverse
/-! # An open old domain and analytic physical middle endpoints -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAMiddleCutDomain (A : ℝ) : Set (Space a) :=
  {x | x ∈ K.domain ∧ 4 * additiveMiddleInner A (C.layout x).1 <
    additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1}

theorem additiveAMiddle_clocks_analytic (A : ℝ) (x : Space a) :
    AnalyticAt ℝ (fun y => (additiveMiddleInner A (C.layout y).1,
      additiveMiddleOuter A (C.layout y).1 (C.layout y).2.1 (C.layout y).2.2.1)) x := by
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq := analyticAt_fst.comp hl
  have hQ := (analyticAt_fst.comp analyticAt_snd).comp hl
  have hδ := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  exact (analyticAt_const.mul hq).prod (hQ.div_const.sub ((hδ.mul hq).mul analyticAt_const))

theorem additiveAMiddleCutDomain_open (A : ℝ) : IsOpen (additiveAMiddleCutDomain C A) := by
  have hc : Continuous (fun x => (additiveMiddleInner A (C.layout x).1,
      additiveMiddleOuter A (C.layout x).1 (C.layout x).2.1 (C.layout x).2.2.1)) :=
    continuous_iff_continuousAt.mpr (fun x => (additiveAMiddle_clocks_analytic C A x).continuousAt)
  exact K.domain_open.inter (isOpen_lt (continuous_const.mul hc.fst) hc.snd)

theorem additiveAMiddleCutDomain_endpoints (A : ℝ) (hA : 1 < A)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    (C.layout x).1 < additiveMiddleInner A (C.layout x).1 ∧
      additiveMiddleInner A (C.layout x).1 < additiveAMiddlePhysicalOuter C A x ∧
      additiveAMiddlePhysicalOuter C A x < C.outerEndpoint x := by
  have hq := (additiveAAction_admitted C hx.1).1
  have hq' : 0 < additiveMiddleInner A (C.layout x).1 := mul_pos (zero_lt_one.trans hA) hq
  have hp := additiveAMiddlePhysicalOuter_spec C hx.1 A hA (by linarith only [hx.2, hq'])
  refine ⟨?_, hp.1, hp.2.1⟩
  dsimp only [additiveMiddleInner]
  nlinarith only [hq, hA]

theorem additiveAMiddlePhysicalOuter_control (A : ℝ) (hA : 1 < A)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    ((C.layout x).2.2.1, ((C.layout x).2.1 / A) / (C.layout x).1) ∈ boundedActionDomain := by
  have h := additiveAAction_admitted C hx.1
  have hends := additiveAMiddleCutDomain_endpoints C A hA hx
  have hp := additiveAMiddlePhysicalOuter_spec C hx.1 A hA
    (by have hq' : 0 < additiveMiddleInner A (C.layout x).1 :=
          mul_pos (zero_lt_one.trans hA) h.1
        linarith only [hx.2, hq'])
  have hh := (additiveA_original_action_monotone C hx.1)
    (le_refl ((C.layout x).1)) (hends.1.trans hends.2.1).le (hends.1.trans hends.2.1)
  have hself : action (C.layout x).1 (C.layout x).2.2.1 (C.layout x).1 = (C.layout x).1 := by
    simp [action, h.1.ne']
  rw [hself, hp.2.2.1] at hh
  exact ⟨h.2.1, ((lt_div_iff₀ h.1).mpr (by linarith only [hh, h.1]))⟩

theorem additiveAMiddlePhysicalOuter_analytic (A : ℝ) (hA : 1 < A) :
    AnalyticOnNhd ℝ (additiveAMiddlePhysicalOuter C A) (additiveAMiddleCutDomain C A) := by
  intro x hx
  have hl := C.layout.toContinuousLinearMap.analyticAt x
  have hq := analyticAt_fst.comp hl
  have hQ := (analyticAt_fst.comp analyticAt_snd).comp hl
  have hδ := (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)).comp hl
  have hqpos := (additiveAAction_admitted C hx.1).1
  have hp : AnalyticAt ℝ (fun y => ((C.layout y).2.2.1,
      ((C.layout y).2.1 / A) / (C.layout y).1)) x :=
    hδ.prod ((hQ.div_const (c := A)).div hq hqpos.ne')
  have hi : AnalyticAt ℝ (fun y => boundedActionCoordinate
      ((C.layout y).2.2.1, ((C.layout y).2.1 / A) / (C.layout y).1)) x :=
    (analyticOnNhd_boundedActionCoordinate _
      (additiveAMiddlePhysicalOuter_control C A hA hx)).comp
      (f := fun y : Space a => ((C.layout y).2.2.1, ((C.layout y).2.1 / A) / (C.layout y).1)) hp
  change AnalyticAt ℝ (fun y => (C.layout y).1 * boundedActionCoordinate
    ((C.layout y).2.2.1, ((C.layout y).2.1 / A) / (C.layout y).1)) x
  exact hq.mul hi

/-- Both actual physical endpoint states are analytic in the old
independent arguments throughout one open cut domain. -/
theorem additiveAMiddle_endpoint_state_analytic (A : ℝ) (hA : 1 < A) (right : Bool) :
    AnalyticOnNhd ℝ (fun x => additiveAPhysicalState C x
      (if right then additiveAMiddlePhysicalOuter C A x else additiveMiddleInner A (C.layout x).1))
      (additiveAMiddleCutDomain C A) := by
  intro x hx
  have hp := additiveAMiddleCutDomain_endpoints C A hA hx
  have hinner : AnalyticAt ℝ (fun y => additiveMiddleInner A (C.layout y).1) x :=
    analyticAt_fst.comp (additiveAMiddle_clocks_analytic C A x)
  cases right
  · exact additiveAPhysicalState_analytic C hx.1 hinner
      ⟨hp.1, hp.2.1.trans hp.2.2⟩
  · exact additiveAPhysicalState_analytic C hx.1 (additiveAMiddlePhysicalOuter_analytic C A hA x hx)
      ⟨hp.1.trans hp.2.1, hp.2.2⟩

theorem additiveAMiddleInput_analytic (A : ℝ) (hA : 1 < A) :
    AnalyticOnNhd ℝ (additiveAMiddleInput C A) (additiveAMiddleCutDomain C A) := by
  change AnalyticOnNhd ℝ (fun x => additiveAPhysicalState C x (if S.sign = -1 then
    additiveMiddleInner A (C.layout x).1 else additiveAMiddlePhysicalOuter C A x)) _
  rcases S.sign_choice with h | h
  · simpa only [additiveAMiddleInput, h, ite_true, Bool.false_eq_true, ite_false] using
      additiveAMiddle_endpoint_state_analytic C A hA false
  · simpa only [additiveAMiddleInput, h, show (1 : ℝ) ≠ -1 by norm_num, ite_false, ite_true] using
      additiveAMiddle_endpoint_state_analytic C A hA true

theorem additiveAMiddleOutput_analytic (A : ℝ) (hA : 1 < A) :
    AnalyticOnNhd ℝ (additiveAMiddleOutput C A) (additiveAMiddleCutDomain C A) := by
  change AnalyticOnNhd ℝ (fun x => additiveAPhysicalState C x (if S.sign = -1 then
    additiveAMiddlePhysicalOuter C A x else additiveMiddleInner A (C.layout x).1)) _
  rcases S.sign_choice with h | h
  · simpa only [additiveAMiddleOutput, h, ite_true] using additiveAMiddle_endpoint_state_analytic C A hA true
  · simpa only [additiveAMiddleOutput, h, show (1 : ℝ) ≠ -1 by norm_num, ite_false,
      Bool.false_eq_true] using additiveAMiddle_endpoint_state_analytic C A hA false

end Hilbert16.RawPackets
