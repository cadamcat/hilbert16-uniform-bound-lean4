import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.ActionLogTriangular
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddlePhysicalEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
/-! # Actual logarithmic coordinates of the additive action endpoints -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAActionLogBranch (A : ℝ) (x : Space a) : Space 3 :=
  ![Real.log (C.layout x).1, Real.log (C.outerEndpoint x), Real.log (additiveAMiddlePhysicalOuter C A x)]

theorem additiveAActionLogBranch_analytic (A : ℝ) (hA : 1 < A) :
    AnalyticOnNhd ℝ (additiveAActionLogBranch C A) (additiveAMiddleCutDomain C A) := by
  intro x hx
  have hq := (additiveAAction_admitted C hx.1).1
  have he := additiveAMiddleCutDomain_endpoints C A hA hx
  have hout := hq.trans (C.endpoint x hx.1).1
  have hmid := hq.trans (he.1.trans he.2.1)
  apply AnalyticAt.pi
  intro j
  fin_cases j
  · exact (analyticAt_log hq).comp (f := fun y : Space a => (C.layout y).1)
      (analyticAt_fst.comp (C.layout.toContinuousLinearMap.analyticAt x))
  · exact (analyticAt_log hout).comp (C.endpoint_analytic x hx.1)
  · exact (analyticAt_log hmid).comp (additiveAMiddlePhysicalOuter_analytic C A hA x hx)

theorem additiveAActionLogBranch_tied (A : ℝ) (hA : 1 < A)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    actionLogEquation (C.layout x).1 ((C.layout x).2.2.1 * (C.layout x).1)
      (C.layout x).2.1 ((C.layout x).2.1 / A) (additiveAActionLogBranch C A x) = 0 := by
  have hq := (additiveAAction_admitted C hx.1).1
  have he := additiveAMiddleCutDomain_endpoints C A hA hx
  have hout := hq.trans (C.endpoint x hx.1).1
  have hmid := hq.trans (he.1.trans he.2.1)
  have ho := (C.endpoint x hx.1).2
  have hm := (additiveAMiddlePhysicalOuter_spec C hx.1 A hA (by
    have hi : 0 < additiveMiddleInner A (C.layout x).1 := mul_pos (zero_lt_one.trans hA) hq
    linarith only [hx.2, hi])).2.2.1
  change C.outerEndpoint x + (C.layout x).2.2.1 * (C.layout x).1 *
    Real.log (C.outerEndpoint x / (C.layout x).1) = (C.layout x).2.1 at ho
  change additiveAMiddlePhysicalOuter C A x + (C.layout x).2.2.1 * (C.layout x).1 *
    Real.log (additiveAMiddlePhysicalOuter C A x / (C.layout x).1) = (C.layout x).2.1 / A at hm
  rw [Real.log_div hout.ne' hq.ne'] at ho
  rw [Real.log_div hmid.ne' hq.ne'] at hm
  ext j
  fin_cases j
  · change Real.exp (Real.log (C.layout x).1) - (C.layout x).1 = 0
    rw [Real.exp_log hq, sub_self]
  · change Real.exp (Real.log (C.outerEndpoint x)) + (C.layout x).2.2.1 * (C.layout x).1 *
      (Real.log (C.outerEndpoint x) - Real.log (C.layout x).1) - (C.layout x).2.1 = 0
    rw [Real.exp_log hout]
    exact sub_eq_zero.mpr ho
  · change Real.exp (Real.log (additiveAMiddlePhysicalOuter C A x)) + (C.layout x).2.2.1 * (C.layout x).1 *
      (Real.log (additiveAMiddlePhysicalOuter C A x) - Real.log (C.layout x).1) - (C.layout x).2.1 / A = 0
    rw [Real.exp_log hmid]
    exact sub_eq_zero.mpr hm

/-- The open physical endpoint inequalities select the actual inverse
action branches uniquely, rather than introducing arbitrary action roots.
Source: 10-terminal.tex:319–347,890–945; 11-counting.tex:724–778. -/
theorem additiveAActionLogBranch_unique (A : ℝ) (hA : 1 < A)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) (y : Space 3)
    (hout : (C.layout x).1 < Real.exp (y 1))
    (hmid : (C.layout x).1 < Real.exp (y 2))
    (hz : actionLogEquation (C.layout x).1 ((C.layout x).2.2.1 * (C.layout x).1)
      (C.layout x).2.1 ((C.layout x).2.1 / A) y = 0) : y = additiveAActionLogBranch C A x := by
  have hq := (additiveAAction_admitted C hx.1).1
  have h₀ := congrFun hz 0
  have h₁ := congrFun hz 1
  have h₂ := congrFun hz 2
  simp only [actionLogEquation, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, sub_eq_zero] at h₀ h₁ h₂
  have hy₀ : y 0 = Real.log (C.layout x).1 := by
    rw [← h₀, Real.log_exp]
  have ha₁ : action (C.layout x).1 (C.layout x).2.2.1 (Real.exp (y 1)) = (C.layout x).2.1 := by
    simpa only [action, Real.log_div (Real.exp_ne_zero _) hq.ne', Real.log_exp, ← hy₀] using h₁
  have ha₂ : action (C.layout x).1 (C.layout x).2.2.1 (Real.exp (y 2)) = (C.layout x).2.1 / A := by
    simpa only [action, Real.log_div (Real.exp_ne_zero _) hq.ne', Real.log_exp, ← hy₀] using h₂
  have he := additiveAMiddleCutDomain_endpoints C A hA hx
  have hm := (additiveAMiddlePhysicalOuter_spec C hx.1 A hA (by
    have hi : 0 < additiveMiddleInner A (C.layout x).1 := mul_pos (zero_lt_one.trans hA) hq
    linarith only [hx.2, hi])).2.2.1
  have ho := (additiveA_original_action_monotone C hx.1).injOn hout.le
    (C.endpoint x hx.1).1.le (ha₁.trans (C.endpoint x hx.1).2.symm)
  have hh := (additiveA_original_action_monotone C hx.1).injOn hmid.le
    (he.1.trans he.2.1).le (ha₂.trans hm.symm)
  ext j
  fin_cases j
  · exact hy₀
  · change y 1 = Real.log (C.outerEndpoint x)
    rw [← ho, Real.log_exp]
  · change y 2 = Real.log (additiveAMiddlePhysicalOuter C A x)
    rw [← hh, Real.log_exp]

theorem additiveAActionLogBranch_regular (A : ℝ) (hA : 1 < A)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) :
    Function.Bijective (fderiv ℝ
      (actionLogEquation (C.layout x).1 ((C.layout x).2.2.1 * (C.layout x).1)
        (C.layout x).2.1 ((C.layout x).2.1 / A)) (additiveAActionLogBranch C A x)) := by
  have h := additiveAAction_admitted C hx.1
  have he := additiveAMiddleCutDomain_endpoints C A hA hx
  have hout := h.1.trans (C.endpoint x hx.1).1
  have hmid := h.1.trans (he.1.trans he.2.1)
  have hδ : 0 < ((C.layout x).2.2.1 + 1 / 4) * (C.layout x).1 :=
    mul_pos (by linarith only [(abs_lt.mp h.2.1).1]) h.1
  have houterq : (C.layout x).1 < C.outerEndpoint x := (C.endpoint x hx.1).1
  have hmiddleq : (C.layout x).1 < additiveAMiddlePhysicalOuter C A x := he.1.trans he.2.1
  have houterSlope : 0 < C.outerEndpoint x + (C.layout x).2.2.1 * (C.layout x).1 := by
    nlinarith only [hδ, houterq, h.1]
  have hmiddleSlope : 0 < additiveAMiddlePhysicalOuter C A x + (C.layout x).2.2.1 * (C.layout x).1 := by
    nlinarith only [hδ, hmiddleq, h.1]
  rw [(actionLogEquation_hasFDerivAt _ _ _ _ _).fderiv]
  simp only [additiveAActionLogBranch, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Real.exp_log h.1, Real.exp_log hout, Real.exp_log hmid]
  exact actionLogJacobian_bijective _ _ _ _ h.1.ne' houterSlope.ne' hmiddleSlope.ne'

end Hilbert16.RawPackets
