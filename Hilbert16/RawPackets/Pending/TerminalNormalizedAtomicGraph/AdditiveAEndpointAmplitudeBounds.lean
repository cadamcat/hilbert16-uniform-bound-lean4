import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointAction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAEndpointActionControls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddleCutDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAMiddlePhysicalEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveASegmentActionFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleClockIdentities
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleProfiles
/-! # Compact signed-amplitude bounds for the actual endpoint actions -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint Hilbert16.TerminalModels

/-- A growing new inner anchor contracts negative powers; a bounded
outer-anchor ratio controls positive powers, including signed amplitudes. -/
theorem additiveReanchoredSlow_coordinate_bound (L : SlowProfileList)
    (q Q lo P b B : ℝ) (χ : Space L.count) (hq : 0 < q) (hQ : 0 < Q)
    (hqlo : q ≤ lo) (hP : 0 < P) (hPQ : P ≤ B * Q) (hB : 1 ≤ B) (hχ : ‖χ‖ ≤ b) (j : Fin L.count) :
    |additiveReanchoredSlow L q Q lo P χ j| ≤ b * max 1 (B ^ |(L.exponent j : ℝ)|) := by
  have hb : 0 ≤ b := norm_nonneg χ |>.trans hχ
  have hχj : |χ j| ≤ b := by
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm χ j).trans hχ
  have hlo := hq.trans_le hqlo
  have hfactor : (if L.exponent j < 0 then lo / q else P / Q) ^ (L.exponent j : ℝ) ≤
      max 1 (B ^ |(L.exponent j : ℝ)|) := by
    split_ifs with hn
    · have he : (L.exponent j : ℝ) ≤ 0 := by exact_mod_cast hn.le
      exact (Real.rpow_le_one_of_one_le_of_nonpos
        ((le_div_iff₀ hq).mpr (by simpa only [one_mul] using hqlo)) he).trans (le_max_left _ _)
    · have he : (0 : ℝ) ≤ (L.exponent j : ℝ) := by exact_mod_cast le_of_not_gt hn
      have hu := Real.rpow_le_rpow (div_nonneg hP.le hQ.le) ((div_le_iff₀ hQ).mpr hPQ) he
      have hmax : B ^ (L.exponent j : ℝ) ≤ max 1 (B ^ |(L.exponent j : ℝ)|) := by
        rw [abs_of_nonneg he]
        exact le_max_right _ _
      exact hu.trans hmax
  have hn : (0 : ℝ) ≤ (if L.exponent j < 0 then lo / q else P / Q) ^ (L.exponent j : ℝ) := by
    apply Real.rpow_nonneg
    split_ifs
    · exact div_nonneg hlo.le hq.le
    · exact div_nonneg hP.le hQ.le
  simpa only [additiveReanchoredSlow, Real.rpow_eq_pow, abs_mul, abs_of_nonneg hn] using
    mul_le_mul hχj hfactor hn hb

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

def additiveAEndpointAmplitudeBound (A : ℝ) (j : Fin S.slow.count) : ℝ :=
  C.amplitude * max 1 ((2 * (1 + 5 * A)) ^ |(S.slow.exponent j : ℝ)|)

/-- The finite fixed-cut ratio bound puts all actual reanchored endpoint
amplitudes in one finite coordinate box. It is allowed to depend on A.
Source: 10-terminal.tex:333–347,973–1029; 11-counting.tex:724–778. -/
theorem additiveAEndpoint_amplitude_bound (A : ℝ) (hA : 8 ≤ A) (right : Bool)
    {x : Space a} (hx : x ∈ additiveAMiddleCutDomain C A) (j : Fin S.slow.count) :
    |additiveASegmentActionAmplitudes C (additiveAEndpointInner C A right x)
      (additiveAEndpointOuter C A right x) x j| ≤ additiveAEndpointAmplitudeBound C A j := by
  have hAone : 1 < A := by linarith only [hA]
  have h := additiveAAction_admitted C hx.1
  have hp := additiveAEndpoint_interval C A hAone right hx
  have hd := additiveASegmentAction_data _ _ _ _ h.1 h.2.1 hp.1 hp.2.1
  have hQ : 0 < (C.layout x).2.1 := by
    have hh : 4 * (C.layout x).1 < (C.layout x).2.1 := ((C.admitted x).mp hx.1).2.1
    linarith only [hh, h.1]
  have hT := (div_le_iff₀ hd.1).mp (additiveAEndpoint_action_ratio_bound C A hA right hx).2
  have houter := (additiveA_original_action_bounds C hx.1 (C.endpoint x hx.1).1).1
  have he : action (C.layout x).1 (C.layout x).2.2.1 (C.outerEndpoint x) = (C.layout x).2.1 :=
    (C.endpoint x hx.1).2
  rw [he] at houter
  have hloQ : additiveAEndpointInner C A right x ≤ 2 * (C.layout x).2.1 := by
    linarith only [hp.2.1, hp.2.2, houter]
  have hPQ : additiveAEndpointInner C A right x + additiveASegmentActionLength
      (C.layout x).1 (C.layout x).2.2.1 (additiveAEndpointInner C A right x)
        (additiveAEndpointOuter C A right x) ≤ 2 * (1 + 5 * A) * (C.layout x).2.1 := by
    have hmul := mul_le_mul_of_nonneg_left hloQ (by linarith only [hA] : 0 ≤ 1 + 5 * A)
    nlinarith only [hT, hmul]
  exact additiveReanchoredSlow_coordinate_bound S.slow _ _ _ _ C.amplitude
    (2 * (1 + 5 * A)) (C.layout x).2.2.2.1 h.1 hQ hp.1
    (add_pos hd.1 hd.2.2) hPQ (by linarith only [hA]) (((C.admitted x).mp hx.1).2.2.2.1.le) j

end Hilbert16.RawPackets
