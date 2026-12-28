import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAActionCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalDecay
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveAPhysicalState
/-! # One decreasing envelope for the actual additive middle inputs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def additiveADecayEnvelope (S : AdditiveASpec) (w : ℝ) : ℝ :=
  S.stateRadius * Real.exp (-(3 / 4 : ℝ) * w) + 4 * S.field.bound / (3 * w)

theorem additiveADecayEnvelope_tendsto_zero (S : AdditiveASpec) :
    Tendsto (additiveADecayEnvelope S) atTop (𝓝 0) := by
  have he : Tendsto (fun w : ℝ => Real.exp (-(3 / 4 : ℝ) * w)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul, id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3 / 4) tendsto_id)
  have hf : Tendsto (fun w : ℝ => 4 * S.field.bound / (3 * w)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero, id_eq] using
      (tendsto_const_nhds (x := 4 * S.field.bound)).mul
        (tendsto_inv_atTop_zero.comp
          (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) tendsto_id))
  change Tendsto (fun w : ℝ => S.stateRadius * Real.exp (-(3 / 4 : ℝ) * w) +
    4 * S.field.bound / (3 * w)) atTop (𝓝 0)
  simpa only [mul_zero, zero_add] using
    ((tendsto_const_nhds (x := S.stateRadius)).mul he).add hf

theorem additiveADecayEnvelope_antitone (S : AdditiveASpec) {u v : ℝ}
    (hu : 0 < u) (huv : u ≤ v) : additiveADecayEnvelope S v ≤ additiveADecayEnvelope S u := by
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [huv]))
      S.stateRadius_positive.le
  · exact div_le_div_of_nonneg_left (by linarith [S.field.bound_positive])
      (by linarith only [hu]) (by linarith only [huv])

variable {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} (C : AdditiveACertificate K S)

/-- A forward middle input has a bound controlled by the single fixed
multiplicative cut, uniformly for every original inner clock above its
threshold. Source: 10-terminal.tex:316–330,973–1029. -/
theorem additiveA_forward_middle_input_bound
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (hforward : S.sign = -1) {x : Space a} (hx : x ∈ K.domain) (A : ℝ) (hA : 2 ≤ A)
    (hcut : A * (C.layout x).1 ≤ C.outerEndpoint x) :
    |additiveAPhysicalState C x (A * (C.layout x).1)| ≤
      additiveADecayEnvelope S (A * C.threshold / 2) := by
  have hq := (additiveAAction_admitted C hx).1
  have hApos : 0 < A := by linarith only [hA]
  have hqlo : (C.layout x).1 ≤ A * (C.layout x).1 / 2 := by nlinarith only [hA, hq]
  have hspan : A * (C.layout x).1 / 2 < A * (C.layout x).1 := by nlinarith only [hApos, hq]
  have h := additiveAPhysical_segment_decay C working hx (A * (C.layout x).1 / 2)
    (A * (C.layout x).1) hqlo hspan hcut
  have hendpoint : additiveASegmentPoint S (A * (C.layout x).1 / 2) (A * (C.layout x).1) 1 =
      A * (C.layout x).1 := by simp [additiveASegmentPoint, hforward]
  rw [hendpoint] at h
  have heq : A * (C.layout x).1 - A * (C.layout x).1 / 2 = A * (C.layout x).1 / 2 := by ring
  have henv : |additiveAPhysicalState C x (A * (C.layout x).1)| ≤
      additiveADecayEnvelope S (A * (C.layout x).1 / 2) := by
    simpa only [heq, additiveADecayEnvelope] using h
  exact henv.trans (additiveADecayEnvelope_antitone S
    (div_pos (mul_pos hApos (by linarith [C.threshold_large])) (by norm_num))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (((C.admitted x).mp hx).1.le) hApos.le) (by norm_num)))

/-- In the reverse orientation a doubled physical segment ends at its
left endpoint. Its input is still an actual old state in the full tube.
Source: 10-terminal.tex:316–330,973–1029. -/
theorem additiveA_reverse_middle_input_bound
    (working : (PrimitiveCertificate.additiveA S C).WorkingRoom)
    (hreverse : S.sign = 1) {x : Space a} (hx : x ∈ K.domain) (w : ℝ)
    (hq : (C.layout x).1 ≤ w) (hdouble : 2 * w ≤ C.outerEndpoint x) :
    |additiveAPhysicalState C x w| ≤ additiveADecayEnvelope S w := by
  have hw : 0 < w := (additiveAAction_admitted C hx).1.trans_le hq
  have h := additiveAPhysical_segment_decay C working hx w (2 * w) hq (by linarith only [hw]) hdouble
  have hendpoint : additiveASegmentPoint S w (2 * w) 1 = w := by
    simp only [additiveASegmentPoint, hreverse, show (1 : ℝ) ≠ -1 by norm_num, ite_false, one_mul]
    ring
  rw [hendpoint] at h
  have heq : 2 * w - w = w := by ring
  simpa only [heq, additiveADecayEnvelope] using h

end Hilbert16.RawPackets
