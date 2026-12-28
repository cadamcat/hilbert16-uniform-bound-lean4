import Hilbert16.CleanRoom.Calculus.InnerSidePlacement
/-! # The power term at two powers

`re_power_term_le_two` at any lower power `K₁` between `2` and the higher power `K ≤ 4`: for a band logarithm of real
part at least `10` and imaginary part at most `π / 2` in size, the real part of the power term `exp f / exp (K log f)` is
at most that at the power `K₁`. So the barrier at the higher power is at least the barrier at the lower one, and a point
of the inner part at a power `K₁` lies below the side of every geometry of power at least `K₁` with the same band
logarithms there and a much smaller side weight.
Source: `02-flags.tex:581–634`; `03-separation.tex:50–56`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Cleanup

open Set Filter Hilbert16.Blueprint Hilbert16.PackageProofs.FirstLeafProbeFamilies.CollarComparison.Goods

/-- At an angle `φ` up to `π / 2` and a smaller angle `α ≤ φ / 10`, the cosine of `φ - K α` at a power `K ≤ 4` is at most
`exp ((K - K₁) L)` times that of `φ - K₁ α` at a power `K₁` between `2` and `K`, for `L ≥ 1`. -/
theorem cos_sub_power_le_base {φ α K₁ K L : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ φ / 10) (hφ : φ ≤ Real.pi / 2)
    (hK₁ : 2 ≤ K₁) (hK₁K : K₁ ≤ K) (hK4 : K ≤ 4) (hL : 1 ≤ L) :
    Real.cos (φ - K * α) ≤ Real.exp ((K - K₁) * L) * Real.cos (φ - K₁ * α) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hφ0 : 0 ≤ φ := by linarith
  have hK₁α : K₁ * α ≤ 4 * α := mul_le_mul_of_nonneg_right (by linarith) hα0
  have h2α : 2 * α ≤ K₁ * α := mul_le_mul_of_nonneg_right hK₁ hα0
  have hx0 : 0 ≤ φ - K₁ * α := by linarith
  have hxpi : φ - K₁ * α ≤ Real.pi / 2 := by nlinarith
  have hd0 : 0 ≤ (K - K₁) * α := mul_nonneg (by linarith) hα0
  have hdpi : (K - K₁) * α ≤ Real.pi := by
    nlinarith [mul_le_mul_of_nonneg_right (show K - K₁ ≤ 2 by linarith) hα0]
  have hcosx : 0 ≤ Real.cos (φ - K₁ * α) := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hxpi⟩
  have hsplit : φ - K * α = (φ - K₁ * α) - (K - K₁) * α := by ring
  have hcosd : Real.cos ((K - K₁) * α) ≤ 1 := Real.cos_le_one _
  have hsind0 : 0 ≤ Real.sin ((K - K₁) * α) := Real.sin_nonneg_of_nonneg_of_le_pi hd0 hdpi
  have hsind : Real.sin ((K - K₁) * α) ≤ (K - K₁) * α := Real.sin_le hd0
  have hsinx : Real.sin (φ - K₁ * α) ≤ 1 := Real.sin_le_one _
  have hupper : Real.cos (φ - K * α) ≤ Real.cos (φ - K₁ * α) + (K - K₁) * α := by
    rw [hsplit, Real.cos_sub]
    have h1 : Real.cos (φ - K₁ * α) * Real.cos ((K - K₁) * α) ≤ Real.cos (φ - K₁ * α) :=
      mul_le_of_le_one_right hcosx hcosd
    have h2 : Real.sin (φ - K₁ * α) * Real.sin ((K - K₁) * α) ≤ Real.sin ((K - K₁) * α) :=
      mul_le_of_le_one_left hsind0 hsinx
    linarith
  have hjordan : 2 / Real.pi * (Real.pi / 2 - (φ - K₁ * α)) ≤ Real.sin (Real.pi / 2 - (φ - K₁ * α)) :=
    Real.mul_le_sin (by linarith) (by linarith)
  rw [Real.sin_pi_div_two_sub] at hjordan
  have hge : 2 / Real.pi * (2 * α) ≤ 2 / Real.pi * (Real.pi / 2 - (φ - K₁ * α)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : α ≤ 2 / Real.pi * (2 * α) := by
    rw [show 2 / Real.pi * (2 * α) = 4 * α / Real.pi by ring, le_div_iff₀ hpi]
    nlinarith
  have hαcos : α ≤ Real.cos (φ - K₁ * α) := by linarith
  have hexp : 1 + (K - K₁) ≤ Real.exp ((K - K₁) * L) := by
    have := Real.add_one_le_exp ((K - K₁) * L)
    nlinarith [mul_nonneg (show 0 ≤ K - K₁ by linarith) (show 0 ≤ L - 1 by linarith)]
  have hd : (K - K₁) * α ≤ (K - K₁) * Real.cos (φ - K₁ * α) := mul_le_mul_of_nonneg_left hαcos (by linarith)
  calc Real.cos (φ - K * α) ≤ Real.cos (φ - K₁ * α) + (K - K₁) * Real.cos (φ - K₁ * α) := by linarith
    _ = (1 + (K - K₁)) * Real.cos (φ - K₁ * α) := by ring
    _ ≤ Real.exp ((K - K₁) * L) * Real.cos (φ - K₁ * α) := mul_le_mul_of_nonneg_right hexp hcosx

/-- **The power term at two powers.** For a logarithm of real part at least `10` and imaginary part at most `π / 2` in
size, the real part of the power term `exp f / exp (K log f)` at a power `K ≤ 4` is at most that at a power `K₁` between
`2` and `K`. -/
theorem re_power_term_le_base (f : ℂ) {K₁ K : ℝ} (hK₁ : 2 ≤ K₁) (hK₁K : K₁ ≤ K) (hK4 : K ≤ 4) (hre : 10 ≤ f.re)
    (him : |f.im| ≤ Real.pi / 2) :
    (Complex.exp f / Complex.exp ((K : ℂ) * Complex.log f)).re ≤
      (Complex.exp f / Complex.exp ((K₁ : ℂ) * Complex.log f)).re := by
  rw [← Complex.exp_sub, ← Complex.exp_sub, Complex.exp_re, Complex.exp_re]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.log_re,
    Complex.log_im]
  have hnorm : 10 ≤ ‖f‖ := hre.trans (Complex.re_le_norm f)
  have hL : 1 ≤ Real.log ‖f‖ := by
    have h := Real.exp_one_lt_d9
    have : 1 < Real.log ‖f‖ := (Real.lt_log_iff_exp_lt (by linarith)).mpr (by linarith)
    exact this.le
  have harg := abs_arg_le_of_re_ge f hre
  have hcos : Real.cos (f.im - K * Complex.arg f) ≤
      Real.exp ((K - K₁) * Real.log ‖f‖) * Real.cos (f.im - K₁ * Complex.arg f) := by
    rcases le_or_gt 0 (Complex.arg f) with h0 | h0
    · have him0 : 0 ≤ f.im := Complex.arg_nonneg_iff.mp h0
      rw [abs_of_nonneg h0, abs_of_nonneg him0] at harg
      rw [abs_of_nonneg him0] at him
      exact cos_sub_power_le_base h0 harg him hK₁ hK₁K hK4 hL
    · have him0 : f.im < 0 := Complex.arg_neg_iff.mp h0
      rw [abs_of_neg h0, abs_of_neg him0] at harg
      rw [abs_of_neg him0] at him
      have h := cos_sub_power_le_base (neg_nonneg.mpr h0.le) harg him hK₁ hK₁K hK4 hL
      rw [show -f.im - K * -Complex.arg f = -(f.im - K * Complex.arg f) by ring,
        show -f.im - K₁ * -Complex.arg f = -(f.im - K₁ * Complex.arg f) by ring, Real.cos_neg, Real.cos_neg] at h
      exact h
  have hsplit : Real.exp (f.re - K₁ * Real.log ‖f‖) =
      Real.exp (f.re - K * Real.log ‖f‖) * Real.exp ((K - K₁) * Real.log ‖f‖) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, mul_assoc]
  exact mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le

end Hilbert16.CleanRoom.Cleanup

#print axioms Hilbert16.CleanRoom.Cleanup.cos_sub_power_le_base
#print axioms Hilbert16.CleanRoom.Cleanup.re_power_term_le_base
