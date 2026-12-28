import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationBasis
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationEven
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationOdd
import Hilbert16.ImplicitRoots.InterpolationBasis
import Hilbert16.ImplicitRoots.InterpolationTarget
/-! # The value of primary corrections at a smaller height -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.ImplicitRoots

private theorem abs_tan_mul_le_at_smaller_height {d g h : ℝ} (nonnegative : 0 ≤ d)
    (height : |g| ≤ |h|) (pole : d * |h| < Real.pi / 2) :
    |Real.tan (d * g)| ≤ |Real.tan (d * h)| := by
  have compare := mul_le_mul_of_nonneg_left height nonnegative
  have reflect (x : ℝ) (beforePole : d * |x| < Real.pi / 2) :
      |Real.tan (d * x)| = Real.tan (d * |x|) := by
    have nonnegTan := Real.tan_nonneg_of_nonneg_of_le_pi_div_two (mul_nonneg nonnegative (abs_nonneg x))
      beforePole.le
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx] at nonnegTan ⊢
      exact abs_of_nonneg nonnegTan
    · rw [abs_of_neg hx] at nonnegTan ⊢
      rw [mul_neg, Real.tan_neg] at nonnegTan ⊢
      exact abs_of_nonpos (neg_nonneg.mp nonnegTan)
  rw [reflect g (compare.trans_lt pole), reflect h pole]
  apply Real.strictMonoOn_tan.monotoneOn _ _ compare
  · exact ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans_le
      (mul_nonneg nonnegative (abs_nonneg g)), compare.trans_lt pole⟩
  · exact ⟨(neg_lt_zero.mpr (half_pos Real.pi_pos)).trans_le
      (mul_nonneg nonnegative (abs_nonneg h)), pole⟩

private theorem basisC_norm_le_at_smaller_height {c c₀ g h : ℝ} (bump : 0 ≤ c₀) (scale : c₀ ≤ c)
    (height : |g| ≤ |h|) (pole : c * |h| < Real.pi / 2) (d : ℕ) :
    ‖basisC c c₀ d (Complex.I * g)‖ ≤ ‖basisC c c₀ d (Complex.I * h)‖ := by
  have main := abs_tan_mul_le_at_smaller_height (bump.trans scale) height pole
  have bumpPole := (mul_le_mul_of_nonneg_right scale (abs_nonneg h)).trans_lt pole
  have bumpTan := abs_tan_mul_le_at_smaller_height bump height bumpPole
  have factors (t : ℝ) : ‖basisC c c₀ d (Complex.I * t)‖ =
      (1 + Real.tan (c₀ * t) ^ 2) * |Real.tan (c * t)| ^ d := by
    rw [basisC, norm_mul, norm_pow, bumpC_I_mul, tanh_I_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ 1 + Real.tan (c₀ * t) ^ 2)]
  rw [factors, factors]
  have bumpSq := pow_le_pow_left₀ (abs_nonneg _) bumpTan 2
  rw [sq_abs, sq_abs] at bumpSq
  exact mul_le_mul (add_le_add le_rfl bumpSq) (pow_le_pow_left₀ (abs_nonneg _) main _)
    (pow_nonneg (abs_nonneg _) _) (by positivity)

/-- At an auxiliary height of smaller absolute value, each primary parity
term costs at most the size of the original defect. The basis at the smaller
height is bounded by the matching denominator at the primary height.
Source `04-calculus.tex:695–745,775–784`. -/
theorem initialCorrection_norm_le_defect_at_smaller_height
    {n : ℕ} (u : ℝ) {c c₀ h g : ℝ} (bump : 0 ≤ c₀) (scale : c₀ ≤ c)
    (cPositive : 0 < c) (nonzero : h ≠ 0) (height : |g| ≤ |h|)
    (pole : |c * h| < Real.pi / 2) (r : ℕ) (Δ : ComplexSpace n) :
    ‖((fun j => (evenCorr c c₀ h r Δ j : ℂ) *
        interpolationBasis c c₀ u (interpolationEven r) ((u : ℂ) + Complex.I * g) +
      (oddCorr c c₀ h r Δ j : ℂ) *
        interpolationBasis c c₀ u (interpolationOdd r) ((u : ℂ) + Complex.I * g)) : ComplexSpace n)‖ ≤
      2 * ‖Δ‖ := by
  have pole' : c * |h| < Real.pi / 2 := by rwa [abs_mul, abs_of_pos cPositive] at pole
  have scalePos : 0 < c * |h| := mul_pos cPositive (abs_pos.mpr nonzero)
  have evenPos : 0 < |evenDen c c₀ h r| :=
    (pow_pos scalePos _).trans_le (abs_evenDen_ge cPositive r pole)
  have oddPos : 0 < |oddDen c c₀ h r| :=
    (pow_pos scalePos _).trans_le (abs_oddDen_ge cPositive r pole)
  have shift : (u : ℂ) + Complex.I * g - u = Complex.I * g := by ring
  have evenLe : ‖basisC c c₀ (interpolationEven r) (Complex.I * g)‖ ≤ |evenDen c c₀ h r| := by
    have h := basisC_norm_le_at_smaller_height bump scale height pole' (interpolationEven r)
    simpa only [basisC_even_I, Complex.norm_real, Real.norm_eq_abs] using h
  have oddLe : ‖basisC c c₀ (interpolationOdd r) (Complex.I * g)‖ ≤ |oddDen c c₀ h r| := by
    have h := basisC_norm_le_at_smaller_height bump scale height pole' (interpolationOdd r)
    simpa only [basisC_odd_I, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] using h
  have part (x den : ℝ) (b : ℂ) {j : Fin n} (denPos : 0 < |den|) (basis : ‖b‖ ≤ |den|)
      (value : |x| ≤ ‖Δ j‖) : ‖((x / den : ℝ) : ℂ) * b‖ ≤ ‖Δ‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div]
    calc
      _ ≤ (|x| / |den|) * |den| := mul_le_mul_of_nonneg_left basis (div_nonneg (abs_nonneg _) denPos.le)
      _ = |x| := div_mul_cancel₀ _ denPos.ne'
      _ ≤ ‖Δ j‖ := value
      _ ≤ _ := norm_le_pi_norm Δ j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  simp only [interpolationBasis_eq, shift, evenCorr, oddCorr]
  exact (norm_add_le _ _).trans ((add_le_add
    (part (Δ j).re _ _ evenPos evenLe (Complex.abs_re_le_norm _))
    (part (Δ j).im _ _ oddPos oddLe (Complex.abs_im_le_norm _))).trans_eq (by ring))

#print axioms initialCorrection_norm_le_defect_at_smaller_height

end Hilbert16.FramePolynomial.ChartRoomAssembly
