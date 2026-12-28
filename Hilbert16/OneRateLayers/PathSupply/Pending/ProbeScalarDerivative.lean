import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.Blueprint.FlagGeometry
/-! # Derivative bounds for scalar exponentials -/

noncomputable section

namespace Hilbert16.OneRateLayers

/-- `exp (1 / 2) ≤ 2`. -/
private theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos (1 / 2)]

/- Differentiate the linear complex exponent, compose with Complex.exp,
and take the constant Fin 1 family. Its derivative norm is
δ * exp (-δ * (z.re - c)). Use δ ∈ [0,1], the supplied exponent bound,
and exp(1/2) ≤ 2. This is a pointwise calculation; it chooses no profile,
room, threshold or cutoff. Source: 04-calculus.tex:46–52,704–790. -/
/-- A scalar exponential has derivative at most two where its rate is at most one
and its real exponent is at most one half. -/
theorem probeScalar_derivative_le_two (δ c : ℝ) (z : ℂ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hexp : -δ * (z.re - c) ≤ 1 / 2) :
    ‖deriv (fun w : ℂ => fun _ : Fin 1 =>
      Complex.exp (-(δ : ℂ) * (w - (c : ℂ)))) z‖ ≤ 2 := by
  have hlin : HasDerivAt (fun w : ℂ => -(δ : ℂ) * (w - (c : ℂ))) (-(δ : ℂ)) z := by
    have hsub : HasDerivAt (fun w : ℂ => w - (c : ℂ)) (1 : ℂ) z :=
      (hasDerivAt_id' z).sub_const (c : ℂ)
    simpa using hsub.const_mul (-(δ : ℂ))
  have hd : HasDerivAt
      (fun w : ℂ => fun _ : Fin 1 => Complex.exp (-(δ : ℂ) * (w - (c : ℂ))))
      (fun _ : Fin 1 => Complex.exp (-(δ : ℂ) * (z - (c : ℂ))) * -(δ : ℂ)) z :=
    hasDerivAt_pi.2 fun _ => hlin.cexp
  rw [hd.deriv, pi_norm_const, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg hδ0, Complex.norm_exp]
  have hre : (-(δ : ℂ) * (z - (c : ℂ))).re = -δ * (z.re - c) := by
    rw [Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul,
      sub_zero]
  have hE : Real.exp (-δ * (z.re - c)) ≤ 2 :=
    (Real.exp_le_exp.2 hexp).trans exp_half_le_two
  calc Real.exp ((-(δ : ℂ) * (z - (c : ℂ))).re) * δ
      ≤ Real.exp (-δ * (z.re - c)) * δ := by rw [hre]
    _ ≤ 2 * δ := mul_le_mul_of_nonneg_right hE hδ0
    _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left hδ1 zero_le_two
    _ = 2 := mul_one 2

end Hilbert16.OneRateLayers
