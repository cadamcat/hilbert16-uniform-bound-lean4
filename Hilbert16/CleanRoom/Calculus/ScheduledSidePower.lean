import Hilbert16.CleanRoom.Calculus.ScheduledSideGauge
import Hilbert16.CleanRoom.Calculus.ScheduledSideScale
import Hilbert16.CleanRoom.Calculus.ScheduledWedgeAngle
/-! # Paying the boundary cost at the side of a band

Replace each later scale by its analytic approximation. The
remaining power term is paid by the harmonic majorant of the
owning scale, with a fixed factor for its unit approximation error.
Source: `02-flags.tex:581–630`, `03-separation.tex:435–481,799–899`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.Separation

theorem sidePowerBound {L S : ℂ} {P : ℝ} (power : 2 ≤ P)
    (late : 3 ≤ L.re) (high : 4 ≤ (Complex.exp L).re) (close : ‖S - Complex.exp L‖ ≤ 1) :
    (Complex.exp L / Complex.exp ((P : ℂ) * Complex.log L)).re ≤ 16 * (S / Complex.log S).re := by
  obtain ⟨one, height, _⟩ := correctedScale high close
  rw [Complex.norm_exp, Real.log_exp] at height
  have large : 2 ≤ (Complex.log S).re := by rw [Complex.log_re]; linarith [(abs_le.mp height).1]
  have low := (sideGaugeBounds S (by linarith) large).1
  have radius : ‖Complex.exp L‖ ≤ 2 * ‖S‖ := by
    have err := (abs_norm_sub_norm_le _ _).trans close
    linarith [(abs_le.mp err).1, Complex.re_le_norm S]
  have normL : 1 ≤ ‖L‖ := by linarith [Complex.re_le_norm L]
  have denom : L.re ^ 2 ≤ ‖Complex.exp ((P : ℂ) * Complex.log L)‖ := by
    rw [Complex.norm_exp, Complex.re_ofReal_mul, Complex.log_re, mul_comm P,
      ← Real.rpow_def_of_pos (zero_lt_one.trans_le normL)]
    exact (pow_le_pow_left₀ (by linarith) (Complex.re_le_norm L) 2).trans
      ((show ‖L‖ ^ 2 = Real.rpow ‖L‖ (2 : ℝ) by norm_num).trans_le
        (Real.rpow_le_rpow_of_exponent_le normL power))
  have posL : 0 < L.re := by linarith
  have posS : 0 < (Complex.log S).re := by linarith
  have top : (Complex.log S).re ^ 2 ≤ (2 * L.re) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by rw [Complex.log_re]; linarith [(abs_le.mp height).2]) _
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_div]
  refine (div_le_div₀ (by positivity) radius (by positivity) denom).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (by norm_num : (0 : ℝ) ≤ 16))
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left top (norm_nonneg S)]

#print axioms sidePowerBound

end Hilbert16.CleanRoom.Route
