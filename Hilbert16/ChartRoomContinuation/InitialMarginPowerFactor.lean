import Mathlib.Analysis.Complex.ExponentialBounds
import Hilbert16.ChartRoomContinuation.InitialMarginPowerIncrease
import Hilbert16.FlagContours.Trig
/-! # The gain from side power four -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.FlagContours

/-- At large positive real logarithm, increasing the side power to four
decreases the real polynomial margin. Original powers at most three keep
at least half their old margin as a gain in the real barrier.
Source `02-flags.tex:602–619,636–697`. -/
theorem initialMargin_four_re_gain {L : ℂ} {K : ℝ} (ha : 10 ≤ L.re)
    (phase : |L.im| ≤ Real.pi / 2) (Klow : 2 ≤ K) (Khigh : K ≤ 4) :
    let old := (Complex.exp L / Complex.exp ((K : ℂ) * Complex.log L)).re
    let new := (Complex.exp L / Complex.exp ((4 : ℂ) * Complex.log L)).re
    new ≤ old ∧ (K ≤ 3 → new ≤ old / 2) := by
  let old := (Complex.exp L / Complex.exp ((K : ℂ) * Complex.log L)).re
  let new := (Complex.exp L / Complex.exp ((4 : ℂ) * Complex.log L)).re
  let n := ‖L‖
  have hnorm : 10 ≤ n := ha.trans ((le_abs_self L.re).trans (Complex.abs_re_le_norm L))
  have nPos : 0 < n := by linarith only [hnorm]
  have Kpos : 0 < K := by linarith only [Klow]
  have oldNonnegative : 0 ≤ old := (by positivity : 0 ≤ Real.exp L.re / (4 * L.re ^ (K + 1))).trans
    (margin_re_lower ha phase Klow Khigh)
  have marginBound : new ≤ (4 / K * n ^ (K - 4)) * old := initialMargin_four_re_le ha phase Klow Khigh
  have logLower : 1 ≤ Real.log n := (Real.le_log_iff_exp_le nPos).mpr (by
    linarith only [Real.exp_one_lt_three, hnorm])
  have invBound : 1 / K ≤ Real.log n :=
    ((div_le_one Kpos).mpr (by linarith only [Klow])).trans logLower
  have coefficient : 4 / K * n ^ (K - 4) ≤ 1 := by
    have expBound : 4 / K ≤ Real.exp ((4 - K) * Real.log n) := by
      calc
        _ = 1 + (4 - K) / K := by field_simp [Kpos.ne']; ring
        _ ≤ Real.exp ((4 - K) / K) := by simpa only [add_comm] using Real.add_one_le_exp ((4 - K) / K)
        _ ≤ _ := Real.exp_le_exp.mpr (by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using invBound) (sub_nonneg.mpr Khigh))
    calc
      _ ≤ Real.exp ((4 - K) * Real.log n) * n ^ (K - 4) :=
        mul_le_mul_of_nonneg_right expBound (Real.rpow_nonneg nPos.le _)
      _ = 1 := by
        rw [Real.rpow_def_of_pos nPos, ← Real.exp_add,
          show (4 - K) * Real.log n + Real.log n * (K - 4) = 0 by ring, Real.exp_zero]
  refine ⟨marginBound.trans ?_, ?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right coefficient oldNonnegative
  · intro smallPower
    have ratio : 4 / K ≤ 2 := (div_le_iff₀ Kpos).mpr (by linarith only [Klow])
    have p : n ^ (K - 4) ≤ (1 : ℝ) / 4 := by
      calc
        _ ≤ n ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le
          (by linarith only [hnorm]) (by linarith only [smallPower])
        _ = 1 / n := by rw [Real.rpow_neg_one, one_div]
        _ ≤ _ := one_div_le_one_div_of_le (by norm_num) (by linarith only [hnorm])
    have half := mul_le_mul ratio p (Real.rpow_nonneg nPos.le _) (by norm_num : (0 : ℝ) ≤ 2)
    refine marginBound.trans ?_
    have gain := mul_le_mul_of_nonneg_right half oldNonnegative
    linarith only [gain]

#print axioms initialMargin_four_re_gain

end Hilbert16.FramePolynomial.ChartRoomAssembly
