import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.FormalRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Links
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterAnalytic
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterArguments
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.OuterSlowRoom
import Hilbert16.AdditiveA.Pending.ChargeBaseSlowCore.Parts
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveACommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveALateralLinearization
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveARoomData2
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveASlowEntry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveAFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.AdditiveASlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.AdditiveSlowCoefficients.Series
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowSeries
import Hilbert16.Blueprint.Elimination.FormalPrimitives.FormalSlowPrimitives
import Hilbert16.Blueprint.Elimination.FormalPrimitives.SlowWordDegree
import Hilbert16.Blueprint.Elimination.FormalPrimitives.Truncation
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
/-! # The formal slope primitive at the outer endpoint from its resonant factor -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- The norm of the leading small argument: `‖q^{1/d} Q^{-1/d}‖ = (‖Q‖ / ‖q‖)^{-1/d}` for nonzero
`q` and `Q`. -/
private theorem outerNormChargeProd (d : ℕ) {q Q : ℂ} (hqn0 : 0 < ‖q‖) (hQn0 : 0 < ‖Q‖)
    (hqne : q ≠ 0) (hQne : Q ≠ 0) :
    ‖chargePower d 1 q * chargePower d (-1) Q‖ = (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) := by
  rw [norm_mul, norm_chargePower_eq d 1 hqne, norm_chargePower_eq d (-1) hQne]
  simp only [Int.cast_one, Int.cast_neg]
  have hq_inv : ‖q‖ ^ ((1 : ℝ) / (d : ℝ)) = (‖q‖ ^ ((-1 : ℝ) / (d : ℝ)))⁻¹ := by
    rw [show (-1 : ℝ) / (d : ℝ) = -((1 : ℝ) / (d : ℝ)) by ring, Real.rpow_neg hqn0.le, inv_inv]
  rw [hq_inv, mul_comm, ← div_eq_mul_inv, ← Real.div_rpow hQn0.le hqn0.le ((-1 : ℝ) / (d : ℝ))]

/-- The five small arguments lie in the ball of radius `8 d + 16` whenever `1 < ‖q‖`, `1 < ‖Q‖`
and `‖q‖ ≤ ‖Q‖`. This is the bound of the ball lemma on the narrow clock room, read with the
ratio hypothesis weakened to `‖q‖ ≤ ‖Q‖`: only these three inequalities enter its estimates. -/
private theorem outerChargeArguments_mem_ball {d : ℕ} (hd : 0 < d) {q Q : ℂ}
    (hqn1 : 1 < ‖q‖) (hQn1 : 1 < ‖Q‖) (hratio_le : ‖q‖ ≤ ‖Q‖) :
    chargeArguments d q Q ∈ Metric.ball 0 (8 * (d : ℝ) + 16) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hqn0 : 0 < ‖q‖ := lt_trans zero_lt_one hqn1
  have hqne : q ≠ 0 := norm_pos_iff.mp hqn0
  have hQn0 : 0 < ‖Q‖ := lt_trans zero_lt_one hQn1
  have hQne : Q ≠ 0 := norm_pos_iff.mp hQn0
  have hratio_ge : 1 ≤ ‖Q‖ / ‖q‖ := by
    rw [one_le_div hqn0]; exact hratio_le
  have hratio_pos : 0 < ‖Q‖ / ‖q‖ := div_pos hQn0 hqn0
  have hprod_eq := outerNormChargeProd d hqn0 hQn0 hqne hQne
  have hneg_exp : (-1 : ℝ) / (d : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hd0.le
  have hprod_le_one : (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hratio_ge hneg_exp
  have hQpow_le_one : ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hQn1.le hneg_exp
  have hqpow_le_one : ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hqn1.le hneg_exp
  have hQpow_le_qpow : ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) ≤ ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hqn0 hratio_le hneg_exp
  rw [Metric.mem_ball, dist_zero_right]
  rw [pi_norm_lt_iff (by positivity)]
  rintro ⟨_ | _ | _ | _ | _ | n, hi⟩
  · change ‖chargePower d 1 q * chargePower d (-1) Q‖ < 8 * (d : ℝ) + 16
    rw [hprod_eq]
    linarith
  · change ‖chargePower d 1 q * chargePower d (-1) Q * (Complex.log Q - Complex.log q)‖ <
      8 * (d : ℝ) + 16
    rw [norm_mul, hprod_eq]
    have hlog_diff : ‖Complex.log Q - Complex.log q‖ ≤ Real.log (‖Q‖ / ‖q‖) + 2 * Real.pi := by
      calc ‖Complex.log Q - Complex.log q‖
          = ‖((Complex.log Q - Complex.log q).re : ℂ) +
              ((Complex.log Q - Complex.log q).im : ℂ) * Complex.I‖ := by rw [Complex.re_add_im]
        _ ≤ ‖((Complex.log Q - Complex.log q).re : ℂ)‖ +
              ‖((Complex.log Q - Complex.log q).im : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |Real.log ‖Q‖ - Real.log ‖q‖| + |Q.arg - q.arg| := by
              rw [Complex.sub_re, Complex.log_re, Complex.log_re, Complex.sub_im, Complex.log_im,
                Complex.log_im, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                Real.norm_eq_abs, Complex.norm_I, mul_one]
        _ ≤ Real.log (‖Q‖ / ‖q‖) + 2 * Real.pi := by
              have hdiv_log : Real.log ‖Q‖ - Real.log ‖q‖ = Real.log (‖Q‖ / ‖q‖) :=
                (Real.log_div hQn0.ne' hqn0.ne').symm
              rw [hdiv_log, abs_of_nonneg (Real.log_nonneg hratio_ge)]
              have ha1 := Complex.abs_arg_le_pi Q
              have ha2 := Complex.abs_arg_le_pi q
              have ha3 : |Q.arg - q.arg| ≤ |Q.arg| + |q.arg| := abs_sub _ _
              linarith
    have h1 := rpow_neg_inv_mul_log_le hd hratio_ge
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
    have hrpos : 0 ≤ (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) := Real.rpow_nonneg hratio_pos.le _
    have h2 : (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) * (2 * Real.pi) ≤ 8 := by
      calc (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) * (2 * Real.pi)
          ≤ 1 * 8 := mul_le_mul hprod_le_one hpi (by positivity) zero_le_one
        _ = 8 := one_mul 8
    calc (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) * ‖Complex.log Q - Complex.log q‖
        ≤ (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) *
            (Real.log (‖Q‖ / ‖q‖) + 2 * Real.pi) := mul_le_mul_of_nonneg_left hlog_diff hrpos
      _ = (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) * Real.log (‖Q‖ / ‖q‖) +
          (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) * (2 * Real.pi) := mul_add _ _ _
      _ ≤ (d : ℝ) + 8 := add_le_add h1 h2
      _ < 8 * (d : ℝ) + 16 := by linarith
  · change ‖chargePower d (-1) Q * Complex.log Q‖ < 8 * (d : ℝ) + 16
    rw [norm_mul, norm_chargePower_eq d (-1) hQne]
    simp only [Int.cast_neg, Int.cast_one]
    have hlogQ : ‖Complex.log Q‖ ≤ Real.log ‖Q‖ + Real.pi := by
      have := @norm_complex_log_le Q
      rwa [abs_of_nonneg (Real.log_nonneg hQn1.le)] at this
    have h1 := rpow_neg_inv_mul_log_le hd hQn1.le
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have hrpos : 0 ≤ ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) := Real.rpow_nonneg hQn0.le _
    have h2 : ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi ≤ 4 := by
      calc ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi
          ≤ 1 * 4 := mul_le_mul hQpow_le_one hpi Real.pi_pos.le zero_le_one
        _ = 4 := one_mul 4
    calc ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) * ‖Complex.log Q‖
        ≤ ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) * (Real.log ‖Q‖ + Real.pi) :=
          mul_le_mul_of_nonneg_left hlogQ hrpos
      _ = ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.log ‖Q‖ +
          ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi := mul_add _ _ _
      _ ≤ (d : ℝ) + 4 := add_le_add h1 h2
      _ < 8 * (d : ℝ) + 16 := by linarith
  · change ‖chargePower d (-1) Q * Complex.log q‖ < 8 * (d : ℝ) + 16
    rw [norm_mul, norm_chargePower_eq d (-1) hQne]
    simp only [Int.cast_neg, Int.cast_one]
    have hlogq : ‖Complex.log q‖ ≤ Real.log ‖q‖ + Real.pi := by
      have := @norm_complex_log_le q
      rwa [abs_of_nonneg (Real.log_nonneg hqn1.le)] at this
    have h1 := rpow_neg_inv_mul_log_le hd hqn1.le
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have h2 : ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi ≤ 4 := by
      calc ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi
          ≤ 1 * 4 := mul_le_mul hqpow_le_one hpi Real.pi_pos.le zero_le_one
        _ = 4 := one_mul 4
    calc ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) * ‖Complex.log q‖
        ≤ ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * ‖Complex.log q‖ :=
          mul_le_mul_of_nonneg_right hQpow_le_qpow (norm_nonneg _)
      _ ≤ ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * (Real.log ‖q‖ + Real.pi) :=
          mul_le_mul_of_nonneg_left hlogq (Real.rpow_nonneg hqn0.le _)
      _ = ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.log ‖q‖ +
          ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi := mul_add _ _ _
      _ ≤ (d : ℝ) + 4 := add_le_add h1 h2
      _ < 8 * (d : ℝ) + 16 := by linarith
  · change ‖chargePower d (-1) q * Complex.log q‖ < 8 * (d : ℝ) + 16
    rw [norm_mul, norm_chargePower_eq d (-1) hqne]
    simp only [Int.cast_neg, Int.cast_one]
    have hlogq : ‖Complex.log q‖ ≤ Real.log ‖q‖ + Real.pi := by
      have := @norm_complex_log_le q
      rwa [abs_of_nonneg (Real.log_nonneg hqn1.le)] at this
    have h1 := rpow_neg_inv_mul_log_le hd hqn1.le
    have hpi : Real.pi ≤ 4 := Real.pi_le_four
    have hrpos : 0 ≤ ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) := Real.rpow_nonneg hqn0.le _
    have h2 : ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi ≤ 4 := by
      calc ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi
          ≤ 1 * 4 := mul_le_mul hqpow_le_one hpi Real.pi_pos.le zero_le_one
        _ = 4 := one_mul 4
    calc ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * ‖Complex.log q‖
        ≤ ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * (Real.log ‖q‖ + Real.pi) :=
          mul_le_mul_of_nonneg_left hlogq hrpos
      _ = ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.log ‖q‖ +
          ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) * Real.pi := mul_add _ _ _
      _ ≤ (d : ℝ) + 4 := add_le_add h1 h2
      _ < 8 * (d : ℝ) + 16 := by linarith
  · omega

/-- The index shift of the logarithmic part of an outer series, as an identity of complex numbers:
the truncated sum of the outer series differs from the truncated formal series by one shifted term. -/
private theorem outer_telescope (e n : ℕ) (q ζ0 ζ1 L ℓ h Qi Ui : ℂ) (c0 c1 : ℕ → ℂ)
    (hζ1 : ζ1 = ζ0 * L) (hc : c1 0 = ζ0 * h) (hQi : Qi = q⁻¹ * ζ0 ^ (e + 1)) :
    ∑ j ∈ Finset.range (n + 1),
        ((Qi * Ui) ^ j * (c0 j + c1 j * (L + ℓ)) -
          Qi ^ j * (Ui ^ j * (c0 j + c1 j * ℓ) + (if j = 0 then h * ζ1 else 0) +
            q⁻¹ * (ζ0 ^ e * ζ1 * Ui ^ (j + 1) * c1 (j + 1)))) =
      -(Qi ^ (n + 1) * L * Ui ^ (n + 1) * c1 (n + 1)) := by
  have hQL : q⁻¹ * ζ0 ^ e * ζ1 = Qi * L := by
    rw [hζ1, hQi]; ring
  induction n with
  | zero =>
    rw [Finset.sum_range_one]
    simp only [pow_zero, one_mul, zero_add, pow_one, ite_true]
    linear_combination L * hc - h * hζ1 - Ui * c1 1 * hQL
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [Nat.succ_ne_zero, ite_false, add_zero]
    linear_combination (-(Qi ^ (n + 1) * Ui ^ (n + 1 + 1) * c1 (n + 1 + 1))) * hQL

/-- The shifted telescoping identity between the truncated formal series and the outer series. -/
private theorem outer_remainder_identity (e n : ℕ) (q Q ζ0 ζ1 L ℓ h U : ℂ) (c0 c1 : ℕ → ℂ)
    (hζ1 : ζ1 = ζ0 * L) (hc : c1 0 = ζ0 * h) (hQi : Q⁻¹ = q⁻¹ * ζ0 ^ (e + 1)) :
    ∑ j ∈ Finset.range (n + 1), (Q⁻¹ * U⁻¹) ^ j * (c0 j + c1 j * (L + ℓ)) -
      ∑ j ∈ Finset.range (n + 1), (U⁻¹ ^ j * (c0 j + c1 j * ℓ) + (if j = 0 then h * ζ1 else 0) +
          q⁻¹ * (ζ0 ^ e * ζ1 * U⁻¹ ^ (j + 1) * c1 (j + 1))) * Q⁻¹ ^ j =
      -(Q⁻¹ ^ (n + 1) * L * U⁻¹ ^ (n + 1) * c1 (n + 1)) := by
  rw [← Finset.sum_sub_distrib]
  have key := outer_telescope e n q ζ0 ζ1 L ℓ h Q⁻¹ U⁻¹ c0 c1 hζ1 hc hQi
  rw [← key]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exponential estimate for the shifted remainder of the outer truncation, in the window
`p ‖Q‖ / 2 ≤ J ≤ p ‖Q‖` with `2 G p ≤ 1`. -/
private theorem outer_remainder_exp (G p x : ℝ) (J : ℕ) (hG : 0 < G) (hp : 0 < p)
    (hGp : 2 * G * p ≤ 1) (hx : 1 ≤ x) (hJ1 : p * x ≤ 2 * (J : ℝ)) (hJ2 : (J : ℝ) ≤ p * x) :
    (x ^ J)⁻¹ * (2 * x + 2 * Real.pi) * (8 / 7) ^ J * G ^ (J + 1) * (J.factorial : ℝ) ≤
      G * (4 / ((p / 2) * Real.log (7 / 4)) + 2 * Real.pi) *
        Real.exp (-((((p / 2) * Real.log (7 / 4)) / 2) * x)) := by
  have hlog : 0 < Real.log (7 / 4) := Real.log_pos (by norm_num)
  have hc0 : 0 < (p / 2) * Real.log (7 / 4) := by positivity
  set c := (p / 2) * Real.log (7 / 4) with hc
  have hx0 : 0 < x := by linarith
  have hxJ : 0 < x ^ J := pow_pos hx0 J
  have hfac : (J.factorial : ℝ) ≤ ((J : ℝ)) ^ J := by
    exact_mod_cast Nat.factorial_le_pow J
  have hJpow : (J : ℝ) ^ J ≤ (p * x) ^ J := pow_le_pow_left₀ (Nat.cast_nonneg J) hJ2 J
  have hstep1 : (x ^ J)⁻¹ * (J.factorial : ℝ) ≤ p ^ J := by
    rw [inv_mul_le_iff₀ hxJ]
    calc (J.factorial : ℝ) ≤ (p * x) ^ J := le_trans hfac hJpow
      _ = p ^ J * x ^ J := mul_pow p x J
      _ = x ^ J * p ^ J := by ring
  have hmain : (x ^ J)⁻¹ * (2 * x + 2 * Real.pi) * (8 / 7) ^ J * G ^ (J + 1) * (J.factorial : ℝ)
      ≤ (2 * x + 2 * Real.pi) * G * (4 / 7) ^ J := by
    have h1 : (x ^ J)⁻¹ * (2 * x + 2 * Real.pi) * (8 / 7) ^ J * G ^ (J + 1) * (J.factorial : ℝ) =
        (2 * x + 2 * Real.pi) * G * ((8 / 7) ^ J * G ^ J * ((x ^ J)⁻¹ * (J.factorial : ℝ))) := by
      ring
    have h2 : (8 / 7 * G * p) ^ J ≤ (4 / 7) ^ J :=
      pow_le_pow_left₀ (by positivity) (by linarith) J
    have h3 : (8 / 7) ^ J * G ^ J * p ^ J = (8 / 7 * G * p) ^ J := by
      rw [mul_pow, mul_pow]
    rw [h1]
    calc (2 * x + 2 * Real.pi) * G * ((8 / 7) ^ J * G ^ J * ((x ^ J)⁻¹ * (J.factorial : ℝ)))
        ≤ (2 * x + 2 * Real.pi) * G * ((8 / 7) ^ J * G ^ J * p ^ J) := by
          gcongr
      _ = (2 * x + 2 * Real.pi) * G * (8 / 7 * G * p) ^ J := by rw [h3]
      _ ≤ (2 * x + 2 * Real.pi) * G * (4 / 7) ^ J := by gcongr
  have hJexp : (4 / 7 : ℝ) ^ J ≤ Real.exp (-(c * x)) := by
    have hl : Real.log (4 / 7) = -Real.log (7 / 4) := by
      rw [show (4 / 7 : ℝ) = (7 / 4)⁻¹ by norm_num, Real.log_inv]
    have hpow : (4 / 7 : ℝ) ^ J = Real.exp (J * Real.log (4 / 7)) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 7)]
    rw [hpow]
    apply Real.exp_le_exp.mpr
    have hJ' : p * x / 2 ≤ (J : ℝ) := by linarith
    have hm : (p * x / 2) * Real.log (7 / 4) ≤ (J : ℝ) * Real.log (7 / 4) :=
      mul_le_mul_of_nonneg_right hJ' hlog.le
    rw [hl, hc]
    nlinarith
  have hstep6 : (2 * x + 2 * Real.pi) * Real.exp (-(c * x)) ≤
      (4 / c + 2 * Real.pi) * Real.exp (-((c / 2) * x)) := by
    have hxe : c * x / 2 ≤ Real.exp (c * x / 2) := by
      linarith [Real.add_one_le_exp (c * x / 2)]
    have hx2 : x ≤ (2 / c) * Real.exp (c * x / 2) := by
      have hm := mul_le_mul_of_nonneg_left hxe (by positivity : (0 : ℝ) ≤ 2 / c)
      have heq : (2 / c) * (c * x / 2) = x := by field_simp
      linarith
    have hE1 : Real.exp (c * x / 2) * Real.exp (-(c * x)) = Real.exp (-((c / 2) * x)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hE2 : Real.exp (-(c * x)) ≤ Real.exp (-((c / 2) * x)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have hEpos : 0 < Real.exp (-(c * x)) := Real.exp_pos _
    have hA : 2 * x * Real.exp (-(c * x)) ≤ (4 / c) * Real.exp (-((c / 2) * x)) := by
      have : 2 * x * Real.exp (-(c * x)) ≤ 2 * ((2 / c) * Real.exp (c * x / 2)) * Real.exp (-(c * x)) := by
        apply mul_le_mul_of_nonneg_right _ hEpos.le
        linarith
      calc 2 * x * Real.exp (-(c * x)) ≤ 2 * ((2 / c) * Real.exp (c * x / 2)) * Real.exp (-(c * x)) := this
        _ = (4 / c) * (Real.exp (c * x / 2) * Real.exp (-(c * x))) := by ring
        _ = (4 / c) * Real.exp (-((c / 2) * x)) := by rw [hE1]
    have hB : 2 * Real.pi * Real.exp (-(c * x)) ≤ 2 * Real.pi * Real.exp (-((c / 2) * x)) :=
      mul_le_mul_of_nonneg_left hE2 (by positivity)
    calc (2 * x + 2 * Real.pi) * Real.exp (-(c * x))
        = 2 * x * Real.exp (-(c * x)) + 2 * Real.pi * Real.exp (-(c * x)) := by ring
      _ ≤ (4 / c) * Real.exp (-((c / 2) * x)) + 2 * Real.pi * Real.exp (-((c / 2) * x)) :=
          add_le_add hA hB
      _ = (4 / c + 2 * Real.pi) * Real.exp (-((c / 2) * x)) := by ring
  calc (x ^ J)⁻¹ * (2 * x + 2 * Real.pi) * (8 / 7) ^ J * G ^ (J + 1) * (J.factorial : ℝ)
      ≤ (2 * x + 2 * Real.pi) * G * (4 / 7) ^ J := hmain
    _ ≤ (2 * x + 2 * Real.pi) * G * Real.exp (-(c * x)) := by
          gcongr
    _ = G * ((2 * x + 2 * Real.pi) * Real.exp (-(c * x))) := by ring
    _ ≤ G * ((4 / c + 2 * Real.pi) * Real.exp (-((c / 2) * x))) := by
          gcongr
    _ = G * (4 / c + 2 * Real.pi) * Real.exp (-((c / 2) * x)) := by ring

/-- The growth bound of the coefficient families, with the explicit Gevrey constant `g`. -/
private theorem outer_growth (G M ρ Λ : ℝ) (e j : ℕ) (hG : 0 ≤ G) (hM : 0 ≤ M) (hρ : 0 ≤ ρ)
    (hΛ : 0 ≤ Λ) (g : ℝ)
    (hg : g = Λ * G + M * ρ + ρ ^ (e + 1) * (8 / 7) * G ^ 2 + 2 * (8 / 7 * G) + 1) :
    (8 / 7) ^ j * (Λ * (G ^ (j + 1) * (j.factorial : ℝ))) + (if j = 0 then M * ρ else 0) +
        ρ ^ (e + 1) * ((8 / 7) ^ (j + 1) * (G ^ (j + 1 + 1) * ((j + 1).factorial : ℝ))) ≤
      g ^ (j + 1) * (j.factorial : ℝ) := by
  have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hx0 : 0 ≤ 8 / 7 * G := by linarith
  have hX0 : 0 ≤ (8 / 7 * G) ^ j := pow_nonneg hx0 j
  have hF0 : 0 ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
  have hρe : 0 ≤ ρ ^ (e + 1) := pow_nonneg hρ _
  have hc0 : 0 ≤ ρ ^ (e + 1) * (8 / 7) * G ^ 2 :=
    mul_nonneg (mul_nonneg hρe (by norm_num)) (sq_nonneg G)
  have hKnn : 0 ≤ Λ * G + M * ρ + ρ ^ (e + 1) * (8 / 7) * G ^ 2 :=
    add_nonneg (add_nonneg (mul_nonneg hΛ hG) (mul_nonneg hM hρ)) hc0
  have hite : (if j = 0 then M * ρ else 0) ≤ (8 / 7 * G) ^ j * (j.factorial : ℝ) * (M * ρ) := by
    split_ifs with hj
    · subst hj; simp
    · exact mul_nonneg (mul_nonneg hX0 hF0) (mul_nonneg hM hρ)
  have key1 : (8 / 7) ^ j * (Λ * (G ^ (j + 1) * (j.factorial : ℝ))) + (if j = 0 then M * ρ else 0) +
      ρ ^ (e + 1) * ((8 / 7) ^ (j + 1) * (G ^ (j + 1 + 1) * ((j + 1).factorial : ℝ))) =
      Λ * G * (8 / 7 * G) ^ j * (j.factorial : ℝ) + (if j = 0 then M * ρ else 0) +
        ρ ^ (e + 1) * (8 / 7) * G ^ 2 * (8 / 7 * G) ^ j * (((j : ℝ) + 1) * (j.factorial : ℝ)) := by
    rw [hfac]; ring
  have hK_le : Λ * G + M * ρ + ρ ^ (e + 1) * (8 / 7) * G ^ 2 * ((j : ℝ) + 1) ≤
      (Λ * G + M * ρ + ρ ^ (e + 1) * (8 / 7) * G ^ 2) * ((j : ℝ) + 1) := by
    have h1 : (Λ * G + M * ρ + ρ ^ (e + 1) * (8 / 7) * G ^ 2) * ((j : ℝ) + 1) -
        (Λ * G + M * ρ + ρ ^ (e + 1) * (8 / 7) * G ^ 2 * ((j : ℝ) + 1)) =
          (Λ * G + M * ρ) * (j : ℝ) := by ring
    have h2 : 0 ≤ (Λ * G + M * ρ) * (j : ℝ) :=
      mul_nonneg (add_nonneg (mul_nonneg hΛ hG) (mul_nonneg hM hρ)) (Nat.cast_nonneg j)
    linarith
  have hj2 : ((j : ℝ) + 1) ≤ 2 ^ j := by
    have h0 : j < 2 ^ j := Nat.lt_two_pow_self
    have h1 : j + 1 ≤ 2 ^ j := h0
    exact_mod_cast h1
  have hxj : (8 / 7 * G) ^ j * ((j : ℝ) + 1) ≤ (2 * (8 / 7 * G)) ^ j := by
    have e2 : (2 * (8 / 7 * G)) ^ j = 2 ^ j * (8 / 7 * G) ^ j := mul_pow 2 (8 / 7 * G) j
    rw [e2]
    have h3 : (8 / 7 * G) ^ j * ((j : ℝ) + 1) ≤ (8 / 7 * G) ^ j * 2 ^ j :=
      mul_le_mul_of_nonneg_left hj2 hX0
    calc (8 / 7 * G) ^ j * ((j : ℝ) + 1) ≤ (8 / 7 * G) ^ j * 2 ^ j := h3
      _ = 2 ^ j * (8 / 7 * G) ^ j := by ring
  have hKg : Λ * G + M * ρ + ρ ^ (e + 1) * (8 / 7) * G ^ 2 ≤ g := by
    rw [hg]; linarith
  have hg0 : 0 ≤ g := le_trans hKnn hKg
  have hgj : (2 * (8 / 7 * G)) ^ j ≤ g ^ j := by
    apply pow_le_pow_left₀ (by linarith)
    rw [hg]; linarith
  calc (8 / 7) ^ j * (Λ * (G ^ (j + 1) * (j.factorial : ℝ))) + (if j = 0 then M * ρ else 0) +
        ρ ^ (e + 1) * ((8 / 7) ^ (j + 1) * (G ^ (j + 1 + 1) * ((j + 1).factorial : ℝ)))
      = Λ * G * (8 / 7 * G) ^ j * (j.factorial : ℝ) + (if j = 0 then M * ρ else 0) +
        ρ ^ (e + 1) * (8 / 7) * G ^ 2 * (8 / 7 * G) ^ j * (((j : ℝ) + 1) * (j.factorial : ℝ)) := key1
    _ ≤ Λ * G * (8 / 7 * G) ^ j * (j.factorial : ℝ) +
          (8 / 7 * G) ^ j * (j.factorial : ℝ) * (M * ρ) +
        ρ ^ (e + 1) * (8 / 7) * G ^ 2 * (8 / 7 * G) ^ j * (((j : ℝ) + 1) * (j.factorial : ℝ)) := by
        linarith [hite]
    _ = (8 / 7 * G) ^ j * (j.factorial : ℝ) *
          (Λ * G + M * ρ + ρ ^ (e + 1) * (8 / 7) * G ^ 2 * ((j : ℝ) + 1)) := by ring
    _ ≤ (8 / 7 * G) ^ j * (j.factorial : ℝ) *
          ((Λ * G + M * ρ + ρ ^ (e + 1) * (8 / 7) * G ^ 2) * ((j : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hK_le (mul_nonneg hX0 hF0)
    _ = (j.factorial : ℝ) * (((8 / 7 * G) ^ j * ((j : ℝ) + 1)) *
          (Λ * G + M * ρ + ρ ^ (e + 1) * (8 / 7) * G ^ 2)) := by ring
    _ ≤ (j.factorial : ℝ) * ((2 * (8 / 7 * G)) ^ j *
          (Λ * G + M * ρ + ρ ^ (e + 1) * (8 / 7) * G ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxj hKnn) hF0
    _ ≤ (j.factorial : ℝ) * (g ^ j * g) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hgj hKg hKnn (pow_nonneg hg0 _)) hF0
    _ = g ^ (j + 1) * (j.factorial : ℝ) := by ring

/-- The charge-power identity: the leading small argument has `d`-th power `q / Q`. -/
private theorem chargeArguments_zero_pow_eq (d : ℕ) (hd : d ≠ 0) (q Q : ℂ) :
    (chargeArguments d q Q 0) ^ d = q / Q := by
  show (chargePower d 1 q * chargePower d (-1) Q) ^ d = q / Q
  rw [mul_pow]
  unfold chargePower
  have h1 : ((1 : ℤ) : ℂ) / (d : ℂ) = (d : ℂ)⁻¹ := by
    push_cast; rw [one_div]
  have h2 : ((-1 : ℤ) : ℂ) / (d : ℂ) = -(d : ℂ)⁻¹ := by
    push_cast; rw [neg_div, one_div]
  rw [h1, h2, Complex.cpow_neg, inv_pow, Complex.cpow_nat_inv_pow q hd,
    Complex.cpow_nat_inv_pow Q hd, div_eq_mul_inv]

/-- The logarithm of the clock quotient is bounded by the modulus of the outer clock. -/
private theorem norm_log_sub_le_of_one_le {q Q : ℂ} (hq : 1 ≤ ‖q‖) (hqQ : ‖q‖ ≤ ‖Q‖) :
    ‖Complex.log Q - Complex.log q‖ ≤ 2 * ‖Q‖ + 2 * Real.pi := by
  have hQ1 : 1 ≤ ‖Q‖ := le_trans hq hqQ
  have hlogQ : ‖Complex.log Q‖ ≤ ‖Q‖ + Real.pi := by
    have h := norm_complex_log_le (z := Q)
    rw [abs_of_nonneg (Real.log_nonneg hQ1)] at h
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < ‖Q‖)
    linarith
  have hlogq : ‖Complex.log q‖ ≤ ‖Q‖ + Real.pi := by
    have h := norm_complex_log_le (z := q)
    rw [abs_of_nonneg (Real.log_nonneg hq)] at h
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < ‖q‖)
    linarith
  calc ‖Complex.log Q - Complex.log q‖ ≤ ‖Complex.log Q‖ + ‖Complex.log q‖ := norm_sub_le _ _
    _ ≤ 2 * ‖Q‖ + 2 * Real.pi := by linarith

/-- Near `1`, the endpoint unit has a bounded inverse, a logarithm of modulus at most `5`, and lies in
the slit plane. -/
private theorem near_one_facts {U : ℂ} (hU : ‖U - 1‖ < 1 / 8) :
    ‖U⁻¹‖ ≤ 8 / 7 ∧ ‖Complex.log U‖ ≤ 5 ∧ U ∈ Complex.slitPlane ∧ U ≠ 0 := by
  have hn : 7 / 8 ≤ ‖U‖ := by
    have h := norm_sub_norm_le (1 : ℂ) U
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hn' : ‖U‖ ≤ 9 / 8 := by
    have h := norm_sub_norm_le U (1 : ℂ)
    rw [norm_one] at h
    linarith
  have hUne : U ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hn
    linarith
  have hinv : ‖U‖⁻¹ ≤ 8 / 7 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 7 / 8) hn
    norm_num at h ⊢
    linarith
  refine ⟨?_, ?_, ?_, hUne⟩
  · rw [norm_inv]; exact hinv
  · have h1 := norm_complex_log_le (z := U)
    have hlogr : |Real.log ‖U‖| ≤ 1 := by
      rw [abs_le]
      constructor
      · have h2 := Real.one_sub_inv_le_log_of_pos (x := ‖U‖) (by linarith)
        linarith
      · have h2 := Real.log_le_sub_one_of_pos (x := ‖U‖) (by linarith)
        linarith
    have h4 := Real.pi_le_four
    linarith
  · rw [Complex.mem_slitPlane_iff]
    left
    have h1 := Complex.abs_re_le_norm (U - 1)
    rw [Complex.sub_re, Complex.one_re] at h1
    have h2 := (abs_le.mp h1).1
    linarith

/-- A sum over `range (m + 2)` of terms vanishing from index `2` on is the sum of its first two terms. -/
private theorem sum_range_add_two_of_zero {F : ℕ → ℂ} (hF : ∀ k, 2 ≤ k → F k = 0) (t : ℂ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 2), F k * t ^ k = F 0 + F 1 * t := by
  induction m with
  | zero => simp [Finset.sum_range_succ]
  | succ m ih =>
    rw [show m + 1 + 2 = (m + 2) + 1 by ring, Finset.sum_range_succ, ih, hF (m + 2) (by omega)]
    simp

/-- The coordinate projection of a pi-type is analytic. -/
private theorem analyticAt_coord (i : Fin 5) (x : Fin 5 → ℂ) :
    AnalyticAt ℂ (fun z : Fin 5 → ℂ => z i) x :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) i).analyticAt x

/-- The `Q⁻¹`-independent part of the outer coefficient, with the resonant term at order `0`. -/
private def outerEndA {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} {length : ℕ}
    {A : AdditiveSlowSeries S.slow S.ordinaryDimension length}
    (B : FormalSlowPrimitives A) (C : AdditiveACertificate K S)
    (h : (Fin 5 → ℂ) → ComplexSpace a → ℂ) (j : ℕ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a) : ℂ :=
  (outerUnit S ζ (additiveAComplexBoundedCLM C w))⁻¹ ^ j *
      ((B.polynomial 0 1 j (outerArguments S ζ (additiveAComplexBoundedCLM C w))).coeff 0 +
        (B.polynomial 0 1 j (outerArguments S ζ (additiveAComplexBoundedCLM C w))).coeff 1 *
          Complex.log (outerUnit S ζ (additiveAComplexBoundedCLM C w))) +
    (if j = 0 then h ζ w * ζ 1 else 0)

/-- The coefficient of the `q⁻¹` term of the outer series. -/
private def outerEndB {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec} {length : ℕ}
    {A : AdditiveSlowSeries S.slow S.ordinaryDimension length}
    (B : FormalSlowPrimitives A) (C : AdditiveACertificate K S) (d : ℕ) (j : ℕ)
    (ζ : Fin 5 → ℂ) (w : ComplexSpace a) : ℂ :=
  ζ 0 ^ (d - 1) * ζ 1 * (outerUnit S ζ (additiveAComplexBoundedCLM C w))⁻¹ ^ (j + 1) *
    (B.polynomial 0 1 (j + 1) (outerArguments S ζ (additiveAComplexBoundedCLM C w))).coeff 1

/-- Analyticity of the `Q⁻¹`-independent part on a domain where the endpoint unit and the
coefficient functions are analytic. -/
private theorem outerEndA_analyticAt {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    {length : ℕ} {A : AdditiveSlowSeries S.slow S.ordinaryDimension length}
    (B : FormalSlowPrimitives A) (C : AdditiveACertificate K S)
    (h : (Fin 5 → ℂ) → ComplexSpace a → ℂ) (j : ℕ) {Ω : Set ((Fin 5 → ℂ) × ComplexSpace a)}
    (hU : ∀ p ∈ Ω, AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      outerUnit S p.1 (additiveAComplexBoundedCLM C p.2)) p)
    (hUs : ∀ p ∈ Ω, outerUnit S p.1 (additiveAComplexBoundedCLM C p.2) ∈ Complex.slitPlane)
    (hcoef : ∀ i l, ∀ p ∈ Ω, AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      (B.polynomial 0 1 i (outerArguments S p.1 (additiveAComplexBoundedCLM C p.2))).coeff l) p)
    (hh : ∀ p ∈ Ω, AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => h p.1 p.2) p) :
    ∀ p ∈ Ω, AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      outerEndA B C h j p.1 p.2) p := by
  intro p hp
  have hUa := hU p hp
  have hUne : outerUnit S p.1 (additiveAComplexBoundedCLM C p.2) ≠ 0 := fun h0 =>
    Complex.zero_notMem_slitPlane (h0 ▸ hUs p hp)
  have hinv := hUa.inv hUne
  have hpow := hinv.pow j
  have hlog := hUa.clog (hUs p hp)
  have hsum := hpow.mul ((hcoef j 0 p hp).add ((hcoef j 1 p hp).mul hlog))
  simp only [outerEndA]
  by_cases hj : j = 0
  · subst hj
    simp only [ite_true]
    exact hsum.add ((hh p hp).mul ((analyticAt_coord 1 p.1).comp analyticAt_fst))
  · simp only [hj, ↓reduceIte]
    exact hsum.add analyticAt_const

/-- Analyticity of the `q⁻¹` coefficient of the outer series. -/
private theorem outerEndB_analyticAt {a : ℕ} {K : ScalarKernel a} {S : AdditiveASpec}
    {length : ℕ} {A : AdditiveSlowSeries S.slow S.ordinaryDimension length}
    (B : FormalSlowPrimitives A) (C : AdditiveACertificate K S) (d : ℕ) (j : ℕ)
    {Ω : Set ((Fin 5 → ℂ) × ComplexSpace a)}
    (hU : ∀ p ∈ Ω, AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      outerUnit S p.1 (additiveAComplexBoundedCLM C p.2)) p)
    (hUs : ∀ p ∈ Ω, outerUnit S p.1 (additiveAComplexBoundedCLM C p.2) ∈ Complex.slitPlane)
    (hcoef : ∀ i l, ∀ p ∈ Ω, AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      (B.polynomial 0 1 i (outerArguments S p.1 (additiveAComplexBoundedCLM C p.2))).coeff l) p) :
    ∀ p ∈ Ω, AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      outerEndB B C d j p.1 p.2) p := by
  intro p hp
  have hUa := hU p hp
  have hUne : outerUnit S p.1 (additiveAComplexBoundedCLM C p.2) ≠ 0 := fun h0 =>
    Complex.zero_notMem_slitPlane (h0 ▸ hUs p hp)
  have hinv := hUa.inv hUne
  simp only [outerEndB]
  have hz0 : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => p.1 0 ^ (d - 1)) p :=
    ((analyticAt_coord 0 p.1).comp analyticAt_fst).pow (d - 1)
  have hz1 : AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => p.1 1) p :=
    (analyticAt_coord 1 p.1).comp analyticAt_fst
  exact (((hz0.mul hz1).mul (hinv.pow (j + 1))).mul (hcoef (j + 1) 1 p hp))

/-- The truncated formal slope primitive at the outer endpoint, in the small arguments, is the optimal `Q⁻¹`
truncation of an outer series.
Proof sketch (bookkeeping with the resonant factor `h` given). Write `B_j X = polynomial 0 1 j X`, of log degree `≤ 1` (`log_degree`), `X = outerArguments ζ y`,
`U' = outerUnit ζ y`, `ℓ = log U'`. With `log W - log q = (log Q - log q) + ℓ`, `ζ 0^d = q/Q`, `ζ 1 = ζ 0 (log Q - log q)`
(`chargeArguments`, at the actual arguments): for `j ≥ 1`, `Q^{-j} (log Q - log q) = Q^{-(j-1)} q⁻¹ ζ 0^{d-1} ζ 1`; for `j = 0`,
`(B_0 X).coeff 1 · (log Q - log q) = h ζ w · ζ 1` (`exists_slope_resonant_factor`). Define
`outer 0 q ζ w := (B_0 X).coeff 0 + h ζ w ζ 1 + (B_0 X).coeff 1 ℓ + q⁻¹ ζ 0^{d-1} ζ 1 U'^{-1} (B_1 X).coeff 1` and for `j ≥ 1`
`outer j q ζ w := U'^{-j} ((B_j X).coeff 0 + (B_j X).coeff 1 ℓ) + q⁻¹ ζ 0^{d-1} ζ 1 U'^{-(j+1)} (B_{j+1} X).coeff 1`;
`outerFormal j 0` and `outerFormal j 1` the two parts, `outerFormal j k = 0` for `k ≥ 2`; `formalRadius := 6 r`. Analytic in
`(q, ζ, w)` (`FormalSlowPrimitives.analytic` composed with `outerArguments_analytic`, `outerArguments_slopeRoom`), Gevrey
`G^{j+1} j!` (`FormalSlowPrimitives.gevrey`, `‖U'⁻¹‖ ≤ 8/7`, `|ℓ| ≤ 1/4`, `‖q⁻¹‖ ≤ 1`, `(j+1)! ≤ 2^j j!`), `outer_formal` exact
for `J ≥ 2`. The truncation `(…).truncation 0 1 J X (log Q + ℓ) (log q)` (`FormalSlowPrimitives.truncation`, word degree `0`)
equals `∑_{j<J} Q^{-j} outer j` minus the last shifted term `Q^{-(J-1)} q⁻¹ ζ 0^{d-1} ζ 1 U'^{-J} (B_J X).coeff 1`, which is
`≤ C G^{J+1} J! ‖Q‖^{-(J-1)} ≤ C' e^{-c ‖Q‖}` in the window `J ≤ p ‖Q‖`, `p ≤ 1/(2G)`. `T := 1`.
Source: `06-additive.tex:743–765,1079–1089,1162–1196`. -/
theorem exists_slopeFormal_outer_of_factor {S : AdditiveASpec}
    {L : AdditiveALateralLinearization S} {A : AdditiveASlowCoefficientLibrary L}
    (P : AdditiveACommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveAChargeCoreFraction (additiveARoomData S)) {θ₀ s₀ α₀ κ : ℝ}
    (hθ₀ : max 1 L.geometry.threshold + 2 ≤ θ₀) (hs₀ : 1 ≤ s₀) (hα₀ : 0 < α₀)
    (hα₀t : α₀ ≤ L.geometry.tilt / 64) (hκ : 0 < κ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveACertificate K S) (upper : Bool)
    (h : (Fin 5 → ℂ) → ComplexSpace a → ℂ) (M : ℝ) (hM : 0 < M)
    (hh_an : AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => h p.1 p.2)
      (Metric.ball 0 (8 * additiveAChargeRadius (additiveASlowDenominator S)) ×ˢ
        additiveAChargeRoom C κ
          (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
          (7 / 4 * (c' * P.parameterRadius))))
    (hh_bd : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (6 * additiveAChargeRadius (additiveASlowDenominator S)),
      ∀ w ∈ additiveAChargeRoom C κ
          (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
          (7 / 4 * (c' * P.parameterRadius)), ‖h ζ w‖ ≤ M)
    (hh : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * additiveAChargeRadius (additiveASlowDenominator S)),
      ∀ w ∈ additiveAChargeRoom C κ
          (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
          (7 / 4 * (c' * P.parameterRadius)),
      ((P.formal 1 (fun _ => .slope) (fun _ => 0)).polynomial 0 1 0
          (outerArguments S ζ (additiveAComplexBoundedCLM C w))).coeff 1 = ζ 0 * h ζ w) :
    let d := additiveASlowDenominator S
    let r := additiveAChargeRadius d
    let room := additiveAChargeRoom C κ
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fiberRadius) L.geometry.tilt))
      (7 / 4 * (c' * P.parameterRadius))
    ∃ O : SlowChargeOuter r θ₀ α₀ room upper, ∃ proportion₀ : ℝ, 0 < proportion₀ ∧
      ∀ proportion : ℝ, 0 < proportion → proportion ≤ proportion₀ →
      ∃ T decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T < ‖Q‖ → ∀ w ∈ room,
      ∀ J : ℕ, proportion * ‖Q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖Q‖ →
        ‖(P.formal 1 (fun _ => .slope) (fun _ => 0)).truncation 0 1 J
                (outerArguments S (chargeArguments d q Q) (additiveAComplexBoundedCLM C w))
                (Complex.log Q + Complex.log (outerUnit S (chargeArguments d q Q) (additiveAComplexBoundedCLM C w)))
                (Complex.log q) -
            ∑ j ∈ Finset.range J, O.outer j q (chargeArguments d q Q) w * Q⁻¹ ^ j‖ ≤
          constant * Real.exp (-(decay * ‖Q‖)) := by
  intro d r room
  have hd : 0 < d := additiveASlowDenominator_pos S
  have hr : 0 < r := additiveAChargeRadius_pos d
  have hrd : r = 16 * (d : ℝ) + 32 := rfl
  have h6r : (0 : ℝ) ≤ 6 * r := by linarith
  have hpart := outerArguments_analytic (κ := κ) P hc' hcc C
  have hroom := outerArguments_slopeRoom P hc' hcc hθ₀ hs₀ hα₀ hα₀t hκ C upper
  have hUa : AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      outerUnit S p.1 (additiveAComplexBoundedCLM C p.2))
      (Metric.ball (0 : Fin 5 → ℂ) (8 * r) ×ˢ room) := hpart.1
  have hXa : AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      outerArguments S p.1 (additiveAComplexBoundedCLM C p.2))
      (Metric.ball (0 : Fin 5 → ℂ) (8 * r) ×ˢ room) := hpart.2.1
  have hUbd : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room,
      ‖outerUnit S ζ (additiveAComplexBoundedCLM C w) - 1‖ < 1 / 8 :=
    fun ζ hζ w hw => (hpart.2.2 ζ hζ w hw).1
  set B := P.formal 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => (0 : ℚ)) with hB
  have hBp : 8 * P.profileRadius ≤ B.profileRadius :=
    P.formal_profile 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => (0 : ℚ))
  have hBq : 8 * P.parameterRadius ≤ B.parameterRadius :=
    P.formal_parameter 1 (fun _ => AdditiveASlowEntry.slope) (fun _ => (0 : ℚ))
  have hPp := P.profileRadius_positive
  have hPq := P.parameterRadius_positive
  have hG : 0 < B.constant := B.constant_positive
  have hM0 : 0 ≤ M := hM.le
  have hin : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room,
      ‖fun i : Fin (S.slow.count + 1) => outerArguments S ζ (additiveAComplexBoundedCLM C w)
          (Fin.castAdd S.ordinaryDimension i)‖ < B.profileRadius ∧
        ‖(fun i : Fin S.ordinaryDimension => outerArguments S ζ (additiveAComplexBoundedCLM C w)
            (Fin.natAdd (S.slow.count + 1) i)) -
          (A.formal.series (fun _ : Fin 1 => AdditiveASlowEntry.slope)
            (fun _ => (0 : ℚ))).parameterCenter‖ < B.parameterRadius := by
    intro ζ hζ w hw
    obtain ⟨h1, h2⟩ := hroom ζ hζ w hw
    refine ⟨by linarith, ?_⟩
    show _ < _
    have h2' : ‖(fun i : Fin S.ordinaryDimension => outerArguments S ζ
        (additiveAComplexBoundedCLM C w) (Fin.natAdd (S.slow.count + 1) i)) -
          complexify S.parameterCenter‖ < 4 * (P.parameterRadius / 2) := h2
    exact lt_of_lt_of_le h2' (by linarith)
  set Ω : Set ((Fin 5 → ℂ) × ComplexSpace a) := Metric.ball (0 : Fin 5 → ℂ) (8 * r) ×ˢ room with hΩ
  have hcoef : ∀ i l : ℕ, ∀ p ∈ Ω, AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      (B.polynomial 0 1 i (outerArguments S p.1 (additiveAComplexBoundedCLM C p.2))).coeff l) p := by
    intro i l p hp
    exact AnalyticAt.comp (g := fun x => (B.polynomial 0 1 i x).coeff l)
      (f := fun p : (Fin 5 → ℂ) × ComplexSpace a =>
        outerArguments S p.1 (additiveAComplexBoundedCLM C p.2))
      (B.analytic 0 1 i l (Nat.zero_le 1) le_rfl
        (outerArguments S p.1 (additiveAComplexBoundedCLM C p.2)) (hin p.1 hp.1 p.2 hp.2))
      (hXa p hp)
  have hUs : ∀ p ∈ Ω, outerUnit S p.1 (additiveAComplexBoundedCLM C p.2) ∈ Complex.slitPlane :=
    fun p hp => (near_one_facts (hUbd p.1 hp.1 p.2 hp.2)).2.2.1
  have hUΩ : ∀ p ∈ Ω, AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      outerUnit S p.1 (additiveAComplexBoundedCLM C p.2)) p := fun p hp => hUa p hp
  have hhΩ : ∀ p ∈ Ω, AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a => h p.1 p.2) p :=
    fun p hp => hh_an p hp
  have hAan : ∀ j : ℕ, ∀ p ∈ Ω, AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      outerEndA B C h j p.1 p.2) p := fun j => outerEndA_analyticAt B C h j hUΩ hUs hcoef hhΩ
  have hBan : ∀ j : ℕ, ∀ p ∈ Ω, AnalyticAt ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      outerEndB B C d j p.1 p.2) p := fun j => outerEndB_analyticAt B C d j hUΩ hUs hcoef
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = 5 * B.constant + M * (6 * r) +
      (6 * r) ^ (d - 1 + 1) * (8 / 7) * B.constant ^ 2 + 2 * (8 / 7 * B.constant) + 1 := ⟨_, rfl⟩
  have hgrow : ∀ j : ℕ, (8 / 7 : ℝ) ^ j * (5 * (B.constant ^ (j + 1) * (j.factorial : ℝ))) +
      (if j = 0 then M * (6 * r) else 0) +
      (6 * r) ^ (d - 1 + 1) * ((8 / 7 : ℝ) ^ (j + 1) *
        (B.constant ^ (j + 1 + 1) * ((j + 1).factorial : ℝ))) ≤
      g ^ (j + 1) * (j.factorial : ℝ) := fun j =>
    outer_growth B.constant M (6 * r) 5 (d - 1) j hG.le hM0 h6r (by norm_num) g hg
  have hg1 : 1 ≤ g := by
    rw [hg]
    have h1 : 0 ≤ M * (6 * r) := mul_nonneg hM0 (by linarith)
    have h2 : 0 ≤ (6 * r) ^ (d - 1 + 1) * (8 / 7) * B.constant ^ 2 :=
      mul_nonneg (mul_nonneg (pow_nonneg h6r _) (by norm_num)) (sq_nonneg _)
    linarith [hG.le]
  have hg0 : 0 ≤ g := by linarith
  have hcoefB : ∀ i : ℕ, ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r), ∀ w ∈ room,
      ‖(B.polynomial 0 1 i (outerArguments S ζ (additiveAComplexBoundedCLM C w))).coeff 0‖ +
        ‖(B.polynomial 0 1 i (outerArguments S ζ (additiveAComplexBoundedCLM C w))).coeff 1‖ ≤
        B.constant ^ (i + 1) * (i.factorial : ℝ) := by
    intro i ζ hζ w hw
    have hgev := B.gevrey 0 1 i (outerArguments S ζ (additiveAComplexBoundedCLM C w))
      (Nat.zero_le 1) le_rfl (hin ζ hζ w hw).1 (hin ζ hζ w hw).2
    simpa [Finset.sum_range_succ] using hgev
  have hnorm6 : ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (6 * r), ‖ζ‖ ≤ 6 * r := fun ζ hζ =>
    le_of_lt (mem_ball_zero_iff.mp hζ)
  have hAbd : ∀ j : ℕ, ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (6 * r), ∀ w ∈ room,
      ‖outerEndA B C h j ζ w‖ ≤ (8 / 7 : ℝ) ^ j * (5 * (B.constant ^ (j + 1) * (j.factorial : ℝ))) +
        (if j = 0 then M * (6 * r) else 0) := by
    intro j ζ hζ w hw
    have hζ8 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) :=
      Metric.ball_subset_ball (by linarith) hζ
    obtain ⟨hU1, hU2, -, -⟩ := near_one_facts (hUbd ζ hζ8 w hw)
    have hc := hcoefB j ζ hζ8 w hw
    have hhb : ‖h ζ w‖ ≤ M := hh_bd ζ hζ w hw
    have hz1 : ‖ζ 1‖ ≤ 6 * r := le_trans (norm_le_pi_norm ζ 1) (hnorm6 ζ hζ)
    unfold outerEndA
    generalize outerUnit S ζ (additiveAComplexBoundedCLM C w) = U at hU1 hU2 ⊢
    generalize (B.polynomial 0 1 j (outerArguments S ζ (additiveAComplexBoundedCLM C w))).coeff 0 = c0 at hc ⊢
    generalize (B.polynomial 0 1 j (outerArguments S ζ (additiveAComplexBoundedCLM C w))).coeff 1 = c1 at hc ⊢
    have hA1 : ‖U⁻¹ ^ j * (c0 + c1 * Complex.log U)‖ ≤
        (8 / 7 : ℝ) ^ j * (5 * (B.constant ^ (j + 1) * (j.factorial : ℝ))) := by
      rw [norm_mul, norm_pow]
      have hin' : ‖c0 + c1 * Complex.log U‖ ≤ 5 * (B.constant ^ (j + 1) * (j.factorial : ℝ)) := by
        have h1 := norm_add_le c0 (c1 * Complex.log U)
        have h2 : ‖c1 * Complex.log U‖ ≤ ‖c1‖ * 5 := by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_left hU2 (norm_nonneg _)
        have h3 := norm_nonneg c0
        linarith
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hU1 j) hin' (norm_nonneg _) (by positivity)
    have hite : ‖(if j = 0 then h ζ w * ζ 1 else 0)‖ ≤ (if j = 0 then M * (6 * r) else 0) := by
      split_ifs with hj
      · rw [norm_mul]; exact mul_le_mul hhb hz1 (norm_nonneg _) hM0
      · simp
    exact (norm_add_le _ _).trans (add_le_add hA1 hite)
  have hBbd : ∀ j : ℕ, ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (6 * r), ∀ w ∈ room,
      ‖outerEndB B C d j ζ w‖ ≤ (6 * r) ^ (d - 1 + 1) * ((8 / 7 : ℝ) ^ (j + 1) *
        (B.constant ^ (j + 1 + 1) * ((j + 1).factorial : ℝ))) := by
    intro j ζ hζ w hw
    have hζ8 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) :=
      Metric.ball_subset_ball (by linarith) hζ
    obtain ⟨hU1, -, -, -⟩ := near_one_facts (hUbd ζ hζ8 w hw)
    have hc1 : ‖(B.polynomial 0 1 (j + 1) (outerArguments S ζ (additiveAComplexBoundedCLM C w))).coeff 1‖ ≤
        B.constant ^ (j + 1 + 1) * ((j + 1).factorial : ℝ) :=
      le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hcoefB (j + 1) ζ hζ8 w hw)
    have hz0 : ‖ζ 0‖ ≤ 6 * r := le_trans (norm_le_pi_norm ζ 0) (hnorm6 ζ hζ)
    have hz1 : ‖ζ 1‖ ≤ 6 * r := le_trans (norm_le_pi_norm ζ 1) (hnorm6 ζ hζ)
    have h6pow : 0 ≤ (6 * r) ^ (d - 1) := pow_nonneg h6r _
    unfold outerEndB
    calc ‖ζ 0 ^ (d - 1) * ζ 1 * (outerUnit S ζ (additiveAComplexBoundedCLM C w))⁻¹ ^ (j + 1) *
          (B.polynomial 0 1 (j + 1) (outerArguments S ζ (additiveAComplexBoundedCLM C w))).coeff 1‖
        = ‖ζ 0‖ ^ (d - 1) * ‖ζ 1‖ * ‖(outerUnit S ζ (additiveAComplexBoundedCLM C w))⁻¹‖ ^ (j + 1) *
            ‖(B.polynomial 0 1 (j + 1) (outerArguments S ζ (additiveAComplexBoundedCLM C w))).coeff 1‖ := by
          simp only [norm_mul, norm_pow]
      _ ≤ (6 * r) ^ (d - 1) * (6 * r) * (8 / 7 : ℝ) ^ (j + 1) *
            (B.constant ^ (j + 1 + 1) * ((j + 1).factorial : ℝ)) :=
          mul_le_mul (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz0 _) hz1
              (norm_nonneg _) h6pow)
            (pow_le_pow_left₀ (norm_nonneg _) hU1 (j + 1)) (by positivity)
            (mul_nonneg h6pow h6r)) hc1 (norm_nonneg _)
            (mul_nonneg (mul_nonneg h6pow h6r) (by positivity))
      _ = (6 * r) ^ (d - 1 + 1) * ((8 / 7 : ℝ) ^ (j + 1) *
            (B.constant ^ (j + 1 + 1) * ((j + 1).factorial : ℝ))) := by
          rw [pow_succ]; ring
  have hsum_bd : ∀ j : ℕ, ∀ ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (6 * r), ∀ w ∈ room,
      ‖outerEndA B C h j ζ w‖ + ‖outerEndB B C d j ζ w‖ ≤ g ^ (j + 1) * (j.factorial : ℝ) := by
    intro j ζ hζ w hw
    have h1 := hAbd j ζ hζ w hw
    have h2 := hBbd j ζ hζ w hw
    have h3 := hgrow j
    linarith
  have hθ3 : (3 : ℝ) ≤ θ₀ := by
    have h1 : (1 : ℝ) ≤ max 1 L.geometry.threshold := le_max_left _ _
    linarith
  have hinner : ∀ q ∈ additiveInnerRoom θ₀ α₀ upper, 1 ≤ ‖q‖ := fun q hq => by
    have hre : θ₀ < q.re := hq.1
    exact le_trans (show (1 : ℝ) ≤ q.re by linarith) (Complex.re_le_norm q)
  have hout_an : ∀ j : ℕ, AnalyticOnNhd ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
      outerEndA B C h j p.2.1 p.2.2 + p.1⁻¹ * outerEndB B C d j p.2.1 p.2.2)
      (additiveInnerRoom θ₀ α₀ upper ×ˢ Metric.ball (0 : Fin 5 → ℂ) (2 * r) ×ˢ room) := by
    intro j p hp
    have hre : θ₀ < p.1.re := hp.1.1
    have hq : p.1 ≠ 0 := fun h0 => by
      rw [h0, Complex.zero_re] at hre
      linarith
    have hΩp : p.2 ∈ Ω := ⟨Metric.ball_subset_ball (by linarith) hp.2.1, hp.2.2⟩
    have hA : AnalyticAt ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
        outerEndA B C h j p.2.1 p.2.2) p :=
      (hAan j p.2 hΩp).comp analyticAt_snd
    have hBa : AnalyticAt ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a =>
        outerEndB B C d j p.2.1 p.2.2) p :=
      (hBan j p.2 hΩp).comp analyticAt_snd
    have hinv : AnalyticAt ℂ (fun p : ℂ × (Fin 5 → ℂ) × ComplexSpace a => p.1⁻¹) p :=
      analyticAt_fst.inv hq
    exact hA.add (hinv.mul hBa)
  have hformal_an : ∀ j k : ℕ, AnalyticOnNhd ℂ (fun p : (Fin 5 → ℂ) × ComplexSpace a =>
      (if k = 0 then outerEndA B C h j p.1 p.2 else if k = 1 then outerEndB B C d j p.1 p.2 else 0))
      (Metric.ball (0 : Fin 5 → ℂ) (6 * r) ×ˢ room) := by
    intro j k p hp
    have hΩp : p ∈ Ω := ⟨Metric.ball_subset_ball (by linarith) hp.1, hp.2⟩
    by_cases hk0 : k = 0
    · subst hk0
      simp only [eq_self_iff_true, ↓reduceIte]
      exact hAan j p hΩp
    · by_cases hk1 : k = 1
      · subst hk1
        simp only [hk0, ↓reduceIte, eq_self_iff_true]
        exact hBan j p hΩp
      · simp only [hk0, hk1, ↓reduceIte]
        exact analyticAt_const
  have hformal_bd : ∀ (j k : ℕ) (ζ : Fin 5 → ℂ), ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (6 * r) →
      ∀ w ∈ room, ‖(if k = 0 then outerEndA B C h j ζ w else
        if k = 1 then outerEndB B C d j ζ w else 0)‖ ≤
        g ^ (j + k + 1) * (j.factorial : ℝ) * (k.factorial : ℝ) := by
    intro j k ζ hζ w hw
    have hs := hsum_bd j ζ hζ w hw
    have hA0 := norm_nonneg (outerEndA B C h j ζ w)
    have hB0 := norm_nonneg (outerEndB B C d j ζ w)
    have hF0 : (0 : ℝ) ≤ (j.factorial : ℝ) := Nat.cast_nonneg _
    have hpow : g ^ (j + 1) ≤ g ^ (j + 1 + 1) := pow_le_pow_right₀ hg1 (by omega)
    by_cases hk0 : k = 0
    · rw [if_pos hk0, hk0]
      simp only [add_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
      linarith
    · by_cases hk1 : k = 1
      · rw [if_neg hk0, if_pos hk1, hk1]
        simp only [Nat.factorial_one, Nat.cast_one, mul_one]
        have := mul_le_mul_of_nonneg_right hpow hF0
        linarith
      · rw [if_neg hk0, if_neg hk1, norm_zero]
        exact mul_nonneg (mul_nonneg (pow_nonneg hg0 _) hF0) (Nat.cast_nonneg _)
  have hout_bd : ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a),
      q ∈ additiveInnerRoom θ₀ α₀ upper → ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r) → w ∈ room →
      ‖outerEndA B C h j ζ w + q⁻¹ * outerEndB B C d j ζ w‖ ≤ g ^ (j + 1) * (j.factorial : ℝ) := by
    intro j q ζ w hq hζ hw
    have hζ6 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (6 * r) :=
      Metric.ball_subset_ball (by linarith) hζ
    have hqn := hinner q hq
    have hqinv : ‖q⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact inv_le_one_of_one_le₀ hqn
    calc ‖outerEndA B C h j ζ w + q⁻¹ * outerEndB B C d j ζ w‖
        ≤ ‖outerEndA B C h j ζ w‖ + ‖q⁻¹ * outerEndB B C d j ζ w‖ := norm_add_le _ _
      _ ≤ ‖outerEndA B C h j ζ w‖ + ‖outerEndB B C d j ζ w‖ := by
          rw [norm_mul]
          exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) hqinv)
      _ ≤ g ^ (j + 1) * (j.factorial : ℝ) := hsum_bd j ζ hζ6 w hw
  have hformal_approx : ∃ proportion₀ : ℝ, 0 < proportion₀ ∧ ∀ proportion : ℝ, 0 < proportion →
      proportion ≤ proportion₀ → ∃ decay constant : ℝ, 0 < decay ∧ 0 < constant ∧
      ∀ (j : ℕ) (q : ℂ) (ζ : Fin 5 → ℂ) (w : ComplexSpace a), q ∈ additiveInnerRoom θ₀ α₀ upper →
        ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (2 * r) → w ∈ room → ∀ J : ℕ,
        proportion * ‖q‖ ≤ 2 * (J : ℝ) → (J : ℝ) ≤ proportion * ‖q‖ →
        ‖(outerEndA B C h j ζ w + q⁻¹ * outerEndB B C d j ζ w) -
            ∑ k ∈ Finset.range J, (if k = 0 then outerEndA B C h j ζ w else
              if k = 1 then outerEndB B C d j ζ w else 0) * q⁻¹ ^ k‖ ≤
          constant * g ^ (j + 1) * (j.factorial : ℝ) * Real.exp (-(decay * ‖q‖)) := by
    refine ⟨1, one_pos, fun proportion hp _ => ⟨1, proportion * Real.exp (2 / proportion), one_pos,
      mul_pos hp (Real.exp_pos _), ?_⟩⟩
    intro j q ζ w hq hζ hw J hJ1 hJ2
    have hζ6 : ζ ∈ Metric.ball (0 : Fin 5 → ℂ) (6 * r) :=
      Metric.ball_subset_ball (by linarith) hζ
    have hqn := hinner q hq
    have hqpos : 0 < ‖q‖ := by linarith
    have hY0 : 0 ≤ g ^ (j + 1) * (j.factorial : ℝ) := mul_nonneg (pow_nonneg hg0 _) (Nat.cast_nonneg _)
    have hsb := hsum_bd j ζ hζ6 w hw
    have hAn := norm_nonneg (outerEndA B C h j ζ w)
    have hBle : ‖outerEndB B C d j ζ w‖ ≤ g ^ (j + 1) * (j.factorial : ℝ) := by linarith
    rcases Nat.lt_or_ge J 2 with hJ | hJ
    · interval_cases J
      · exfalso
        rw [Nat.cast_zero, mul_zero] at hJ1
        have : 0 < proportion * ‖q‖ := mul_pos hp hqpos
        linarith
      · have hsum1 : ∑ k ∈ Finset.range 1, (if k = 0 then outerEndA B C h j ζ w else
            if k = 1 then outerEndB B C d j ζ w else 0) * q⁻¹ ^ k = outerEndA B C h j ζ w := by
          simp
        rw [hsum1, add_sub_cancel_left]
        rw [Nat.cast_one] at hJ1 hJ2
        rw [mul_one] at hJ1
        have hqinv' : ‖q⁻¹‖ ≤ proportion := by
          rw [norm_inv, inv_eq_one_div, div_le_iff₀ hqpos]
          linarith
        have hE : 1 ≤ Real.exp (2 / proportion) * Real.exp (-(1 * ‖q‖)) := by
          rw [← Real.exp_add]
          apply Real.one_le_exp
          have hq2 : ‖q‖ ≤ 2 / proportion := by
            rw [le_div_iff₀ hp]; linarith
          linarith
        calc ‖q⁻¹ * outerEndB B C d j ζ w‖ = ‖q⁻¹‖ * ‖outerEndB B C d j ζ w‖ := norm_mul _ _
          _ ≤ proportion * (g ^ (j + 1) * (j.factorial : ℝ)) :=
              mul_le_mul hqinv' hBle (norm_nonneg _) hp.le
          _ = proportion * (g ^ (j + 1) * (j.factorial : ℝ)) * 1 := (mul_one _).symm
          _ ≤ proportion * (g ^ (j + 1) * (j.factorial : ℝ)) *
                (Real.exp (2 / proportion) * Real.exp (-(1 * ‖q‖))) :=
              mul_le_mul_of_nonneg_left hE (mul_nonneg hp.le hY0)
          _ = proportion * Real.exp (2 / proportion) * g ^ (j + 1) * (j.factorial : ℝ) *
                Real.exp (-(1 * ‖q‖)) := by ring
    · obtain ⟨m, rfl⟩ : ∃ m, J = m + 2 := ⟨J - 2, by omega⟩
      have hF : ∀ k : ℕ, 2 ≤ k → (if k = 0 then outerEndA B C h j ζ w else
          if k = 1 then outerEndB B C d j ζ w else 0) = 0 := by
        intro k hk
        have hk0 : k ≠ 0 := by omega
        have hk1 : k ≠ 1 := by omega
        rw [if_neg hk0, if_neg hk1]
      have hsum2 : ∑ k ∈ Finset.range (m + 2), (if k = 0 then outerEndA B C h j ζ w else
            if k = 1 then outerEndB B C d j ζ w else 0) * q⁻¹ ^ k =
          outerEndA B C h j ζ w + outerEndB B C d j ζ w * q⁻¹ :=
        (sum_range_add_two_of_zero (F := fun k => if k = 0 then outerEndA B C h j ζ w else
          if k = 1 then outerEndB B C d j ζ w else 0) hF q⁻¹ m).trans (by simp)
      rw [hsum2]
      have hz : outerEndA B C h j ζ w + q⁻¹ * outerEndB B C d j ζ w -
          (outerEndA B C h j ζ w + outerEndB B C d j ζ w * q⁻¹) = 0 := by ring
      rw [hz, norm_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hp.le (Real.exp_pos _).le)
        (pow_nonneg hg0 _)) (Nat.cast_nonneg _)) (Real.exp_pos _).le
  refine ⟨⟨fun j q ζ w => outerEndA B C h j ζ w + q⁻¹ * outerEndB B C d j ζ w,
      fun j k ζ w => (if k = 0 then outerEndA B C h j ζ w else
        if k = 1 then outerEndB B C d j ζ w else 0),
      6 * r, (by linarith), g, hg1, hout_an,
      fun j q ζ w hq hζ hw => hout_bd j q ζ w hq hζ hw,
      hformal_an,
      fun j k ζ w hζ hw => hformal_bd j k ζ hζ w hw,
      hformal_approx⟩, 1 / (2 * B.constant), div_pos one_pos (by linarith), ?_⟩
  intro proportion hp hpl
  have hlog : 0 < Real.log (7 / 4) := Real.log_pos (by norm_num)
  have hc0 : 0 < (proportion / 2) * Real.log (7 / 4) := mul_pos (by linarith) hlog
  have hGp : 2 * B.constant * proportion ≤ 1 := by
    have h := (le_div_iff₀ (mul_pos two_pos hG)).mp hpl
    linarith
  refine ⟨0, ((proportion / 2) * Real.log (7 / 4)) / 2,
    B.constant * (4 / ((proportion / 2) * Real.log (7 / 4)) + 2 * Real.pi),
    div_pos hc0 two_pos, mul_pos hG (add_pos (div_pos four_pos hc0) (by positivity)), ?_⟩
  intro q Q hqQ hT w hw J hJ1 hJ2
  have hqre : θ₀ < q.re := hqQ.1
  have hqinner : q ∈ additiveInnerRoom θ₀ α₀ upper := ⟨hqre, hqQ.2.2.2.1⟩
  have hQq : 3 * ‖q‖ < ‖Q‖ := hqQ.2.1
  have hqr : θ₀ < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hqn1s : 1 < ‖q‖ := by linarith
  have hqn1 : 1 ≤ ‖q‖ := hqn1s.le
  have hqn : ‖q‖ ≤ ‖Q‖ := by linarith [norm_nonneg q]
  have hQn1 : 1 < ‖Q‖ := by linarith
  have hqn0 : 0 < ‖q‖ := by linarith
  have hQn0 : 0 < ‖Q‖ := by linarith
  have hqne : q ≠ 0 := norm_pos_iff.mp hqn0
  have hQne : Q ≠ 0 := norm_pos_iff.mp hQn0
  have hJ0 : J ≠ 0 := by
    rintro rfl
    rw [Nat.cast_zero, mul_zero] at hJ1
    have : 0 < proportion * ‖Q‖ := mul_pos hp hQn0
    linarith
  obtain ⟨n, rfl⟩ : ∃ n, J = n + 1 := ⟨J - 1, by omega⟩
  have hζ8 : chargeArguments d q Q ∈ Metric.ball (0 : Fin 5 → ℂ) (8 * r) := by
    refine Metric.ball_subset_ball ?_ (outerChargeArguments_mem_ball hd hqn1s hQn1 hqn)
    rw [hrd]
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hXin := hin (chargeArguments d q Q) hζ8 w hw
  obtain ⟨hU1, hU2, -, hUne⟩ := near_one_facts (hUbd (chargeArguments d q Q) hζ8 w hw)
  have hh' : (B.polynomial 0 1 0 (outerArguments S (chargeArguments d q Q)
      (additiveAComplexBoundedCLM C w))).coeff 1 = chargeArguments d q Q 0 * h (chargeArguments d q Q) w :=
    hh (chargeArguments d q Q) hζ8 w hw
  have hzpow : (chargeArguments d q Q 0) ^ d = q / Q := chargeArguments_zero_pow_eq d hd.ne' q Q
  have hQi : Q⁻¹ = q⁻¹ * chargeArguments d q Q 0 ^ (d - 1 + 1) := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ d), hzpow, div_eq_mul_inv, ← mul_assoc,
      inv_mul_cancel₀ hqne, one_mul]
  have hζ1 : chargeArguments d q Q 1 = chargeArguments d q Q 0 * (Complex.log Q - Complex.log q) := rfl
  have hid := outer_remainder_identity (d - 1) n q Q (chargeArguments d q Q 0)
    (chargeArguments d q Q 1) (Complex.log Q - Complex.log q)
    (Complex.log (outerUnit S (chargeArguments d q Q) (additiveAComplexBoundedCLM C w)))
    (h (chargeArguments d q Q) w)
    (outerUnit S (chargeArguments d q Q) (additiveAComplexBoundedCLM C w))
    (fun j => (B.polynomial 0 1 j (outerArguments S (chargeArguments d q Q)
      (additiveAComplexBoundedCLM C w))).coeff 0)
    (fun j => (B.polynomial 0 1 j (outerArguments S (chargeArguments d q Q)
      (additiveAComplexBoundedCLM C w))).coeff 1)
    hζ1 hh' hQi
  have hdeg : slowWordDegree (A.formal.series (fun _ : Fin 1 => AdditiveASlowEntry.slope)
      (fun _ => (0 : ℚ))).degree 0 1 = 0 := by
    simp [slowWordDegree, AdditiveAFormalCoefficients.series]
  have htrunc : B.truncation 0 1 (n + 1) (outerArguments S (chargeArguments d q Q)
      (additiveAComplexBoundedCLM C w))
      (Complex.log Q + Complex.log (outerUnit S (chargeArguments d q Q)
        (additiveAComplexBoundedCLM C w))) (Complex.log q) =
      ∑ j ∈ Finset.range (n + 1), (Q⁻¹ * (outerUnit S (chargeArguments d q Q)
        (additiveAComplexBoundedCLM C w))⁻¹) ^ j *
        ((B.polynomial 0 1 j (outerArguments S (chargeArguments d q Q)
          (additiveAComplexBoundedCLM C w))).coeff 0 +
          (B.polynomial 0 1 j (outerArguments S (chargeArguments d q Q)
            (additiveAComplexBoundedCLM C w))).coeff 1 *
            ((Complex.log Q - Complex.log q) + Complex.log (outerUnit S (chargeArguments d q Q)
              (additiveAComplexBoundedCLM C w)))) := by
    unfold FormalSlowPrimitives.truncation
    rw [hdeg, Rat.cast_zero, zero_mul, Complex.exp_zero, one_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hexp : Complex.exp (-(Complex.log Q + Complex.log (outerUnit S (chargeArguments d q Q)
        (additiveAComplexBoundedCLM C w)))) = Q⁻¹ * (outerUnit S (chargeArguments d q Q)
        (additiveAComplexBoundedCLM C w))⁻¹ := by
      rw [Complex.exp_neg, Complex.exp_add, Complex.exp_log hQne, Complex.exp_log hUne, mul_inv]
    have hdeg1 : (B.polynomial 0 1 j (outerArguments S (chargeArguments d q Q)
        (additiveAComplexBoundedCLM C w))).natDegree < 2 := by
      have := B.log_degree 0 1 j (outerArguments S (chargeArguments d q Q)
        (additiveAComplexBoundedCLM C w)) (Nat.zero_le 1) le_rfl hXin.1 hXin.2
      omega
    have heval : (B.polynomial 0 1 j (outerArguments S (chargeArguments d q Q)
        (additiveAComplexBoundedCLM C w))).eval
          (Complex.log Q + Complex.log (outerUnit S (chargeArguments d q Q)
            (additiveAComplexBoundedCLM C w)) - Complex.log q) =
        (B.polynomial 0 1 j (outerArguments S (chargeArguments d q Q)
          (additiveAComplexBoundedCLM C w))).coeff 0 +
          (B.polynomial 0 1 j (outerArguments S (chargeArguments d q Q)
            (additiveAComplexBoundedCLM C w))).coeff 1 *
            ((Complex.log Q - Complex.log q) + Complex.log (outerUnit S (chargeArguments d q Q)
              (additiveAComplexBoundedCLM C w))) := by
      rw [Polynomial.eval_eq_sum_range' hdeg1]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add]
      ring
    rw [hexp, heval]
  have hfin : B.truncation 0 1 (n + 1) (outerArguments S (chargeArguments d q Q)
      (additiveAComplexBoundedCLM C w))
      (Complex.log Q + Complex.log (outerUnit S (chargeArguments d q Q)
        (additiveAComplexBoundedCLM C w))) (Complex.log q) -
      ∑ j ∈ Finset.range (n + 1), (outerEndA B C h j (chargeArguments d q Q) w +
          q⁻¹ * outerEndB B C d j (chargeArguments d q Q) w) * Q⁻¹ ^ j =
      -(Q⁻¹ ^ (n + 1) * (Complex.log Q - Complex.log q) *
          (outerUnit S (chargeArguments d q Q) (additiveAComplexBoundedCLM C w))⁻¹ ^ (n + 1) *
          (B.polynomial 0 1 (n + 1) (outerArguments S (chargeArguments d q Q)
            (additiveAComplexBoundedCLM C w))).coeff 1) := by
    rw [htrunc]
    exact hid
  have hc1J : ‖(B.polynomial 0 1 (n + 1) (outerArguments S (chargeArguments d q Q)
      (additiveAComplexBoundedCLM C w))).coeff 1‖ ≤
      B.constant ^ (n + 1 + 1) * ((n + 1).factorial : ℝ) :=
    le_trans (le_add_of_nonneg_left (norm_nonneg _)) (hcoefB (n + 1) (chargeArguments d q Q) hζ8 w hw)
  have hL := norm_log_sub_le_of_one_le hqn1 hqn
  have hQinv : ‖Q⁻¹ ^ (n + 1)‖ = (‖Q‖ ^ (n + 1))⁻¹ := by rw [norm_pow, norm_inv, inv_pow]
  have hUinv : ‖(outerUnit S (chargeArguments d q Q) (additiveAComplexBoundedCLM C w))⁻¹ ^ (n + 1)‖ ≤
      (8 / 7 : ℝ) ^ (n + 1) := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hU1 _
  have hmid : ‖-(Q⁻¹ ^ (n + 1) * (Complex.log Q - Complex.log q) *
          (outerUnit S (chargeArguments d q Q) (additiveAComplexBoundedCLM C w))⁻¹ ^ (n + 1) *
          (B.polynomial 0 1 (n + 1) (outerArguments S (chargeArguments d q Q)
            (additiveAComplexBoundedCLM C w))).coeff 1)‖ ≤
      (‖Q‖ ^ (n + 1))⁻¹ * (2 * ‖Q‖ + 2 * Real.pi) * (8 / 7 : ℝ) ^ (n + 1) *
        B.constant ^ (n + 1 + 1) * ((n + 1).factorial : ℝ) := by
    rw [norm_neg, norm_mul, norm_mul, norm_mul, hQinv]
    have s1 : (‖Q‖ ^ (n + 1))⁻¹ * ‖Complex.log Q - Complex.log q‖ ≤
        (‖Q‖ ^ (n + 1))⁻¹ * (2 * ‖Q‖ + 2 * Real.pi) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    have s2 := mul_le_mul s1 hUinv (norm_nonneg _) (by positivity)
    have s3 := mul_le_mul s2 hc1J (norm_nonneg _) (by positivity)
    exact le_of_le_of_eq s3 (by ring)
  have hrem := outer_remainder_exp B.constant proportion ‖Q‖ (n + 1) hG hp
    hGp hQn1.le hJ1 hJ2
  calc ‖B.truncation 0 1 (n + 1) (outerArguments S (chargeArguments d q Q)
        (additiveAComplexBoundedCLM C w))
        (Complex.log Q + Complex.log (outerUnit S (chargeArguments d q Q)
          (additiveAComplexBoundedCLM C w))) (Complex.log q) -
      ∑ j ∈ Finset.range (n + 1), (outerEndA B C h j (chargeArguments d q Q) w +
          q⁻¹ * outerEndB B C d j (chargeArguments d q Q) w) * Q⁻¹ ^ j‖
      = ‖-(Q⁻¹ ^ (n + 1) * (Complex.log Q - Complex.log q) *
          (outerUnit S (chargeArguments d q Q) (additiveAComplexBoundedCLM C w))⁻¹ ^ (n + 1) *
          (B.polynomial 0 1 (n + 1) (outerArguments S (chargeArguments d q Q)
            (additiveAComplexBoundedCLM C w))).coeff 1)‖ := by rw [hfin]
    _ ≤ (‖Q‖ ^ (n + 1))⁻¹ * (2 * ‖Q‖ + 2 * Real.pi) * (8 / 7 : ℝ) ^ (n + 1) *
        B.constant ^ (n + 1 + 1) * ((n + 1).factorial : ℝ) := hmid
    _ ≤ _ := hrem


end Hilbert16.AdditiveA
