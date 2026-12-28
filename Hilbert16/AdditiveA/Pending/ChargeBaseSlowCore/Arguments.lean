import Hilbert16.AdditiveA.ChargeCoreFraction
import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ChargeParts
import Hilbert16.AdditiveA.ComplexPassage
/-! # The small arguments of a clock pair of the wide clock room -/

noncomputable section

namespace Hilbert16.AdditiveA

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The norm of the leading small argument: `‖q^{1/d} Q^{-1/d}‖ = (‖Q‖ / ‖q‖)^{-1/d}` for nonzero
`q` and `Q`. -/
private theorem norm_chargePower_prod_eq (d : ℕ) {q Q : ℂ} (hqn0 : 0 < ‖q‖) (hQn0 : 0 < ‖Q‖)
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
private theorem chargeArguments_mem_ball_of_norm {d : ℕ} (hd : 0 < d) {q Q : ℂ}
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
  have hprod_eq := norm_chargePower_prod_eq d hqn0 hQn0 hqne hQne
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

/-- On the wide clock room beyond threshold `1` the five small arguments lie in the ball of radius
`2 * additiveAChargeRadius d`, and the ratio cap `128` holds at every anchor `R ≤ 8 ‖Q‖`.
Proof sketch: as `chargeArguments_mem_ball` (ChargeParts.lean:98) with `3 ‖q‖ < ‖Q‖` in place of
`4 ‖q‖ < ‖Q‖` (only `1 < ‖Q‖ / ‖q‖`, `1 < ‖q‖` are used there; the bound `d + 4 < r / 2` is unchanged, and
`r / 2 < 2 r`). For the cap: `‖q^{1/d} Q^{-1/d}‖ = ‖q‖^{1/d} ‖Q‖^{-1/d}` (`Complex.norm_cpow_eq_rpow_re_of_ne_zero`,
`q, Q ≠ 0`), so `‖ζ 0‖ ^ d = ‖q‖ / ‖Q‖` (`Real.rpow_natCast`, `← Real.rpow_mul`) and
`‖ζ 0‖ ^ d * R ≤ (‖q‖ / ‖Q‖) * 8 ‖Q‖ = 8 ‖q‖ < 128 ‖q‖` (also when `R ≤ 0`).
Source: `06-additive.tex:1077–1078,1212–1252`. -/
theorem chargeArguments_wide {d : ℕ} (hd : 0 < d) {θ s α : ℝ} (hθ : 1 ≤ θ) (upper : Bool)
    {q Q : ℂ} (hqQ : (q, Q) ∈ additiveWideClockRoom θ s α upper) {R : ℝ}
    (hR : R ≤ 4 * 2 * ‖Q‖) :
    chargeArguments d q Q ∈ Metric.ball 0 (2 * additiveAChargeRadius d) ∧
      ‖chargeArguments d q Q 0‖ ^ d * R < 128 * ‖q‖ := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd0ne : (d : ℝ) ≠ 0 := hd0.ne'
  have hqre : 1 < q.re := lt_of_le_of_lt hθ hqQ.1
  have hqn1 : 1 < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hQ3 : 3 * ‖q‖ < ‖Q‖ := hqQ.2.1
  have hQn1 : 1 < ‖Q‖ := by linarith [norm_nonneg q]
  have hratio_le : ‖q‖ ≤ ‖Q‖ := by linarith [norm_nonneg q]
  have hqn0 : 0 < ‖q‖ := lt_trans zero_lt_one hqn1
  have hQn0 : 0 < ‖Q‖ := lt_trans zero_lt_one hQn1
  have hqne : q ≠ 0 := norm_pos_iff.mp hqn0
  have hQne : Q ≠ 0 := norm_pos_iff.mp hQn0
  have hball := chargeArguments_mem_ball_of_norm hd hqn1 hQn1 hratio_le
  refine ⟨?_, ?_⟩
  · refine Metric.ball_subset_ball ?_ hball
    unfold additiveAChargeRadius
    have hdnn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    linarith
  · have hz0 : chargeArguments d q Q 0 = chargePower d 1 q * chargePower d (-1) Q := rfl
    have hnorm0 : ‖chargeArguments d q Q 0‖ = (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) := by
      rw [hz0]
      exact norm_chargePower_prod_eq d hqn0 hQn0 hqne hQne
    have hratio_pos : 0 < ‖Q‖ / ‖q‖ := div_pos hQn0 hqn0
    have hpow : ‖chargeArguments d q Q 0‖ ^ d = ‖q‖ / ‖Q‖ := by
      rw [hnorm0, ← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le,
        show (-1 : ℝ) / (d : ℝ) * (d : ℝ) = -1 by field_simp, Real.rpow_neg_one, inv_div]
    have hcap : ‖chargeArguments d q Q 0‖ ^ d * R ≤
        ‖chargeArguments d q Q 0‖ ^ d * (4 * 2 * ‖Q‖) :=
      mul_le_mul_of_nonneg_left hR (by positivity)
    have hmul : ‖chargeArguments d q Q 0‖ ^ d * (4 * 2 * ‖Q‖) = 8 * ‖q‖ := by
      rw [hpow, div_mul_eq_mul_div, div_eq_iff hQn0.ne']
      ring
    calc ‖chargeArguments d q Q 0‖ ^ d * R ≤ ‖chargeArguments d q Q 0‖ ^ d * (4 * 2 * ‖Q‖) := hcap
      _ = 8 * ‖q‖ := hmul
      _ < 128 * ‖q‖ := by linarith

end Hilbert16.AdditiveA
