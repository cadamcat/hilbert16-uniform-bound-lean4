import Hilbert16.AdditiveA.ChargeData
import Hilbert16.AdditiveA.ComplexPassage
import Hilbert16.AdditiveA.PassageDefs
import Hilbert16.AdditiveA.PassagePath
import Hilbert16.AdditiveA.PassageSector
import Hilbert16.AdditiveA.Pending.BoundedFixedPoint
import Hilbert16.AdditiveA.Pending.FiberRemainderAnalytic
import Hilbert16.AdditiveA.Pending.InverseActionDeriv
import Hilbert16.AdditiveA.Pending.LogDivSector
import Hilbert16.AdditiveA.Pending.PassageSectorWide
import Hilbert16.AdditiveA.Pending.PolygonObstacle
import Hilbert16.AdditiveA.Pending.PrincipalLog
import Hilbert16.AdditiveB.ChargeDescription
import Hilbert16.AdditiveB.ComplexPassage
import Hilbert16.AdditiveB.PassageDefs
import Hilbert16.AdditivePrimitives.ParametricJets
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveLibraries.AdditiveBCommonPrimitives
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditiveLateralGeometry
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.Domain
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.InnerRoom
import Hilbert16.Blueprint.Elimination.AdditiveLinearization.LateralSlowProfiles
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBCompositionCoefficient
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBDriftProduct
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldTaylor
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBFieldValue
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBParameterDomain
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBPoint
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBResidualTransformation
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveBRoomData2
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastIndex
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastPower
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveImbalance
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveLeftCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveRightCharge
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FastMonomial
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.AdditiveResidual.TransformConstantZero
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBFormalCoefficients
import Hilbert16.Blueprint.Elimination.AdditiveResidualSlow.AdditiveBSlowCoefficientLibrary
import Hilbert16.Blueprint.Elimination.FormalPrimitives.AdditiveSlowWeight
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ComplexProfileJet
import Hilbert16.Blueprint.Elimination.FormalPrimitives.ProfileTaylorCoefficient
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerFastDimension
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerLeftCharge
import Hilbert16.Blueprint.Elimination.OneRateNormalization.LayerRightCharge
import Hilbert16.Blueprint.Elimination.RadialPrimitives.RadialProfileBox
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.OneRateLayers.CoefficientBasics
import Hilbert16.OneRateLayers.NormalResidualDefs
import Hilbert16.OneRateLayers.Pending.AnalyticVolterra
import Hilbert16.OneRateLayers.Pending.ChargeVanishingBound
import Hilbert16.OneRateLayers.Pending.CoefficientProduct
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
import Hilbert16.OneRateLayers.Pending.ParamDerivCoefficient
import Hilbert16.OneRateLayers.Pending.PolynomialCoefficient
import Hilbert16.OneRateLayers.Pending.ScaleCoefficient
import Hilbert16.OneRateLayers.Pending.SeriesCoefficient
import Hilbert16.OneRateLayers.Pending.TaylorRemainder
import Hilbert16.OneRateLayers.Pending.UniformLimitAnalytic
import Hilbert16.OneRateLayers.Pending.WeightedVanishing
import Hilbert16.OneRateLayers.ReducedSystemDefs
import Hilbert16.OneRateLayers.ResidualCoefficients
import Hilbert16.OneRateLayers.ResidualSeries
/-!
# The truncated residual flow and its Cauchy charge expansion

The common denominator, the small-argument radius and the rooms of the charge description of the
continued residual passage; the truncated balanced flow with a dummy charge variable, its Gronwall
comparison with the passage, and the Cauchy extraction of the charge coefficients through a fixed
charge budget (steps (a)–(e) of the residual expansion).

Source: `06-additive.tex:1090–1160`.
-/

noncomputable section

namespace Hilbert16.AdditiveB

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.AdditiveA (additiveAClockRoom additiveInnerRoom chargeArguments chargePower
  chargeFringeSum chargeFringeTerm chargeSeries chargeProfileSum chargeBoundedTerm inverseAction)
open scoped BigOperators

/-! ### 1. Common denominator, small-argument radius, and clock-room ball bound -/

/-- Common denominator of the rational slow exponents and fast powers of `S`.
Source: `06-additive.tex:1212–1252`. -/
def additiveBDenominator (S : AdditiveBSpec) : ℕ :=
  (∏ j : Fin S.slow.count, (S.slow.exponent j).den) *
    (∏ j : Fin S.left.count, (S.leftPower j).den) *
    (∏ j : Fin S.right.count, (S.rightPower j).den)

theorem additiveBDenominator_pos (S : AdditiveBSpec) :
    0 < additiveBDenominator S := by
  unfold additiveBDenominator
  refine mul_pos (mul_pos ?_ ?_) ?_
  · exact Finset.prod_pos fun j _ => (S.slow.exponent j).pos
  · exact Finset.prod_pos fun j _ => (S.leftPower j).pos
  · exact Finset.prod_pos fun j _ => (S.rightPower j).pos

private theorem additiveBDenominator_dvd_slow (S : AdditiveBSpec) (j : Fin S.slow.count) :
    (S.slow.exponent j).den ∣ additiveBDenominator S := by
  unfold additiveBDenominator
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _) _

private theorem additiveBDenominator_dvd_left (S : AdditiveBSpec) (j : Fin S.left.count) :
    (S.leftPower j).den ∣ additiveBDenominator S := by
  unfold additiveBDenominator
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _) _

private theorem additiveBDenominator_dvd_right (S : AdditiveBSpec) (j : Fin S.right.count) :
    (S.rightPower j).den ∣ additiveBDenominator S := by
  unfold additiveBDenominator
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _

/-- Polydisc radius covering `chargeArguments d q Q` on every lateral clock room. -/
def additiveBChargeRadius (d : ℕ) : ℝ := 16 * (d : ℝ) + 32

theorem additiveBChargeRadius_pos (d : ℕ) : 0 < additiveBChargeRadius d := by
  unfold additiveBChargeRadius; positivity

private lemma norm_chargePower_eq_local (d : ℕ) (j : ℤ) {z : ℂ} (hz : z ≠ 0) :
    ‖chargePower d j z‖ = ‖z‖ ^ ((j : ℝ) / (d : ℝ)) := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  unfold chargePower
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
  have hre : (Complex.log z * ((j : ℂ) / (d : ℂ))).re = Real.log ‖z‖ * ((j : ℝ) / (d : ℝ)) := by
    have hdiv : ((j : ℂ) / (d : ℂ)) = (((j : ℝ) / (d : ℝ) : ℝ) : ℂ) := by push_cast; rfl
    rw [hdiv, mul_comm, Complex.re_ofReal_mul, Complex.log_re, mul_comm]
  rw [hre, ← Real.rpow_def_of_pos hzn]

private lemma norm_complex_log_le_local {z : ℂ} :
    ‖Complex.log z‖ ≤ |Real.log ‖z‖| + Real.pi := by
  calc ‖Complex.log z‖
      = ‖((Complex.log z).re : ℂ) + ((Complex.log z).im : ℂ) * Complex.I‖ := by
          rw [Complex.re_add_im]
    _ ≤ ‖((Complex.log z).re : ℂ)‖ + ‖((Complex.log z).im : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.log ‖z‖| + |z.arg| := by
          rw [Complex.log_re, Complex.log_im, Complex.norm_real, Real.norm_eq_abs,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    _ ≤ |Real.log ‖z‖| + Real.pi := by linarith [Complex.abs_arg_le_pi z]

private lemma rpow_neg_inv_mul_log_le_local {d : ℕ} (hd : 0 < d) {x : ℝ} (hx : 1 ≤ x) :
    x ^ ((-1 : ℝ) / (d : ℝ)) * Real.log x ≤ (d : ℝ) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  set y : ℝ := x ^ (1 / (d : ℝ)) with hydef
  have hy0 : 0 < y := Real.rpow_pos_of_pos hx0 _
  have hlogy : Real.log y ≤ y := by linarith [Real.log_le_sub_one_of_pos hy0]
  have hlogx : Real.log y = (1 / (d : ℝ)) * Real.log x := Real.log_rpow hx0 (1 / (d : ℝ))
  have h1 : Real.log x ≤ (d : ℝ) * y := by
    have hmul := mul_le_mul_of_nonneg_left hlogy hd0.le
    rw [hlogx] at hmul
    have hcancel : (d : ℝ) * ((1 / (d : ℝ)) * Real.log x) = Real.log x := by
      field_simp [hd0.ne']
    linarith
  have hinv : x ^ ((-1 : ℝ) / (d : ℝ)) = y⁻¹ := by
    rw [hydef, show (-1 : ℝ) / (d : ℝ) = -(1 / (d : ℝ)) by ring, Real.rpow_neg hx0.le]
  rw [hinv]
  calc y⁻¹ * Real.log x ≤ y⁻¹ * ((d : ℝ) * y) :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hy0.le)
    _ = (d : ℝ) := by field_simp [hy0.ne']

/-- On any lateral clock room beyond threshold `1`, the five small analytic arguments
`chargeArguments d q Q` lie in the open ball of radius `additiveBChargeRadius d / 2`.
Source: `06-additive.tex:1212–1252`. -/
theorem additiveB_chargeArguments_mem_ball {d : ℕ} (hd : 0 < d) {θ s α : ℝ} (hθ : 1 ≤ θ)
    (upper : Bool) {q Q : ℂ} (hqQ : (q, Q) ∈ additiveAClockRoom θ s α upper) :
    chargeArguments d q Q ∈ Metric.ball 0 (additiveBChargeRadius d / 2) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hqre : 1 < q.re := lt_of_le_of_lt hθ hqQ.1
  have hqn1 : 1 < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hqn0 : 0 < ‖q‖ := lt_trans zero_lt_one hqn1
  have hqne : q ≠ 0 := norm_pos_iff.mp hqn0
  have hQ4 : 4 * ‖q‖ < ‖Q‖ := hqQ.2.1
  have hQn1 : 1 < ‖Q‖ := by linarith
  have hQn0 : 0 < ‖Q‖ := lt_trans zero_lt_one hQn1
  have hQne : Q ≠ 0 := norm_pos_iff.mp hQn0
  have hratio_ge : 1 ≤ ‖Q‖ / ‖q‖ := by
    rw [one_le_div hqn0]; linarith
  have hratio_pos : 0 < ‖Q‖ / ‖q‖ := div_pos hQn0 hqn0
  have hprod_eq : ‖chargePower d 1 q * chargePower d (-1) Q‖ =
      (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) := by
    rw [norm_mul, norm_chargePower_eq_local d 1 hqne, norm_chargePower_eq_local d (-1) hQne]
    simp only [Int.cast_one, Int.cast_neg]
    have hq_inv : ‖q‖ ^ ((1 : ℝ) / (d : ℝ)) = (‖q‖ ^ ((-1 : ℝ) / (d : ℝ)))⁻¹ := by
      rw [show (-1 : ℝ) / (d : ℝ) = -((1 : ℝ) / (d : ℝ)) by ring, Real.rpow_neg hqn0.le, inv_inv]
    rw [hq_inv, mul_comm, ← div_eq_mul_inv,
      ← Real.div_rpow hQn0.le hqn0.le ((-1 : ℝ) / (d : ℝ))]
  have hneg_exp : (-1 : ℝ) / (d : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) hd0.le
  have hprod_le_one : (‖Q‖ / ‖q‖) ^ ((-1 : ℝ) / (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hratio_ge hneg_exp
  have hQpow_le_one : ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hQn1.le hneg_exp
  have hqpow_le_one : ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hqn1.le hneg_exp
  have hQpow_le_qpow : ‖Q‖ ^ ((-1 : ℝ) / (d : ℝ)) ≤ ‖q‖ ^ ((-1 : ℝ) / (d : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hqn0 (by linarith) hneg_exp
  have hrad_half : additiveBChargeRadius d / 2 = 8 * (d : ℝ) + 16 := by
    unfold additiveBChargeRadius; ring
  rw [Metric.mem_ball, dist_zero_right, hrad_half]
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
    have h1 := rpow_neg_inv_mul_log_le_local hd hratio_ge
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
    rw [norm_mul, norm_chargePower_eq_local d (-1) hQne]
    simp only [Int.cast_neg, Int.cast_one]
    have hlogQ : ‖Complex.log Q‖ ≤ Real.log ‖Q‖ + Real.pi := by
      have := @norm_complex_log_le_local Q
      rwa [abs_of_nonneg (Real.log_nonneg hQn1.le)] at this
    have h1 := rpow_neg_inv_mul_log_le_local hd hQn1.le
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
    rw [norm_mul, norm_chargePower_eq_local d (-1) hQne]
    simp only [Int.cast_neg, Int.cast_one]
    have hlogq : ‖Complex.log q‖ ≤ Real.log ‖q‖ + Real.pi := by
      have := @norm_complex_log_le_local q
      rwa [abs_of_nonneg (Real.log_nonneg hqn1.le)] at this
    have h1 := rpow_neg_inv_mul_log_le_local hd hqn1.le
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
    rw [norm_mul, norm_chargePower_eq_local d (-1) hqne]
    simp only [Int.cast_neg, Int.cast_one]
    have hlogq : ‖Complex.log q‖ ≤ Real.log ‖q‖ + Real.pi := by
      have := @norm_complex_log_le_local q
      rwa [abs_of_nonneg (Real.log_nonneg hqn1.le)] at this
    have h1 := rpow_neg_inv_mul_log_le_local hd hqn1.le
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

/-! ### 2. Room choice, passage-domain inclusion, and properties of `additiveBChargeBase` -/

def additiveBChargeTheta0 {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} {P : AdditiveBCommonPrimitives A} {c' θ : ℝ}
    (Pc : AdditiveBComplexPassage P c' θ) : ℝ :=
  max 3 Pc.threshold

def additiveBChargeTheta' {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} {P : AdditiveBCommonPrimitives A} {c' : ℝ}
    (θ : ℝ) (Pc : AdditiveBComplexPassage P c' θ) : ℝ :=
  max θ (additiveBChargeTheta0 Pc)

def additiveBChargeSlope0 (S : AdditiveBSpec) {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} {P : AdditiveBCommonPrimitives A} {c' θ : ℝ}
    (Pc : AdditiveBComplexPassage P c' θ) : ℝ :=
  max Pc.slope (2 * passageMargin (additiveBRoomData S) + 1)

def additiveBChargeAngle0 {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} {P : AdditiveBCommonPrimitives A} {c' θ : ℝ}
    (Pc : AdditiveBComplexPassage P c' θ) : ℝ :=
  min (Pc.angle / 2) (1 / 1024)

lemma le_additiveBChargeTheta' {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} {P : AdditiveBCommonPrimitives A} {c' θ : ℝ}
    (Pc : AdditiveBComplexPassage P c' θ) :
    θ ≤ additiveBChargeTheta' θ Pc :=
  le_max_left _ _

lemma threshold_le_additiveBChargeTheta0 {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (Pc : AdditiveBComplexPassage P c' θ) :
    Pc.threshold ≤ additiveBChargeTheta0 Pc :=
  le_max_right _ _

private lemma three_le_additiveBChargeTheta0 {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (Pc : AdditiveBComplexPassage P c' θ) :
    3 ≤ additiveBChargeTheta0 Pc :=
  le_max_left _ _

lemma one_le_additiveBChargeTheta0 {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (Pc : AdditiveBComplexPassage P c' θ) :
    1 ≤ additiveBChargeTheta0 Pc :=
  le_trans (by norm_num) (three_le_additiveBChargeTheta0 Pc)

private lemma geom_threshold_lt_additiveBChargeTheta0 {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (Pc : AdditiveBComplexPassage P c' θ) :
    T.geometry.threshold < additiveBChargeTheta0 Pc :=
  lt_of_le_of_lt (le_max_right 1 T.geometry.threshold)
    (lt_of_lt_of_le Pc.threshold_large (threshold_le_additiveBChargeTheta0 Pc))

lemma slope_le_additiveBChargeSlope0 {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (Pc : AdditiveBComplexPassage P c' θ) :
    Pc.slope ≤ additiveBChargeSlope0 S Pc :=
  le_max_left _ _

private lemma margin_le_additiveBChargeSlope0 {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (Pc : AdditiveBComplexPassage P c' θ) :
    2 * passageMargin (additiveBRoomData S) + 1 ≤ additiveBChargeSlope0 S Pc :=
  le_max_right _ _

lemma additiveBChargeAngle0_pos {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (Pc : AdditiveBComplexPassage P c' θ) :
    0 < additiveBChargeAngle0 Pc :=
  lt_min (half_pos Pc.angle_positive) (by norm_num)

private lemma two_mul_additiveBChargeAngle0_le_angle {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (Pc : AdditiveBComplexPassage P c' θ) :
    2 * additiveBChargeAngle0 Pc ≤ Pc.angle := by
  have h : additiveBChargeAngle0 Pc ≤ Pc.angle / 2 := min_le_left _ _
  linarith

lemma additiveBChargeAngle0_le_angle {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (Pc : AdditiveBComplexPassage P c' θ) :
    additiveBChargeAngle0 Pc ≤ Pc.angle := by
  linarith [two_mul_additiveBChargeAngle0_le_angle Pc, additiveBChargeAngle0_pos Pc]

private lemma two_mul_additiveBChargeAngle0_le_tilt {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (Pc : AdditiveBComplexPassage P c' θ) :
    2 * additiveBChargeAngle0 Pc ≤ T.geometry.tilt / 64 :=
  (two_mul_additiveBChargeAngle0_le_angle Pc).trans Pc.angle_small

private lemma two_mul_additiveBChargeAngle0_le_inv512 {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (Pc : AdditiveBComplexPassage P c' θ) :
    2 * additiveBChargeAngle0 Pc ≤ 1 / 512 := by
  have h : additiveBChargeAngle0 Pc ≤ 1 / 1024 := min_le_right _ _
  linarith

private lemma additiveBChargeAngle0_le_inv512 {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (Pc : AdditiveBComplexPassage P c' θ) :
    additiveBChargeAngle0 Pc ≤ 1 / 512 := by
  linarith [two_mul_additiveBChargeAngle0_le_inv512 Pc, additiveBChargeAngle0_pos Pc]

/-- Slow profile growth factor along the passage path (`(‖w‖/‖c‖)^r ≤ 3^{|r|}`). -/
private def roomSlowPathFactor (D : AdditiveBRoomData) : ℝ :=
  1 + ∑ j : Fin D.slow.count, Real.rpow 3 |((D.slow.exponent j : ℚ) : ℝ)|

/-- Slow profile anchor-scaling factor at `R_lat = 16 R ≤ 128 ‖Q‖`. -/
private def roomSlowAnchorFactor (D : AdditiveBRoomData) : ℝ :=
  1 + ∑ j : Fin D.slow.count, Real.rpow 128 |((D.slow.exponent j : ℚ) : ℝ)|

/-- Right fast profile factor at the outer endpoint (`1/2 ≤ ‖p/Q‖ ≤ 2`). -/
private def roomOuterRightFactor (D : AdditiveBRoomData) : ℝ :=
  1 + ∑ j : Fin D.right.count, Real.rpow 2 |((D.rightPower j : ℚ) : ℝ)|

/-- Fast profile sup and speed-integral factor along the action path of margin `passageMargin D`.
Source: `06-additive.tex:137–155`. -/
private def roomFastPathFactor (D : AdditiveBRoomData) : ℝ :=
  1 + 36 * (1 + passageMargin D) +
    (∑ j : Fin D.left.count,
      36 * (4 : ℝ) ^ (Nat.ceil |((D.leftPower j : ℚ) : ℝ)|) *
        ((Nat.ceil |((D.leftPower j : ℚ) : ℝ)| + 2).factorial : ℝ)) +
    (∑ j : Fin D.right.count,
      36 * (4 : ℝ) ^ (Nat.ceil |((D.rightPower j : ℚ) : ℝ)|) *
        ((Nat.ceil |((D.rightPower j : ℚ) : ℝ)| + 2).factorial : ℝ))

/-- Uniform room fraction `c₀(D)` for the residual charge expansion, depending only on the finite
room data `D : AdditiveBRoomData`. Source: `06-additive.tex:129–163, 1090–1208`. -/
def additiveBChargeRoomFraction (D : AdditiveBRoomData) : ℝ :=
  min (1 / 4096)
    (1 / (2048 *
      (roomSlowPathFactor D + roomSlowAnchorFactor D + roomOuterRightFactor D +
        roomFastPathFactor D) *
      (1 + max 0 D.boundRatio)))

private lemma roomFactors_pos (D : AdditiveBRoomData) :
    1 ≤ roomSlowPathFactor D ∧ 1 ≤ roomSlowAnchorFactor D ∧
      1 ≤ roomOuterRightFactor D ∧ 1 ≤ roomFastPathFactor D := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold roomSlowPathFactor
    have h : 0 ≤ ∑ j : Fin D.slow.count, Real.rpow 3 |((D.slow.exponent j : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _
    linarith
  · unfold roomSlowAnchorFactor
    have h : 0 ≤ ∑ j : Fin D.slow.count, Real.rpow 128 |((D.slow.exponent j : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _
    linarith
  · unfold roomOuterRightFactor
    have h : 0 ≤ ∑ j : Fin D.right.count, Real.rpow 2 |((D.rightPower j : ℚ) : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (by norm_num) _
    linarith
  · unfold roomFastPathFactor
    have hM : 0 ≤ passageMargin D := by
      unfold passageMargin
      have h1 : 0 ≤ ∑ j, |((D.leftPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : 0 ≤ ∑ j, |((D.rightPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hL : 0 ≤ ∑ j : Fin D.left.count,
        36 * (4 : ℝ) ^ (Nat.ceil |((D.leftPower j : ℚ) : ℝ)|) *
          ((Nat.ceil |((D.leftPower j : ℚ) : ℝ)| + 2).factorial : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hR : 0 ≤ ∑ j : Fin D.right.count,
        36 * (4 : ℝ) ^ (Nat.ceil |((D.rightPower j : ℚ) : ℝ)|) *
          ((Nat.ceil |((D.rightPower j : ℚ) : ℝ)| + 2).factorial : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    linarith

lemma additiveBChargeRoomFraction_pos (D : AdditiveBRoomData) :
    0 < additiveBChargeRoomFraction D := by
  obtain ⟨h1, h2, h3, h4⟩ := roomFactors_pos D
  unfold additiveBChargeRoomFraction
  refine lt_min (by norm_num) (div_pos one_pos ?_)
  have hbr : 0 < 1 + max 0 D.boundRatio := by linarith [le_max_left (0 : ℝ) D.boundRatio]
  refine mul_pos ?_ hbr
  nlinarith

private lemma additiveBChargeRoomFraction_le_inv4096 (D : AdditiveBRoomData) :
    additiveBChargeRoomFraction D ≤ 1 / 4096 :=
  min_le_left _ _

private lemma roomFraction_mul_le_local {D : AdditiveBRoomData} {c' : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeRoomFraction D) :
    c' * roomSlowPathFactor D ≤ 1 / 2048 ∧
    c' * roomFastPathFactor D ≤ 1 / 2048 ∧
    32 * (1 + max 0 D.boundRatio) * roomFastPathFactor D * c' ≤ 1 / 2 := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := roomFactors_pos D
  let S_sum : ℝ :=
    roomSlowPathFactor D + roomSlowAnchorFactor D + roomOuterRightFactor D + roomFastPathFactor D
  have hS_pos : 0 < S_sum := by dsimp [S_sum]; linarith
  have hbr1 : 1 ≤ 1 + max 0 D.boundRatio := by linarith [le_max_left (0 : ℝ) D.boundRatio]
  have hbr_pos : 0 < 1 + max 0 D.boundRatio := by linarith
  have hden_pos : 0 < 2048 * S_sum * (1 + max 0 D.boundRatio) :=
    mul_pos (mul_pos (by norm_num) hS_pos) hbr_pos
  have hc_le : c' * (2048 * S_sum * (1 + max 0 D.boundRatio)) ≤ 1 :=
    (le_div_iff₀ hden_pos).mp (hcc.trans (min_le_right _ _))
  have hc_sum_br : 2048 * (c' * S_sum * (1 + max 0 D.boundRatio)) ≤ 1 := by
    linarith [show 2048 * (c' * S_sum * (1 + max 0 D.boundRatio)) =
      c' * (2048 * S_sum * (1 + max 0 D.boundRatio)) by ring]
  have hc_sum : 2048 * (c' * S_sum) ≤ 1 := by
    have h1 : c' * S_sum * 1 ≤ c' * S_sum * (1 + max 0 D.boundRatio) :=
      mul_le_mul_of_nonneg_left hbr1 (mul_nonneg hc'.le hS_pos.le)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have hle : roomSlowPathFactor D ≤ S_sum := by dsimp [S_sum]; linarith
    have hm := mul_le_mul_of_nonneg_left hle hc'.le
    linarith
  · have hle : roomFastPathFactor D ≤ S_sum := by dsimp [S_sum]; linarith
    have hm := mul_le_mul_of_nonneg_left hle hc'.le
    linarith
  · have hle : roomFastPathFactor D ≤ S_sum := by dsimp [S_sum]; linarith
    have hm1 : c' * roomFastPathFactor D ≤ c' * S_sum :=
      mul_le_mul_of_nonneg_left hle hc'.le
    have hm2 : c' * roomFastPathFactor D * (1 + max 0 D.boundRatio) ≤
        c' * S_sum * (1 + max 0 D.boundRatio) :=
      mul_le_mul_of_nonneg_right hm1 hbr_pos.le
    linarith [show 32 * (1 + max 0 D.boundRatio) * roomFastPathFactor D * c' =
      32 * (c' * roomFastPathFactor D * (1 + max 0 D.boundRatio)) by ring]

private lemma additiveBComplexBounded_add_local {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (w v : ComplexSpace a) :
    additiveBComplexBounded C (w + v) =
      additiveBComplexBounded C w + additiveBComplexBounded C v := by
  unfold additiveBComplexBounded
  have hre : (fun j : Fin a => ((w + v) j).re) =
      (fun j => (w j).re) + (fun j => (v j).re) := by
    ext j; simp
  have him : (fun j : Fin a => ((w + v) j).im) =
      (fun j => (w j).im) + (fun j => (v j).im) := by
    ext j; simp
  rw [hre, him, C.layout.map_add, C.layout.map_add]
  ext <;> simp [complexify] <;> ring

private lemma additiveBComplexBounded_smul_local {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) (z : ℂ) (w : ComplexSpace a) :
    additiveBComplexBounded C (z • w) = z • additiveBComplexBounded C w := by
  unfold additiveBComplexBounded
  have hre : (fun j : Fin a => ((z • w) j).re) =
      z.re • (fun j => (w j).re) - z.im • (fun j => (w j).im) := by
    ext j; simp [smul_eq_mul]
  have him : (fun j : Fin a => ((z • w) j).im) =
      z.im • (fun j => (w j).re) + z.re • (fun j => (w j).im) := by
    ext j; simp [smul_eq_mul]; ring
  rw [hre, him, C.layout.map_sub, C.layout.map_smul, C.layout.map_smul,
    C.layout.map_add, C.layout.map_smul, C.layout.map_smul]
  ext <;> apply Complex.ext <;>
    simp [complexify, smul_eq_mul, Complex.mul_re, Complex.mul_im] <;> ring

private lemma additiveBComplexBounded_analytic_local {a : ℕ} {K : ScalarKernel a}
    {S : AdditiveBSpec} (C : AdditiveBCertificate K S) :
    AnalyticOnNhd ℂ (additiveBComplexBounded C) Set.univ := by
  classical
  let B : ComplexSpace a →ₗ[ℂ] AdditiveBBoundedPoint S :=
    { toFun := additiveBComplexBounded C
      map_add' := additiveBComplexBounded_add_local C
      map_smul' := additiveBComplexBounded_smul_local C }
  let L : ComplexSpace a →L[ℂ] AdditiveBBoundedPoint S :=
    ⟨B, B.continuous_of_finiteDimensional⟩
  change AnalyticOnNhd ℂ B Set.univ
  exact L.analyticOnNhd _

/-- Points in the wide clock room `(θ₀, s₀, α₀)` and the bounded room of fraction `7/4` map
under `additiveBComplexBounded C` into the passage domain of `Pc` (box of fraction `2`). -/
private theorem additiveBChargeBase_mapsTo_lateralDomain {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (hc' : 0 < c')
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) {θ₀ s₀ α₀ : ℝ} (hθ₀ : Pc.threshold ≤ θ₀)
    (hs₀ : Pc.slope ≤ s₀) (hα₀ : α₀ ≤ Pc.angle) (upper : Bool) :
    Set.MapsTo
      (fun p : ℂ × ℂ × ComplexSpace a => (p.1, p.2.1, additiveBComplexBounded C p.2.2))
      {p | (p.1, p.2.1) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper ∧
        p.2.2 ∈ additiveBChargeRoom C
          (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
          (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))}
      (additiveBLateralDomain S Pc.threshold Pc.slope Pc.angle
        (2 * c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
        (2 * c' * P.ordinaryRadius) (2 * c' * P.ordinaryRadius) upper) := by
  let m : ℝ := min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt
  let r : ℝ := c' * m
  let o : ℝ := c' * P.ordinaryRadius
  have hm : 0 < m := lt_min (lt_min P.profileRadius_positive A.formal.fastRadius_positive)
    T.geometry.tilt_positive
  have hr : 0 < r := mul_pos hc' hm
  have ho : 0 < o := mul_pos hc' P.ordinaryRadius_positive
  have hprofileGap : 7 / 4 * r < 2 * c' * m := by
    calc 7 / 4 * r < 2 * r := by nlinarith [hr]
      _ = 2 * c' * m := by dsimp [r]; ring
  have hordinaryGap : 7 / 4 * o < 2 * c' * P.ordinaryRadius := by
    calc 7 / 4 * o < 2 * o := by nlinarith [ho]
      _ = 2 * c' * P.ordinaryRadius := by dsimp [o]; ring
  have hthreshold : 1 < Pc.threshold :=
    lt_of_le_of_lt (le_max_left 1 T.geometry.threshold) Pc.threshold_large
  have hPcSlope : 1 < Pc.slope := by linarith [Pc.slope_large, Pc.margin_positive]
  intro p hp
  rcases hp with ⟨hclockSrc, hroomSrc⟩
  rcases hclockSrc with ⟨hthresholdSrc, hratio, hslopeSrc, hangleQSrc, hangleQOuterSrc⟩
  have hqre : 1 < p.1.re := lt_trans hthreshold (lt_of_le_of_lt hθ₀ hthresholdSrc)
  have hqpositive : 0 < p.1.re := by linarith
  have hqnorm : 1 < ‖p.1‖ := lt_of_lt_of_le hqre (Complex.re_le_norm p.1)
  have hQnorm : 1 < ‖p.2.1‖ := by nlinarith [hratio, hqnorm]
  have hlog : 0 ≤ Real.log ‖p.2.1‖ := Real.log_nonneg (le_of_lt hQnorm)
  have hs₀pos : 0 < s₀ := lt_of_lt_of_le (by linarith) hs₀
  have hrealGap : 0 < (p.2.1 - p.1).re :=
    lt_of_le_of_lt (mul_nonneg hs₀pos.le hlog) hslopeSrc
  have hQre : 0 < p.2.1.re := by
    have heq : p.2.1.re = (p.2.1 - p.1).re + p.1.re := by simp
    linarith
  have hclock : (p.1, p.2.1) ∈ additiveWideClockRoom Pc.threshold Pc.slope Pc.angle upper := by
    refine ⟨lt_of_le_of_lt hθ₀ hthresholdSrc, hratio,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs₀ hlog) hslopeSrc, ?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_right hα₀ hqpositive.le
      exact lt_of_le_of_lt (by linarith) hangleQSrc
    · have hmul := mul_le_mul_of_nonneg_right hα₀ hQre.le
      exact lt_of_le_of_lt (by linarith) hangleQOuterSrc
  rcases hroomSrc with ⟨hδ, hχ, he, hd, hz, hη⟩
  exact ⟨hclock, ⟨lt_trans hδ hprofileGap, lt_trans hχ hprofileGap, lt_trans he hprofileGap,
    lt_trans hd hprofileGap, lt_trans hz hordinaryGap, lt_trans hη hordinaryGap⟩⟩

/-- On the wide clock room `(θ₀, s₀, α₀)` and the bounded room of fraction `7/4`,
`additiveBChargeBase Pc C` stays within `S.stateRadius / 2` of `S.stateCenter`. -/
private theorem additiveBChargeBase_mem_stateRoom {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (hc' : 0 < c')
    (Pc : AdditiveBComplexPassage P c' θ) {a : ℕ} {K : ScalarKernel a}
    (C : AdditiveBCertificate K S) {θ₀ s₀ α₀ : ℝ} (hθ₀ : Pc.threshold ≤ θ₀)
    (hs₀ : Pc.slope ≤ s₀) (hα₀ : α₀ ≤ Pc.angle) (upper : Bool)
    {q Q : ℂ} {w : ComplexSpace a}
    (hqQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper)
    (hw : w ∈ additiveBChargeRoom C
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) :
    ‖additiveBChargeBase Pc C q Q w - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
  have hlat := additiveBChargeBase_mapsTo_lateralDomain hc' Pc C hθ₀ hs₀ hα₀ upper
    (x := (q, Q, w)) ⟨hqQ, hw⟩
  have hdom : (q, Q, additiveBComplexBounded C w) ∈ additiveBPassageDomain S
      Pc.threshold Pc.slope Pc.angle
      (2 * c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (2 * c' * P.ordinaryRadius) (2 * c' * P.ordinaryRadius) := by
    cases upper with
    | true => exact Or.inl hlat
    | false => exact Or.inr hlat
  have hend := Pc.trajectory_end (q, Q, additiveBComplexBounded C w) hdom
  have hroom := Pc.trajectory_room (q, Q, additiveBComplexBounded C w) hdom 1
    ⟨zero_le_one, le_refl 1⟩
  simpa only [additiveBChargeBase, ← hend] using hroom

private theorem passagePoint_mem_passageDomain_local {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (hc' : 0 < c')
    (Pc : AdditiveBComplexPassage P c' θ) {θ₀ s₀ α₀ : ℝ} (hθ₀ : Pc.threshold ≤ θ₀)
    (hs₀ : Pc.slope ≤ s₀) (hα₀ : α₀ ≤ Pc.angle) (upper : Bool)
    {q Q : ℂ} {y : AdditiveBBoundedPoint S}
    (hqQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper)
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) :
    (q, Q, y) ∈ additiveBPassageDomain S Pc.threshold Pc.slope Pc.angle
      (2 * c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
      (2 * c' * P.ordinaryRadius) (2 * c' * P.ordinaryRadius) := by
  let m : ℝ := min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt
  let r : ℝ := c' * m
  let o : ℝ := c' * P.ordinaryRadius
  have hm : 0 < m := lt_min (lt_min P.profileRadius_positive A.formal.fastRadius_positive)
    T.geometry.tilt_positive
  have hr : 0 < r := mul_pos hc' hm
  have ho : 0 < o := mul_pos hc' P.ordinaryRadius_positive
  have hprofileGap : 7 / 4 * r < 2 * c' * m := by dsimp [r]; nlinarith [hr]
  have hordinaryGap : 7 / 4 * o < 2 * c' * P.ordinaryRadius := by dsimp [o]; nlinarith [ho]
  have hthreshold : 1 < Pc.threshold :=
    lt_of_le_of_lt (le_max_left 1 T.geometry.threshold) Pc.threshold_large
  have hPcSlope : 1 < Pc.slope := by linarith [Pc.slope_large, Pc.margin_positive]
  rcases hqQ with ⟨hthresholdSrc, hratio, hslopeSrc, hangleQSrc, hangleQOuterSrc⟩
  have hqre : 1 < q.re := lt_trans hthreshold (lt_of_le_of_lt hθ₀ hthresholdSrc)
  have hqpositive : 0 < q.re := by linarith
  have hqnorm : 1 < ‖q‖ := lt_of_lt_of_le hqre (Complex.re_le_norm q)
  have hQnorm : 1 < ‖Q‖ := by nlinarith [hratio, hqnorm]
  have hlog : 0 ≤ Real.log ‖Q‖ := Real.log_nonneg (le_of_lt hQnorm)
  have hs₀pos : 0 < s₀ := lt_of_lt_of_le (by linarith) hs₀
  have hrealGap : 0 < (Q - q).re :=
    lt_of_le_of_lt (mul_nonneg hs₀pos.le hlog) hslopeSrc
  have hQre : 0 < Q.re := by
    have heq : Q.re = (Q - q).re + q.re := by simp
    linarith
  have hclock : (q, Q) ∈ additiveWideClockRoom Pc.threshold Pc.slope Pc.angle upper := by
    refine ⟨lt_of_le_of_lt hθ₀ hthresholdSrc, hratio,
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs₀ hlog) hslopeSrc, ?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_right hα₀ hqpositive.le
      exact lt_of_le_of_lt (by linarith) hangleQSrc
    · have hmul := mul_le_mul_of_nonneg_right hα₀ hQre.le
      exact lt_of_le_of_lt (by linarith) hangleQOuterSrc
  rcases hy with ⟨hδ, hχ, he, hd, hz, hη⟩
  have hlat : (q, Q, y) ∈ additiveBLateralDomain S Pc.threshold Pc.slope Pc.angle
      (2 * c' * m) (2 * c' * P.ordinaryRadius) (2 * c' * P.ordinaryRadius) upper :=
    ⟨hclock, ⟨lt_trans hδ hprofileGap, lt_trans hχ hprofileGap, lt_trans he hprofileGap,
      lt_trans hd hprofileGap, lt_trans hz hordinaryGap, lt_trans hη hordinaryGap⟩⟩
  cases upper with
  | true => exact Or.inl hlat
  | false => exact Or.inr hlat

private theorem passageOutput_mem_stateRoom_local {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    {P : AdditiveBCommonPrimitives A} {c' θ : ℝ} (hc' : 0 < c')
    (Pc : AdditiveBComplexPassage P c' θ) {θ₀ s₀ α₀ : ℝ} (hθ₀ : Pc.threshold ≤ θ₀)
    (hs₀ : Pc.slope ≤ s₀) (hα₀ : α₀ ≤ Pc.angle) (upper : Bool)
    {q Q : ℂ} {y : AdditiveBBoundedPoint S}
    (hqQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper)
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) :
    ‖Pc.output q Q y - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
  have hdom := passagePoint_mem_passageDomain_local hc' Pc hθ₀ hs₀ hα₀ upper hqQ hy
  have hend := Pc.trajectory_end (q, Q, y) hdom
  have hroom := Pc.trajectory_room (q, Q, y) hdom 1 ⟨zero_le_one, le_refl 1⟩
  simpa only [← hend] using hroom

/-! ### 3. Step (a): Retained charges `min (a, b_f) ≤ K`, truncated transformation and drift -/

/-- Left fast multi-index charge `∑ i, S.left.weight i * m i`. -/
private def additiveLeftSideCharge (S : AdditiveBSpec) (m : Fin S.left.count → ℕ) : ℕ :=
  ∑ i, S.left.weight i * m i

/-- Right fast multi-index charge `∑ i, S.right.weight i * n i`. -/
private def additiveRightSideCharge (S : AdditiveBSpec) (n : Fin S.right.count → ℕ) : ℕ :=
  ∑ i, S.right.weight i * n i

private lemma additiveLeftCharge_append (S : AdditiveBSpec)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    additiveLeftCharge S (Fin.append m n) = additiveLeftSideCharge S m := by
  simp [additiveLeftCharge, additiveLeftSideCharge, Fin.append_left]

private lemma additiveRightCharge_append (S : AdditiveBSpec)
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    additiveRightCharge S (Fin.append m n) = additiveRightSideCharge S n := by
  simp [additiveRightCharge, additiveRightSideCharge, Fin.append_right]

private lemma coord_le_additiveLeftSideCharge (S : AdditiveBSpec)
    (m : Fin S.left.count → ℕ) (i : Fin S.left.count) :
    m i ≤ additiveLeftSideCharge S m := by
  have hw : 1 ≤ S.left.weight i := S.left.positive i
  calc m i = 1 * m i := (one_mul _).symm
    _ ≤ S.left.weight i * m i := Nat.mul_le_mul_right (m i) hw
    _ ≤ ∑ j, S.left.weight j * m j :=
        Finset.single_le_sum (f := fun j => S.left.weight j * m j)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma coord_le_additiveRightSideCharge (S : AdditiveBSpec)
    (n : Fin S.right.count → ℕ) (i : Fin S.right.count) :
    n i ≤ additiveRightSideCharge S n := by
  have hw : 1 ≤ S.right.weight i := S.right.positive i
  calc n i = 1 * n i := (one_mul _).symm
    _ ≤ S.right.weight i * n i := Nat.mul_le_mul_right (n i) hw
    _ ≤ ∑ j, S.right.weight j * n j :=
        Finset.single_le_sum (f := fun j => S.right.weight j * n j)
          (fun j _ => Nat.zero_le _) (Finset.mem_univ i)

private lemma additiveLeftSideCharge_eq_zero_iff (S : AdditiveBSpec)
    (m : Fin S.left.count → ℕ) :
    additiveLeftSideCharge S m = 0 ↔ m = 0 := by
  constructor
  · intro h
    funext i
    have hi := (coord_le_additiveLeftSideCharge S m i).trans h.le
    exact Nat.eq_zero_of_le_zero hi
  · rintro rfl
    simp [additiveLeftSideCharge]

private lemma additiveRightSideCharge_eq_zero_iff (S : AdditiveBSpec)
    (n : Fin S.right.count → ℕ) :
    additiveRightSideCharge S n = 0 ↔ n = 0 := by
  constructor
  · intro h
    funext i
    have hi := (coord_le_additiveRightSideCharge S n i).trans h.le
    exact Nat.eq_zero_of_le_zero hi
  · rintro rfl
    simp [additiveRightSideCharge]

/-- Finite set of left fast multi-indices `m` with `additiveLeftSideCharge S m ≤ K`. -/
private def boundedLeftIndices (S : AdditiveBSpec) (K : ℕ) : Finset (Fin S.left.count → ℕ) :=
  ((Finset.univ : Finset (Fin S.left.count → Fin (K + 1))).image
    (fun m i => (m i).val)).filter (fun m => additiveLeftSideCharge S m ≤ K)

private lemma mem_boundedLeftIndices_iff (S : AdditiveBSpec) (K : ℕ)
    (m : Fin S.left.count → ℕ) :
    m ∈ boundedLeftIndices S K ↔ additiveLeftSideCharge S m ≤ K := by
  unfold boundedLeftIndices
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  refine ⟨fun i => ⟨m i, Nat.lt_succ_of_le ((coord_le_additiveLeftSideCharge S m i).trans h)⟩,
    Finset.mem_univ _, rfl⟩

/-- Finite set of right fast multi-indices `n` with `additiveRightSideCharge S n ≤ K`. -/
private def boundedRightIndices (S : AdditiveBSpec) (K : ℕ) : Finset (Fin S.right.count → ℕ) :=
  ((Finset.univ : Finset (Fin S.right.count → Fin (K + 1))).image
    (fun n i => (n i).val)).filter (fun n => additiveRightSideCharge S n ≤ K)

private lemma mem_boundedRightIndices_iff (S : AdditiveBSpec) (K : ℕ)
    (n : Fin S.right.count → ℕ) :
    n ∈ boundedRightIndices S K ↔ additiveRightSideCharge S n ≤ K := by
  unfold boundedRightIndices
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  refine ⟨fun i => ⟨n i, Nat.lt_succ_of_le ((coord_le_additiveRightSideCharge S n i).trans h)⟩,
    Finset.mem_univ _, rfl⟩

/-- Pure-left transformation `t_L(x, E) = T.rightTail true 0 upper q R x E`.
Source: `06-additive.tex:1096–1100`. -/
private def pureLeftTransform {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S) (E : ComplexSpace S.left.count) : ℂ :=
  T.rightTail true 0 upper q R x E

/-- Pure-right transformation `t_R(x, H) = T.leftTail true 0 upper q R x H`.
Source: `06-additive.tex:1096–1100`. -/
private def pureRightTransform {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S) (H : ComplexSpace S.right.count) : ℂ :=
  T.leftTail true 0 upper q R x H

/-- Retained residual transformation `t^{[K]}` summing all fast multi-indices with
`min (a, b_f) ≤ K` by inclusion-exclusion of the fixed-side tails.
Source: `06-additive.tex:1093–1103`. -/
private def truncatedTransform {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count) : ℂ :=
  (∑ m ∈ boundedLeftIndices S K, T.leftTail true m upper q R x H * fastMonomial E m) +
    (∑ n ∈ boundedRightIndices S K, T.rightTail true n upper q R x E * fastMonomial H n) -
    ∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
      T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m * fastMonomial H n

/-- Mixed part `t_{\mathrm{mix}}^{[K]} = t^{[K]} - t_L - t_R` of the retained transformation.
Source: `06-additive.tex:1099–1103`. -/
private def mixedTransform {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count) : ℂ :=
  truncatedTransform T K upper q R x E H -
    pureLeftTransform T upper q R x E - pureRightTransform T upper q R x H

/-- Retained balanced drift `𝒞^{[K]}` summing all drift coefficients with
`min (a, b_f) ≤ K` (since surviving drift terms are balanced, both side charges are `≤ K`).
Source: `06-additive.tex:1093–1096`. -/
private def truncatedDrift {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K : ℕ) (upper : Bool) (q R : ℝ) (x : AdditiveBPoint S)
    (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count) : ℂ :=
  ∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
    T.driftCoefficient upper q R (Fin.append m n) x * fastMonomial E m * fastMonomial H n

private lemma truncatedTransform_eq_pure_add_mixed {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (q R : ℝ)
    (x : AdditiveBPoint S) (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count) :
    truncatedTransform T K upper q R x E H =
      pureLeftTransform T upper q R x E + pureRightTransform T upper q R x H +
        mixedTransform T K upper q R x E H := by
  unfold mixedTransform
  ring

/-- Smallness of the pure-side transformations `t_L, t_R` and their state derivatives on the
common parameter and fast rooms. Source: `06-additive.tex:1099–1100`. -/
private theorem pure_transforms_small {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    {E : ComplexSpace S.left.count} (hE : ‖E‖ < T.fastRadius)
    {H : ComplexSpace S.right.count} (hH : ‖H‖ < T.fastRadius) :
    ‖pureLeftTransform T upper q R x E‖ ≤ T.stateRadius / 8 ∧
      ‖pureRightTransform T upper q R x H‖ ≤ T.stateRadius / 8 ∧
      ‖pureLeftTransform T upper q R x E + pureRightTransform T upper q R x H‖ ≤
        T.stateRadius / 4 ∧
      ‖deriv (fun u => pureLeftTransform T upper q R (x.1, u) E) x.2‖ ≤ 1 / 8 ∧
      ‖deriv (fun u => pureRightTransform T upper q R (x.1, u) H) x.2‖ ≤ 1 / 8 := by
  obtain ⟨hL1, hL2⟩ := T.pure_left_small upper q R x E hq hR hx hE
  obtain ⟨hR1, hR2⟩ := T.pure_right_small upper q R x H hq hR hx hH
  refine ⟨hL1, hR1, ?_, hL2, hR2⟩
  calc ‖pureLeftTransform T upper q R x E + pureRightTransform T upper q R x H‖
      ≤ ‖pureLeftTransform T upper q R x E‖ + ‖pureRightTransform T upper q R x H‖ :=
        norm_add_le _ _
    _ ≤ T.stateRadius / 8 + T.stateRadius / 8 := add_le_add hL1 hR1
    _ = T.stateRadius / 4 := by ring

private lemma boundedLeftIndices_zero (S : AdditiveBSpec) :
    boundedLeftIndices S 0 = {0} := by
  ext m
  rw [mem_boundedLeftIndices_iff, Finset.mem_singleton, Nat.le_zero,
    additiveLeftSideCharge_eq_zero_iff]

private lemma boundedRightIndices_zero (S : AdditiveBSpec) :
    boundedRightIndices S 0 = {0} := by
  ext n
  rw [mem_boundedRightIndices_iff, Finset.mem_singleton, Nat.le_zero,
    additiveRightSideCharge_eq_zero_iff]

/-- At charge budget `K = 0`, `t^{[0]}` reduces to `t_L + t_R`, `t_{\mathrm{mix}}^{[0]} = 0`,
and `𝒞^{[0]} = 0`. -/
private theorem truncated_zero_budget {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) (q R : ℝ)
    (x : AdditiveBPoint S) (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count) :
    truncatedTransform T 0 upper q R x E H =
      pureLeftTransform T upper q R x E + pureRightTransform T upper q R x H ∧
    mixedTransform T 0 upper q R x E H = 0 ∧
    truncatedDrift T 0 upper q R x E H = 0 := by
  have hm0 : fastMonomial E 0 = 1 := by simp [fastMonomial]
  have hn0 : fastMonomial H 0 = 1 := by simp [fastMonomial]
  have happ0 : (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)) = 0 := by
    ext i; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) i
  have ht0 : T.transformCoefficient upper q R
      (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)) x = 0 := by
    rw [happ0]
    exact T.transform_constant_zero upper q R x
  have hd0 : T.driftCoefficient upper q R
      (Fin.append (0 : Fin S.left.count → ℕ) (0 : Fin S.right.count → ℕ)) x = 0 := by
    apply T.drift_support
    left
    rw [additiveLeftCharge_append, additiveLeftSideCharge_eq_zero_iff]
  have htrunc : truncatedTransform T 0 upper q R x E H =
      pureLeftTransform T upper q R x E + pureRightTransform T upper q R x H := by
    unfold truncatedTransform pureLeftTransform pureRightTransform
    rw [boundedLeftIndices_zero, boundedRightIndices_zero]
    simp only [Finset.sum_singleton, hm0, hn0, ht0, mul_one, sub_zero]
    ring
  refine ⟨htrunc, ?_, ?_⟩
  · unfold mixedTransform
    rw [htrunc]
    ring
  · unfold truncatedDrift
    rw [boundedLeftIndices_zero, boundedRightIndices_zero]
    simp [hd0]

private lemma analyticAt_finset_sum {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type*} (s : Finset ι) {f : ι → V → ℂ} {x : V}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact analyticAt_const
  | @insert a s ha ih =>
    have ha' : AnalyticAt ℂ (f a) x := hf a (Finset.mem_insert_self a s)
    have hs' : AnalyticAt ℂ (fun y => ∑ i ∈ s, f i y) x :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.sum_insert ha]
    exact ha'.add hs'

private lemma analyticAt_finset_prod {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {ι : Type*} (s : Finset ι) {f : ι → V → ℂ} {x : V}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) x) :
    AnalyticAt ℂ (fun y => ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact analyticAt_const
  | @insert a s ha ih =>
    have ha' : AnalyticAt ℂ (f a) x := hf a (Finset.mem_insert_self a s)
    have hs' : AnalyticAt ℂ (fun y => ∏ i ∈ s, f i y) x :=
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    simp only [Finset.prod_insert ha]
    exact ha'.mul hs'

private lemma analyticAt_fastMonomial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {n : ℕ} {g : V → ComplexSpace n} {x : V} (hg : AnalyticAt ℂ g x) (μ : Fin n → ℕ) :
    AnalyticAt ℂ (fun y => fastMonomial (g y) μ) x := by
  unfold fastMonomial
  refine analyticAt_finset_prod Finset.univ fun i _ => ?_
  have hi : AnalyticAt ℂ (fun y => g y i) x :=
    ((ContinuousLinearMap.proj i : ComplexSpace n →L[ℂ] ℂ).analyticAt (g x)).comp hg
  exact hi.pow (μ i)

/-- The retained transformation `t^{[K]}` is analytic on the product of the parameter domain
and the two fast balls of radius `T.fastRadius`. Source: `06-additive.tex:1096–1100`. -/
private theorem truncatedTransform_analytic {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) :
    AnalyticOnNhd ℂ
      (fun y : AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count =>
        truncatedTransform T K upper q R y.1 y.2.1 y.2.2)
      {y | y.1 ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
          T.stateRadius upper q R ∧
        ‖y.2.1‖ < T.fastRadius ∧ ‖y.2.2‖ < T.fastRadius} := by
  intro y hy
  rcases hy with ⟨hx, hE, hH⟩
  let fstL := ContinuousLinearMap.fst ℂ (AdditiveBPoint S)
    (ComplexSpace S.left.count × ComplexSpace S.right.count)
  let sndL := ContinuousLinearMap.snd ℂ (AdditiveBPoint S)
    (ComplexSpace S.left.count × ComplexSpace S.right.count)
  let eL := (ContinuousLinearMap.fst ℂ (ComplexSpace S.left.count)
    (ComplexSpace S.right.count)).comp sndL
  let hL := (ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count)
    (ComplexSpace S.right.count)).comp sndL
  have hfst : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count => z.1) y := fstL.analyticAt y
  have he : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count => z.2.1) y := eL.analyticAt y
  have hh : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count => z.2.2) y := hL.analyticAt y
  let projLH := fstL.prod hL
  let projLE := fstL.prod eL
  have hsumL : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count =>
        ∑ m ∈ boundedLeftIndices S K, T.leftTail true m upper q R z.1 z.2.2 *
          fastMonomial z.2.1 m) y := by
    refine analyticAt_finset_sum _ fun m _ => ?_
    have hLtail := T.left_tail_analytic true m upper q R hq hR (projLH y) ⟨hx, hH⟩
    have htail : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
        ComplexSpace S.left.count × ComplexSpace S.right.count =>
          T.leftTail true m upper q R z.1 z.2.2) y :=
      hLtail.comp (projLH.analyticAt y)
    exact htail.mul (analyticAt_fastMonomial he m)
  have hsumR : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count =>
        ∑ n ∈ boundedRightIndices S K, T.rightTail true n upper q R z.1 z.2.1 *
          fastMonomial z.2.2 n) y := by
    refine analyticAt_finset_sum _ fun n _ => ?_
    have hRtail := T.right_tail_analytic true n upper q R hq hR (projLE y) ⟨hx, hE⟩
    have htail : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
        ComplexSpace S.left.count × ComplexSpace S.right.count =>
          T.rightTail true n upper q R z.1 z.2.1) y :=
      hRtail.comp (projLE.analyticAt y)
    exact htail.mul (analyticAt_fastMonomial hh n)
  have hsumLR : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count =>
        ∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m n) z.1 *
            fastMonomial z.2.1 m * fastMonomial z.2.2 n) y := by
    refine analyticAt_finset_sum _ fun m _ => analyticAt_finset_sum _ fun n _ => ?_
    have hcoeff : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
        ComplexSpace S.left.count × ComplexSpace S.right.count =>
          T.transformCoefficient upper q R (Fin.append m n) z.1) y :=
      (T.transform_analytic upper q R (Fin.append m n) hq hR y.1 hx).comp hfst
    exact (hcoeff.mul (analyticAt_fastMonomial he m)).mul (analyticAt_fastMonomial hh n)
  unfold truncatedTransform
  exact (hsumL.add hsumR).sub hsumLR

/-- The retained drift `𝒞^{[K]}` is analytic on the product of the parameter domain and the
two fast balls of radius `T.fastRadius`. Source: `06-additive.tex:1093–1096`. -/
private theorem truncatedDrift_analytic {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) :
    AnalyticOnNhd ℂ
      (fun y : AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count =>
        truncatedDrift T K upper q R y.1 y.2.1 y.2.2)
      {y | y.1 ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
          T.stateRadius upper q R ∧
        ‖y.2.1‖ < T.fastRadius ∧ ‖y.2.2‖ < T.fastRadius} := by
  intro y hy
  rcases hy with ⟨hx, _hE, _hH⟩
  let fstL := ContinuousLinearMap.fst ℂ (AdditiveBPoint S)
    (ComplexSpace S.left.count × ComplexSpace S.right.count)
  let sndL := ContinuousLinearMap.snd ℂ (AdditiveBPoint S)
    (ComplexSpace S.left.count × ComplexSpace S.right.count)
  let eL := (ContinuousLinearMap.fst ℂ (ComplexSpace S.left.count)
    (ComplexSpace S.right.count)).comp sndL
  let hL := (ContinuousLinearMap.snd ℂ (ComplexSpace S.left.count)
    (ComplexSpace S.right.count)).comp sndL
  have hfst : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count => z.1) y := fstL.analyticAt y
  have he : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count => z.2.1) y := eL.analyticAt y
  have hh : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count => z.2.2) y := hL.analyticAt y
  unfold truncatedDrift
  refine analyticAt_finset_sum _ fun m _ => analyticAt_finset_sum _ fun n _ => ?_
  have hcoeff : AnalyticAt ℂ (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count =>
        T.driftCoefficient upper q R (Fin.append m n) z.1) y :=
    (T.drift_analytic upper q R (Fin.append m n) hq hR y.1 hx).comp hfst
  exact (hcoeff.mul (analyticAt_fastMonomial he m)).mul (analyticAt_fastMonomial hh n)

/-- The radial parameter point `(q, w, (slow, δ, η), u) : AdditiveBPoint S` associated to clocks
`(q, Q)`, endpoint value `w`, bounded point `y = (δ, χ, e, d, z_in, η)` and state `u`.
For `r_j > 0` the slow slot carries `χ_j Q^{-r_j}`, for `r_j < 0` it carries `χ_j`, the
correction slot carries `δ`, and the ordinary slots carry `η`.
Source: `06-additive.tex:50–55, 247–281`. -/
private def passageLateralPoint (S : AdditiveBSpec) (q Q w : ℂ)
    (y : AdditiveBBoundedPoint S) (u : ℂ) : AdditiveBPoint S :=
  ((q, w, Fin.append (Fin.append
    (fun j : Fin S.slow.count =>
      if 0 < S.slow.exponent j then
        y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)
      else y.2.1 j)
    (fun _ : Fin 1 => y.1))
    y.2.2.2.2.2), u)

private lemma lateralSlowProfiles_passageLateralPoint (G : AdditiveLateralGeometry)
    (S : AdditiveBSpec) (upper : Bool) (q₀ R : ℝ) (q Q w : ℂ)
    (y : AdditiveBBoundedPoint S) (u : ℂ)
    (hlog_q : G.logarithm upper q₀ R q = Complex.log q)
    (hlog_w : G.logarithm upper q₀ R w = Complex.log w) :
    (fun i => lateralSlowProfiles G S.slow upper q₀ R
      (passageLateralPoint S q Q w y u).1 (Fin.castAdd 1 i)) =
      passageSlowProfiles S q Q w y.2.1 := by
  funext j
  unfold lateralSlowProfiles passageLateralPoint passageSlowProfiles
  have hw_eq : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
    simp [additiveSlowWeight, Fin.append_left]
  have hslot : (Fin.append (Fin.append
      (fun k : Fin S.slow.count =>
        if 0 < S.slow.exponent k then
          y.2.1 k * Complex.exp (-((S.slow.exponent k : ℚ) : ℂ) * Complex.log Q)
        else y.2.1 k)
      (fun _ : Fin 1 => y.1))
      y.2.2.2.2.2) (Fin.castAdd S.ordinaryDimension (Fin.castAdd 1 j)) =
      if 0 < S.slow.exponent j then
        y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)
      else y.2.1 j := by
    simp [Fin.append_left]
  dsimp only
  rw [hslot, hw_eq, hlog_w, hlog_q]
  have hne : S.slow.exponent j ≠ 0 := S.slow.nonzero j
  rcases lt_trichotomy (S.slow.exponent j) 0 with hlt | heq | hgt
  · have hnotpos : ¬ (0 < S.slow.exponent j) := not_lt.mpr hlt.le
    simp only [hnotpos, hlt, ↓reduceIte]
  · exact absurd heq hne
  · have hnotlt : ¬ (S.slow.exponent j < 0) := not_lt.mpr hgt.le
    simp only [hgt, hnotlt, ↓reduceIte, mul_assoc, ← Complex.exp_add]
    congr 2
    ring

/-- When the polygon logarithm agrees with `Complex.log` at `q` and `w`, `additiveBFieldValue`
at `passageLateralPoint S q Q w y u` and the passage fast profiles equals `passageEquation`. -/
private theorem additiveBFieldValue_passageLateralPoint_eq_passageEquation
    (G : AdditiveLateralGeometry) (S : AdditiveBSpec) (upper : Bool) (q₀ R : ℝ)
    (q Q w : ℂ) (y : AdditiveBBoundedPoint S) (u v : ℂ)
    (hlog_q : G.logarithm upper q₀ R q = Complex.log q)
    (hlog_w : G.logarithm upper q₀ R w = Complex.log w) :
    additiveBFieldValue G S upper q₀ R (passageLateralPoint S q Q w y u)
      (Fin.append (passageLeftProfiles S q y.1 w y.2.2.1)
        (passageRightProfiles S q Q y.1 w y.2.2.2.1)) v =
      passageEquation S q Q y w v := by
  unfold additiveBFieldValue passageEquation passageArguments
  congr 1
  have hslow := lateralSlowProfiles_passageLateralPoint G S upper q₀ R q Q w y u hlog_q hlog_w
  have hleft : (fun i => (Fin.append (passageLeftProfiles S q y.1 w y.2.2.1)
      (passageRightProfiles S q Q y.1 w y.2.2.2.1)) (Fin.castAdd S.right.count i)) =
      passageLeftProfiles S q y.1 w y.2.2.1 := by
    funext i; simp [Fin.append_left]
  have hright : (fun i => (Fin.append (passageLeftProfiles S q y.1 w y.2.2.1)
      (passageRightProfiles S q Q y.1 w y.2.2.2.1)) (Fin.natAdd S.left.count i)) =
      passageRightProfiles S q Q y.1 w y.2.2.2.1 := by
    funext i; simp [Fin.append_right]
  have hord : (fun i =>
      (passageLateralPoint S q Q w y u).1.2.2 (Fin.natAdd (S.slow.count + 1) i)) =
      y.2.2.2.2.2 := by
    funext i; simp [passageLateralPoint, Fin.append_right]
  rw [hslow, hleft, hright, hord]

/-- Retained transformation `t^{[K]}` evaluated at the passage profiles at endpoint `w` and
state `u`. Source: `06-additive.tex:1093–1103`. -/
private def passageTruncatedTransform {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (q₀ R : ℝ)
    (q Q w : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ) : ℂ :=
  truncatedTransform T K upper q₀ R (passageLateralPoint S q Q w y u)
    (passageLeftProfiles S q y.1 w y.2.2.1) (passageRightProfiles S q Q y.1 w y.2.2.2.1)

/-- Retained drift `𝒞^{[K]}` evaluated at the passage profiles at endpoint `w` and state `u`.
Source: `06-additive.tex:1093–1096`. -/
private def passageTruncatedDrift {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (q₀ R : ℝ)
    (q Q w : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ) : ℂ :=
  truncatedDrift T K upper q₀ R (passageLateralPoint S q Q w y u)
    (passageLeftProfiles S q y.1 w y.2.2.1) (passageRightProfiles S q Q y.1 w y.2.2.2.1)

private lemma fastMonomial_mul {k : ℕ} (A B : ComplexSpace k) (m : Fin k → ℕ) :
    fastMonomial (fun j => A j * B j) m = fastMonomial A m * fastMonomial B m := by
  unfold fastMonomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => mul_pow (A j) (B j) (m j)

private lemma fastMonomial_exp_weight {k : ℕ} (w : Fin k → ℕ) (Z : ℂ) (m : Fin k → ℕ) :
    fastMonomial (fun j => Complex.exp (-(w j : ℂ) * Z)) m =
      Complex.exp (-((∑ j, w j * m j : ℕ) : ℂ) * Z) := by
  unfold fastMonomial
  have hstep : ∀ j : Fin k,
      Complex.exp (-(w j : ℂ) * Z) ^ m j =
        Complex.exp (-((w j * m j : ℕ) : ℂ) * Z) := by
    intro j
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hstep, ← Complex.exp_sum]
  congr 1
  calc ∑ j, -((w j * m j : ℕ) : ℂ) * Z
      = ∑ j, (((w j * m j : ℕ) : ℂ) * (-Z)) := Finset.sum_congr rfl fun j _ => by ring
    _ = (∑ j, ((w j * m j : ℕ) : ℂ)) * (-Z) := (Finset.sum_mul _ _ _).symm
    _ = -((∑ j, w j * m j : ℕ) : ℂ) * Z := by push_cast; ring

/-- Dummy-`P` right fast profiles at the inner endpoint `w = q`:
`d_j (q / Q)^{ν_j} P_dummy^{b_j}`. Source: `06-additive.tex:1147–1154`. -/
private def dummyInnerRightProfiles (S : AdditiveBSpec) (q Q : ℂ)
    (d : ComplexSpace S.right.count) (P_dummy : ℂ) : ComplexSpace S.right.count :=
  fun j => d j * Complex.exp (((S.rightPower j : ℚ) : ℂ) * (Complex.log q - Complex.log Q)) *
    P_dummy ^ S.right.weight j

/-- Dummy-`P` left fast profiles at an endpoint `w`:
`e_j (w / q)^{β_j} P_dummy^{a_j}`. Source: `06-additive.tex:1147–1154`. -/
private def dummyOuterLeftProfiles (S : AdditiveBSpec) (q w : ℂ)
    (e : ComplexSpace S.left.count) (P_dummy : ℂ) : ComplexSpace S.left.count :=
  fun j => e j * Complex.exp (((S.leftPower j : ℚ) : ℂ) * (Complex.log w - Complex.log q)) *
    P_dummy ^ S.left.weight j

/-- Right fast profiles without exponential suppression at an endpoint `w`:
`d_j (w / Q)^{ν_j}`. Source: `06-additive.tex:1147–1154`. -/
private def dummyOuterRightProfiles (S : AdditiveBSpec) (Q w : ℂ)
    (d : ComplexSpace S.right.count) : ComplexSpace S.right.count :=
  fun j => d j * Complex.exp (((S.rightPower j : ℚ) : ℂ) * (Complex.log w - Complex.log Q))

/-- Retained transformation `t^{[K]}` at the inner endpoint `q` with `P` replaced by `P_dummy`.
Source: `06-additive.tex:1147–1157`. -/
private def dummyInnerTruncatedTransform {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (q₀ R : ℝ)
    (q Q : ℂ) (y : AdditiveBBoundedPoint S) (P_dummy : ℂ) (u : ℂ) : ℂ :=
  truncatedTransform T K upper q₀ R (passageLateralPoint S q Q q y u)
    y.2.2.1 (dummyInnerRightProfiles S q Q y.2.2.2.1 P_dummy)

/-- Retained transformation `t^{[K]}` at the outer endpoint `p` with `P` replaced by `P_dummy`.
Source: `06-additive.tex:1147–1157`. -/
private def dummyOuterTruncatedTransform {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (q₀ R : ℝ)
    (q Q p : ℂ) (y : AdditiveBBoundedPoint S) (P_dummy : ℂ) (u : ℂ) : ℂ :=
  truncatedTransform T K upper q₀ R (passageLateralPoint S q Q p y u)
    (dummyOuterLeftProfiles S q p y.2.2.1 P_dummy) (dummyOuterRightProfiles S Q p y.2.2.2.1)

/-- Retained drift `𝒞^{[K]}` at endpoint `w` with `P` replaced by `P_dummy`.
Because every surviving drift term is balanced (`a_m = b_n`), placing `P_dummy^{a_j}` on the
left profiles reproduces the exact `P_dummy^{a_m}` factor of each balanced monomial.
Source: `06-additive.tex:1147–1157`. -/
private def dummyTruncatedDrift {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (q₀ R : ℝ)
    (q Q w : ℂ) (y : AdditiveBBoundedPoint S) (P_dummy : ℂ) (u : ℂ) : ℂ :=
  truncatedDrift T K upper q₀ R (passageLateralPoint S q Q w y u)
    (dummyOuterLeftProfiles S q w y.2.2.1 P_dummy) (dummyOuterRightProfiles S Q w y.2.2.2.1)

private lemma complexAction_self {q : ℂ} (hq : q ≠ 0) (δ : ℂ) :
    AdditiveA.complexAction q δ q = q := by
  unfold AdditiveA.complexAction
  rw [div_self hq, Complex.log_one]
  ring

private lemma passageLeftProfiles_self (S : AdditiveBSpec) {q : ℂ} (hq : q ≠ 0)
    (δ : ℂ) (e : ComplexSpace S.left.count) :
    passageLeftProfiles S q δ q e = e := by
  funext j
  unfold passageLeftProfiles
  rw [complexAction_self hq δ]
  simp

private lemma dummyInnerRightProfiles_exp (S : AdditiveBSpec) {q : ℂ} (hq : q ≠ 0)
    (Q δ : ℂ) (d : ComplexSpace S.right.count) :
    dummyInnerRightProfiles S q Q d (Complex.exp (-(Q - q))) =
      passageRightProfiles S q Q δ q d := by
  funext j
  unfold dummyInnerRightProfiles passageRightProfiles
  rw [complexAction_self hq δ, ← Complex.exp_nat_mul]
  congr 2
  ring

private lemma dummyOuterLeftProfiles_exp (S : AdditiveBSpec) {q Q δ p : ℂ}
    (hp : AdditiveA.complexAction q δ p = Q) (e : ComplexSpace S.left.count) :
    dummyOuterLeftProfiles S q p e (Complex.exp (-(Q - q))) =
      passageLeftProfiles S q δ p e := by
  funext j
  unfold dummyOuterLeftProfiles passageLeftProfiles
  rw [hp, ← Complex.exp_nat_mul]
  congr 2
  ring

private lemma dummyOuterRightProfiles_eq (S : AdditiveBSpec) {q Q δ p : ℂ}
    (hp : AdditiveA.complexAction q δ p = Q) (d : ComplexSpace S.right.count) :
    dummyOuterRightProfiles S Q p d = passageRightProfiles S q Q δ p d := by
  funext j
  unfold dummyOuterRightProfiles passageRightProfiles
  rw [hp]
  simp

private theorem dummyInnerTruncatedTransform_eq_passageTruncatedTransform
    {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (K : ℕ)
    (upper : Bool) (q₀ R : ℝ) {q : ℂ} (hq : q ≠ 0) (Q : ℂ)
    (y : AdditiveBBoundedPoint S) (u : ℂ) :
    dummyInnerTruncatedTransform T K upper q₀ R q Q y (Complex.exp (-(Q - q))) u =
      passageTruncatedTransform T K upper q₀ R q Q q y u := by
  unfold dummyInnerTruncatedTransform passageTruncatedTransform
  rw [passageLeftProfiles_self S hq y.1 y.2.2.1,
    dummyInnerRightProfiles_exp S hq Q y.1 y.2.2.2.1]

private theorem dummyOuterTruncatedTransform_eq_passageTruncatedTransform
    {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (K : ℕ)
    (upper : Bool) (q₀ R : ℝ) {q Q p : ℂ} {y : AdditiveBBoundedPoint S}
    (hp : AdditiveA.complexAction q y.1 p = Q) (u : ℂ) :
    dummyOuterTruncatedTransform T K upper q₀ R q Q p y (Complex.exp (-(Q - q))) u =
      passageTruncatedTransform T K upper q₀ R q Q p y u := by
  unfold dummyOuterTruncatedTransform passageTruncatedTransform
  rw [dummyOuterLeftProfiles_exp S hp y.2.2.1, dummyOuterRightProfiles_eq S hp y.2.2.2.1]

private theorem dummyTruncatedDrift_eq_passageTruncatedDrift
    {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S) (K : ℕ)
    (upper : Bool) (q₀ R : ℝ) (q Q w : ℂ) (y : AdditiveBBoundedPoint S) (u : ℂ) :
    dummyTruncatedDrift T K upper q₀ R q Q w y (Complex.exp (-(Q - q))) u =
      passageTruncatedDrift T K upper q₀ R q Q w y u := by
  unfold dummyTruncatedDrift passageTruncatedDrift truncatedDrift
  refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
  by_cases hbal : additiveLeftSideCharge S m = additiveRightSideCharge S n
  · rw [mul_assoc, mul_assoc]
    congr 1
    let A_L : ComplexSpace S.left.count := fun j =>
      y.2.2.1 j * Complex.exp (((S.leftPower j : ℚ) : ℂ) * (Complex.log w - Complex.log q))
    have hL_dummy : dummyOuterLeftProfiles S q w y.2.2.1 (Complex.exp (-(Q - q))) =
        fun j => A_L j * Complex.exp (-(S.left.weight j : ℂ) * (Q - q)) := by
      funext j
      dsimp [A_L]
      unfold dummyOuterLeftProfiles
      rw [← Complex.exp_nat_mul]
      congr 2
      ring
    have hL_pass : passageLeftProfiles S q y.1 w y.2.2.1 =
        fun j => A_L j *
          Complex.exp (-(S.left.weight j : ℂ) * (AdditiveA.complexAction q y.1 w - q)) := rfl
    have hR_pass : passageRightProfiles S q Q y.1 w y.2.2.2.1 =
        fun j => dummyOuterRightProfiles S Q w y.2.2.2.1 j *
          Complex.exp (-(S.right.weight j : ℂ) * (Q - AdditiveA.complexAction q y.1 w)) := rfl
    rw [hL_dummy, hL_pass, hR_pass, fastMonomial_mul A_L, fastMonomial_mul A_L,
      fastMonomial_mul (dummyOuterRightProfiles S Q w y.2.2.2.1),
      fastMonomial_exp_weight, fastMonomial_exp_weight, fastMonomial_exp_weight]
    change fastMonomial A_L m * Complex.exp (-(additiveLeftSideCharge S m : ℂ) * (Q - q)) *
        fastMonomial (dummyOuterRightProfiles S Q w y.2.2.2.1) n =
      fastMonomial A_L m *
        Complex.exp (-(additiveLeftSideCharge S m : ℂ) *
          (AdditiveA.complexAction q y.1 w - q)) *
        (fastMonomial (dummyOuterRightProfiles S Q w y.2.2.2.1) n *
          Complex.exp (-(additiveRightSideCharge S n : ℂ) *
            (Q - AdditiveA.complexAction q y.1 w)))
    rw [hbal]
    have hexp :
        Complex.exp (-(additiveRightSideCharge S n : ℂ) *
            (AdditiveA.complexAction q y.1 w - q)) *
          Complex.exp (-(additiveRightSideCharge S n : ℂ) *
            (Q - AdditiveA.complexAction q y.1 w)) =
        Complex.exp (-(additiveRightSideCharge S n : ℂ) * (Q - q)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    calc
      fastMonomial A_L m * Complex.exp (-(additiveRightSideCharge S n : ℂ) * (Q - q)) *
          fastMonomial (dummyOuterRightProfiles S Q w y.2.2.2.1) n
        = fastMonomial A_L m * fastMonomial (dummyOuterRightProfiles S Q w y.2.2.2.1) n *
            Complex.exp (-(additiveRightSideCharge S n : ℂ) * (Q - q)) := by ring
      _ = fastMonomial A_L m * fastMonomial (dummyOuterRightProfiles S Q w y.2.2.2.1) n *
            (Complex.exp (-(additiveRightSideCharge S n : ℂ) *
                (AdditiveA.complexAction q y.1 w - q)) *
              Complex.exp (-(additiveRightSideCharge S n : ℂ) *
                (Q - AdditiveA.complexAction q y.1 w))) := by
        rw [hexp]
      _ = _ := by ring
  · have himb : additiveImbalance S (Fin.append m n) ≠ 0 := by
      unfold additiveImbalance
      rw [additiveRightCharge_append, additiveLeftCharge_append]
      omega
    have hzero : T.driftCoefficient upper q₀ R (Fin.append m n)
        (passageLateralPoint S q Q w y u) = 0 :=
      T.drift_support upper q₀ R (Fin.append m n) (passageLateralPoint S q Q w y u) (Or.inr himb)
    simp [hzero]

private lemma mixedTransform_eq_sub_zero {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (q R : ℝ)
    (x : AdditiveBPoint S) (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count) :
    mixedTransform T K upper q R x E H =
      truncatedTransform T K upper q R x E H - truncatedTransform T 0 upper q R x E H := by
  rw [(truncated_zero_budget T upper q R x E H).1]
  unfold mixedTransform
  ring

private theorem mixedTransform_analytic {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) :
    AnalyticOnNhd ℂ
      (fun y : AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count =>
        mixedTransform T K upper q R y.1 y.2.1 y.2.2)
      {y | y.1 ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
          T.stateRadius upper q R ∧
        ‖y.2.1‖ < T.fastRadius ∧ ‖y.2.2‖ < T.fastRadius} := by
  intro y hy
  have heq : (fun z : AdditiveBPoint S ×
      ComplexSpace S.left.count × ComplexSpace S.right.count =>
        mixedTransform T K upper q R z.1 z.2.1 z.2.2) =
      fun z => truncatedTransform T K upper q R z.1 z.2.1 z.2.2 -
        truncatedTransform T 0 upper q R z.1 z.2.1 z.2.2 := by
    funext z
    exact mixedTransform_eq_sub_zero T K upper q R z.1 z.2.1 z.2.2
  rw [heq]
  exact (truncatedTransform_analytic T K upper hq hR y hy).sub
    (truncatedTransform_analytic T 0 upper hq hR y hy)

private lemma stateParamMap_analyticAt {S : AdditiveBSpec}
    (x₀ : ℂ × ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension))
    (E : ComplexSpace S.left.count) (H : ComplexSpace S.right.count) (u : ℂ) :
    AnalyticAt ℂ (fun w : ℂ => ((x₀, w), E, H)) u :=
  ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => x₀) u).prod analyticAt_id).prod analyticAt_const

/-- On `closedBall S.stateCenter (T.stateRadius / 2)`, if `mixedTransform` is bounded by
`T.stateRadius / 16` on the full state ball `ball S.stateCenter T.stateRadius`, then
`truncatedTransform` is bounded by `5 / 16 * T.stateRadius` and is `1 / 2`-Lipschitz in the
state `u`. Source: `06-additive.tex:1102–1117`. -/
private theorem truncatedTransform_state_lipschitz {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    {x₀ : ℂ × ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hx₀ : ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
      (x₀, u) ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
        T.stateRadius upper q R)
    {E : ComplexSpace S.left.count} (hE : ‖E‖ < T.fastRadius)
    {H : ComplexSpace S.right.count} (hH : ‖H‖ < T.fastRadius)
    (hmix : ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
      ‖mixedTransform T K upper q R (x₀, u) E H‖ ≤ T.stateRadius / 16) :
    (∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
      ‖truncatedTransform T K upper q R (x₀, u) E H‖ ≤ 5 / 16 * T.stateRadius) ∧
    (∀ u₁ u₂ : ℂ, ‖u₁ - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 2 →
      ‖u₂ - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 2 →
      ‖truncatedTransform T K upper q R (x₀, u₁) E H -
          truncatedTransform T K upper q R (x₀, u₂) E H‖ ≤
        1 / 2 * ‖u₁ - u₂‖) := by
  let c : ℂ := S.stateCenter
  let g : ℂ → AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count :=
    fun u => ((x₀, u), E, H)
  let f : ℂ → ℂ := fun u => truncatedTransform T K upper q R (x₀, u) E H
  let f₀ : ℂ → ℂ := fun u => truncatedTransform T 0 upper q R (x₀, u) E H
  let f_mix : ℂ → ℂ := fun u => mixedTransform T K upper q R (x₀, u) E H
  have hf_analytic : ∀ u ∈ Metric.ball c T.stateRadius, AnalyticAt ℂ f u := by
    intro u hu
    have hu' : ‖u - c‖ < T.stateRadius := by simpa [c, Metric.mem_ball, dist_eq_norm] using hu
    exact (truncatedTransform_analytic T K upper hq hR (g u)
      ⟨hx₀ u hu', hE, hH⟩).comp (stateParamMap_analyticAt x₀ E H u)
  have hf₀_analytic : ∀ u ∈ Metric.ball c T.stateRadius, AnalyticAt ℂ f₀ u := by
    intro u hu
    have hu' : ‖u - c‖ < T.stateRadius := by simpa [c, Metric.mem_ball, dist_eq_norm] using hu
    exact (truncatedTransform_analytic T 0 upper hq hR (g u)
      ⟨hx₀ u hu', hE, hH⟩).comp (stateParamMap_analyticAt x₀ E H u)
  have hmix_analytic : ∀ u ∈ Metric.ball c T.stateRadius, AnalyticAt ℂ f_mix u := by
    intro u hu
    have hu' : ‖u - c‖ < T.stateRadius := by simpa [c, Metric.mem_ball, dist_eq_norm] using hu
    exact (mixedTransform_analytic T K upper hq hR (g u)
      ⟨hx₀ u hu', hE, hH⟩).comp (stateParamMap_analyticAt x₀ E H u)
  have hbound : ∀ u : ℂ, ‖u - c‖ < T.stateRadius → ‖f u‖ ≤ 5 / 16 * T.stateRadius := by
    intro u hu
    have hpure := (pure_transforms_small T upper hq hR (hx₀ u hu) hE hH).2.2.1
    rw [show f u = pureLeftTransform T upper q R (x₀, u) E +
        pureRightTransform T upper q R (x₀, u) H + f_mix u from
      truncatedTransform_eq_pure_add_mixed T K upper q R (x₀, u) E H]
    calc ‖pureLeftTransform T upper q R (x₀, u) E +
          pureRightTransform T upper q R (x₀, u) H + f_mix u‖
        ≤ ‖pureLeftTransform T upper q R (x₀, u) E +
            pureRightTransform T upper q R (x₀, u) H‖ + ‖f_mix u‖ := norm_add_le _ _
      _ ≤ T.stateRadius / 4 + T.stateRadius / 16 := add_le_add hpure (hmix u hu)
      _ = 5 / 16 * T.stateRadius := by ring
  refine ⟨hbound, ?_⟩
  intro u₁ u₂ hu₁ hu₂
  have hmix_diff : DifferentiableOn ℂ f_mix (Metric.ball c T.stateRadius) :=
    fun w hw => (hmix_analytic w hw).differentiableAt.differentiableWithinAt
  have hderiv : ∀ w ∈ Metric.closedBall c (T.stateRadius / 2), ‖deriv f w‖ ≤ 1 / 2 := by
    intro w hw
    have hwc : dist w c ≤ T.stateRadius / 2 := by simpa [Metric.mem_closedBall] using hw
    have hw_ball : w ∈ Metric.ball c T.stateRadius := by
      rw [Metric.mem_ball]
      linarith [T.stateRadius_positive]
    have hw_norm : ‖w - c‖ < T.stateRadius := by
      simpa [c, Metric.mem_ball, dist_eq_norm] using hw_ball
    let δ : ℝ := T.stateRadius / 4
    have hδ : 0 < δ := by dsimp [δ]; positivity [T.stateRadius_positive]
    have hsub : closure (Metric.ball w δ) ⊆ Metric.ball c T.stateRadius := by
      rw [closure_ball _ hδ.ne']
      intro u hu
      rw [Metric.mem_closedBall] at hu
      have huw : dist u w ≤ δ := by simpa [dist_comm] using hu
      have huc : dist u c < T.stateRadius := calc
        dist u c ≤ dist u w + dist w c := dist_triangle _ _ _
        _ ≤ δ + T.stateRadius / 2 := add_le_add huw hwc
        _ < T.stateRadius := by dsimp [δ]; linarith [T.stateRadius_positive]
      exact Metric.mem_ball.mpr huc
    have hd : DiffContOnCl ℂ f_mix (Metric.ball w δ) := (hmix_diff.mono hsub).diffContOnCl
    have hsphere : ∀ u ∈ Metric.sphere w δ, ‖f_mix u‖ ≤ T.stateRadius / 16 := by
      intro u hu
      have hu_ball : u ∈ Metric.ball c T.stateRadius := by
        apply hsub
        rw [closure_ball _ hδ.ne']
        exact Metric.sphere_subset_closedBall hu
      exact hmix u (by simpa [c, Metric.mem_ball, dist_eq_norm] using hu_ball)
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hd hsphere
    have hmix_deriv : ‖deriv f_mix w‖ ≤ 1 / 4 := by
      calc ‖deriv f_mix w‖ ≤ (T.stateRadius / 16) / δ := hcauchy
        _ = 1 / 4 := by
          dsimp [δ]
          have hpos := T.stateRadius_positive.ne'
          field_simp
          ring
    let fL : ℂ → ℂ := fun u => pureLeftTransform T upper q R (x₀, u) E
    let fR : ℂ → ℂ := fun u => pureRightTransform T upper q R (x₀, u) H
    have hpure_eq : f₀ = fL + fR := by
      funext u
      exact (truncated_zero_budget T upper q R (x₀, u) E H).1
    have hL_analytic : AnalyticAt ℂ fL w := by
      unfold fL pureLeftTransform
      let gL : ℂ → AdditiveBPoint S × ComplexSpace S.left.count := fun u => ((x₀, u), E)
      have hstate : AnalyticAt ℂ gL w :=
        ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => x₀) w).prod analyticAt_id).prod
          analyticAt_const
      exact (T.right_tail_analytic true 0 upper q R hq hR (gL w)
        ⟨hx₀ w hw_norm, hE⟩).comp hstate
    have hR_analytic : AnalyticAt ℂ fR w := by
      unfold fR pureRightTransform
      let gR : ℂ → AdditiveBPoint S × ComplexSpace S.right.count := fun u => ((x₀, u), H)
      have hstate : AnalyticAt ℂ gR w :=
        ((analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => x₀) w).prod analyticAt_id).prod
          analyticAt_const
      exact (T.left_tail_analytic true 0 upper q R hq hR (gR w)
        ⟨hx₀ w hw_norm, hH⟩).comp hstate
    have hf₀_deriv : ‖deriv f₀ w‖ ≤ 1 / 4 := by
      rw [hpure_eq, deriv_add hL_analytic.differentiableAt hR_analytic.differentiableAt]
      have hpure := pure_transforms_small T upper hq hR (hx₀ w hw_norm) hE hH
      calc ‖deriv fL w + deriv fR w‖
          ≤ ‖deriv fL w‖ + ‖deriv fR w‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 1 / 8 := add_le_add hpure.2.2.2.1 hpure.2.2.2.2
        _ = 1 / 4 := by ring
    have hf_eq : f = f₀ + f_mix := by
      funext u
      change f u = f₀ u + f_mix u
      rw [show f₀ u = fL u + fR u from congr_fun hpure_eq u]
      exact truncatedTransform_eq_pure_add_mixed T K upper q R (x₀, u) E H
    rw [hf_eq, deriv_add (hf₀_analytic w hw_ball).differentiableAt
      (hmix_analytic w hw_ball).differentiableAt]
    calc ‖deriv f₀ w + deriv f_mix w‖
        ≤ ‖deriv f₀ w‖ + ‖deriv f_mix w‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 1 / 4 := add_le_add hf₀_deriv hmix_deriv
      _ = 1 / 2 := by ring
  have hdiffClosed : ∀ w ∈ Metric.closedBall c (T.stateRadius / 2), DifferentiableAt ℂ f w := by
    intro w hw
    have hwc : dist w c ≤ T.stateRadius / 2 := by simpa [Metric.mem_closedBall] using hw
    have hw_ball : w ∈ Metric.ball c T.stateRadius := by
      rw [Metric.mem_ball]
      linarith [T.stateRadius_positive]
    exact (hf_analytic w hw_ball).differentiableAt
  have hu₁_mem : u₁ ∈ Metric.closedBall c (T.stateRadius / 2) := by
    simpa [c, Metric.mem_closedBall, dist_eq_norm] using hu₁
  have hu₂_mem : u₂ ∈ Metric.closedBall c (T.stateRadius / 2) := by
    simpa [c, Metric.mem_closedBall, dist_eq_norm] using hu₂
  have hconv := convex_closedBall c (T.stateRadius / 2)
  have hlip := hconv.norm_image_sub_le_of_norm_deriv_le hdiffClosed hderiv hu₂_mem hu₁_mem
  simpa [f, c, dist_eq_norm] using hlip

/-- Step (b) analytic inversion of `u ↦ u + t^{[K]}(x₀, u, E, H p)` on an open parameter set
`U ⊆ ℂ` (such as a dummy-`P` disk): when `‖z_in - S.stateCenter‖ ≤ T.stateRadius / 16`
and `‖mixedTransform‖ ≤ T.stateRadius / 16`, there is an analytic family `u_init : ℂ → ℂ` on `U`
with `‖u_init p - S.stateCenter‖ ≤ 3 / 8 * T.stateRadius` solving
`u_init p + truncatedTransform T K upper q R (x₀, u_init p) E (H p) = z_in`.
Source: `06-additive.tex:1102–1117, 1147–1157`. -/
private theorem exists_analytic_truncatedTransform_inverse {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R)
    {U : Set ℂ} (hU : IsOpen U)
    {x₀ : ℂ × ℂ × ComplexSpace (S.slow.count + 1 + S.ordinaryDimension)}
    (hx₀ : ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
      (x₀, u) ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
        T.stateRadius upper q R)
    {E : ComplexSpace S.left.count} (hE : ‖E‖ < T.fastRadius)
    {H : ℂ → ComplexSpace S.right.count} (hH_analytic : AnalyticOnNhd ℂ H U)
    (hH_bound : ∀ p ∈ U, ‖H p‖ < T.fastRadius)
    {z_in : ℂ} (hz_in : ‖z_in - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 16)
    (hmix : ∀ p ∈ U, ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
      ‖mixedTransform T K upper q R (x₀, u) E (H p)‖ ≤ T.stateRadius / 16) :
    ∃ u_init : ℂ → ℂ, AnalyticOnNhd ℂ u_init U ∧
      (∀ p ∈ U, ‖u_init p - (S.stateCenter : ℂ)‖ ≤ 3 / 8 * T.stateRadius) ∧
      (∀ p ∈ U, u_init p + truncatedTransform T K upper q R (x₀, u_init p) E (H p) = z_in) := by
  let c : ℂ := S.stateCenter
  let r : ℝ := 3 / 8 * T.stateRadius
  have hr : 0 ≤ r := by dsimp [r]; positivity [T.stateRadius_positive]
  let Φ : (ℂ → ℂ) → ℂ → ℂ := fun v p =>
    (z_in - c) - truncatedTransform T K upper q R (x₀, c + v p) E (H p)
  have hmaps : ∀ v : ℂ → ℂ, AnalyticOnNhd ℂ v U → (∀ p ∈ U, ‖v p‖ ≤ r) →
      AnalyticOnNhd ℂ (Φ v) U ∧ ∀ p ∈ U, ‖Φ v p‖ ≤ r := by
    intro v hv_an hv_bd
    have h_inside : ∀ p ∈ U, ‖(c + v p) - c‖ < T.stateRadius := by
      intro p hp
      rw [add_sub_cancel_left]
      calc ‖v p‖ ≤ r := hv_bd p hp
        _ < T.stateRadius := by dsimp [r]; linarith [T.stateRadius_positive]
    refine ⟨?_, ?_⟩
    · intro p hp
      let gv : ℂ → AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count :=
        fun w => ((x₀, c + v w), E, H w)
      have hstate : AnalyticAt ℂ (fun w : ℂ => (x₀, c + v w)) p :=
        (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => x₀) p).prod
          (analyticAt_const.add (hv_an p hp))
      have harg : AnalyticAt ℂ gv p :=
        hstate.prod (analyticAt_const.prod (hH_analytic p hp))
      have htrunc : AnalyticAt ℂ
          (fun w : ℂ => truncatedTransform T K upper q R (x₀, c + v w) E (H w)) p :=
        (truncatedTransform_analytic T K upper hq hR (gv p)
          ⟨hx₀ (c + v p) (h_inside p hp), hE, hH_bound p hp⟩).comp harg
      exact analyticAt_const.sub htrunc
    · intro p hp
      have hbd := (truncatedTransform_state_lipschitz T K upper hq hR hx₀ hE
        (hH_bound p hp) (hmix p hp)).1 (c + v p) (h_inside p hp)
      dsimp [Φ, r]
      calc ‖(z_in - c) - truncatedTransform T K upper q R (x₀, c + v p) E (H p)‖
          ≤ ‖z_in - c‖ + ‖truncatedTransform T K upper q R (x₀, c + v p) E (H p)‖ :=
            norm_sub_le _ _
        _ ≤ T.stateRadius / 16 + 5 / 16 * T.stateRadius := add_le_add hz_in hbd
        _ = 3 / 8 * T.stateRadius := by ring
  have hcontr : ∀ v₁ v₂ : ℂ → ℂ, AnalyticOnNhd ℂ v₁ U → (∀ p ∈ U, ‖v₁ p‖ ≤ r) →
      AnalyticOnNhd ℂ v₂ U → (∀ p ∈ U, ‖v₂ p‖ ≤ r) → ∀ δ : ℝ,
      (∀ p ∈ U, ‖v₁ p - v₂ p‖ ≤ δ) → ∀ p ∈ U, ‖Φ v₁ p - Φ v₂ p‖ ≤ δ / 2 := by
    intro v₁ v₂ _ hv₁ _ hv₂ δ hδ p hp
    have hv₁_half : ‖(c + v₁ p) - c‖ ≤ T.stateRadius / 2 := by
      rw [add_sub_cancel_left]
      exact (hv₁ p hp).trans (by dsimp [r]; linarith [T.stateRadius_positive])
    have hv₂_half : ‖(c + v₂ p) - c‖ ≤ T.stateRadius / 2 := by
      rw [add_sub_cancel_left]
      exact (hv₂ p hp).trans (by dsimp [r]; linarith [T.stateRadius_positive])
    have hlip := (truncatedTransform_state_lipschitz T K upper hq hR hx₀ hE
      (hH_bound p hp) (hmix p hp)).2 (c + v₁ p) (c + v₂ p) hv₁_half hv₂_half
    have hdiff : Φ v₁ p - Φ v₂ p =
        -(truncatedTransform T K upper q R (x₀, c + v₁ p) E (H p) -
          truncatedTransform T K upper q R (x₀, c + v₂ p) E (H p)) := by
      dsimp [Φ]; ring
    have hsub : (c + v₁ p) - (c + v₂ p) = v₁ p - v₂ p := by ring
    rw [hdiff, norm_neg]
    rw [hsub] at hlip
    calc ‖truncatedTransform T K upper q R (x₀, c + v₁ p) E (H p) -
          truncatedTransform T K upper q R (x₀, c + v₂ p) E (H p)‖
        ≤ 1 / 2 * ‖v₁ p - v₂ p‖ := hlip
      _ ≤ 1 / 2 * δ := mul_le_mul_of_nonneg_left (hδ p hp) (by norm_num)
      _ = δ / 2 := by ring
  obtain ⟨v, hv_an, hv_bd, hv_fix⟩ :=
    Hilbert16.AdditiveA.exists_bounded_analytic_fixedPoint hU hr Φ hmaps hcontr
  refine ⟨fun p => c + v p, ?_, ?_, ?_⟩
  · intro p hp
    exact analyticAt_const.add (hv_an p hp)
  · intro p hp
    simpa [c, r] using hv_bd p hp
  · intro p hp
    have hfp := hv_fix p hp
    dsimp [Φ] at hfp
    linear_combination -hfp

/-- The `j`-th Cauchy Taylor coefficient of `f : ℂ → ℂ` on the circle of radius `ρ` around `0`:
`(2 π i)⁻¹ ∮_{|w|=ρ} w^{-(j+1)} f(w) dw`. Source: `06-additive.tex:1155–1160`. -/
def cauchyTaylorCoeff (ρ : ℝ) (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ w in C(0, ρ), w⁻¹ ^ (j + 1) * f w

private lemma cauchy_kernel_geom_sub {w z : ℂ} (hw : w ≠ 0) (hwz : w - z ≠ 0) (K : ℕ) :
    (w - z)⁻¹ - ∑ j ∈ Finset.range K, z ^ j * w⁻¹ ^ (j + 1) =
      z ^ K * w⁻¹ ^ K * (w - z)⁻¹ := by
  induction K with
  | zero =>
    simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih]
    have h1 : w⁻¹ ^ (K + 1) = w⁻¹ ^ K * w⁻¹ := pow_succ w⁻¹ K
    rw [h1, pow_succ z K]
    field_simp [hw, hwz]
    ring

private lemma norm_two_pi_i_inv :
    ‖(2 * Real.pi * Complex.I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  simp

/-- Cauchy estimate for the `j`-th Taylor coefficient on `C(0, ρ)`:
if `‖f w‖ ≤ B` on `|w| = ρ` (`0 < ρ`), then `‖cauchyTaylorCoeff ρ f j‖ ≤ B / ρ ^ j`.
Source: `06-additive.tex:1155–1160`. -/
private theorem cauchyTaylorCoeff_bound {ρ B : ℝ} (hρ : 0 < ρ) (_hB : 0 ≤ B)
    {f : ℂ → ℂ} (hf_bound : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, ‖f w‖ ≤ B) (j : ℕ) :
    ‖cauchyTaylorCoeff ρ f j‖ ≤ B / ρ ^ j := by
  unfold cauchyTaylorCoeff
  rw [norm_mul, norm_two_pi_i_inv]
  have hint : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
      ‖w⁻¹ ^ (j + 1) * f w‖ ≤ ρ⁻¹ ^ (j + 1) * B := by
    intro w hw
    have hwnorm : ‖w‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    rw [norm_mul, norm_pow, norm_inv, hwnorm]
    exact mul_le_mul_of_nonneg_left (hf_bound w hw) (by positivity)
  have hcircle := circleIntegral.norm_integral_le_of_norm_le_const hρ.le hint
  have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity [Real.pi_pos]
  calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, ρ), w⁻¹ ^ (j + 1) * f w‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * ρ * (ρ⁻¹ ^ (j + 1) * B)) :=
        mul_le_mul_of_nonneg_left hcircle hpi
    _ = B / ρ ^ j := by
        have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity [Real.pi_pos]
        have hρ_ne : ρ ≠ 0 := hρ.ne'
        rw [pow_succ, inv_pow]
        field_simp [hpi_ne, hρ_ne]

/-- Step (e) Cauchy Taylor expansion with remainder on the disk `‖z‖ ≤ ρ / 2`:
if `f` is `DiffContOnCl` on `ball 0 ρ` (`0 < ρ`) and bounded by `B` on `sphere 0 ρ`, then
for every degree `K` and every `z` with `‖z‖ ≤ ρ / 2`,
`‖f z - ∑ j ∈ range (K + 1), cauchyTaylorCoeff ρ f j * z ^ j‖ ≤ 2 * B * (‖z‖ / ρ) ^ (K + 1)`.
Source: `06-additive.tex:1155–1160`. -/
private theorem cauchy_taylor_remainder_bound {ρ B : ℝ} (hρ : 0 < ρ) (_hB : 0 ≤ B)
    {f : ℂ → ℂ} (hf : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) ρ))
    (hf_bound : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, ‖f w‖ ≤ B)
    (K : ℕ) {z : ℂ} (hz : ‖z‖ ≤ ρ / 2) :
    ‖f z - ∑ j ∈ Finset.range (K + 1), cauchyTaylorCoeff ρ f j * z ^ j‖ ≤
      2 * B * (‖z‖ / ρ) ^ (K + 1) := by
  have hz_ball : z ∈ Metric.ball (0 : ℂ) ρ := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hcauchy : f z = (2 * Real.pi * Complex.I : ℂ)⁻¹ * ∮ w in C(0, ρ), (w - z)⁻¹ * f w := by
    have hcf := hf.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hz_ball
    simpa only [smul_eq_mul] using hcf.symm
  have hf_cont : ContinuousOn f (Metric.sphere (0 : ℂ) ρ) := by
    apply hf.continuousOn.mono
    rw [closure_ball _ hρ.ne']
    exact Metric.sphere_subset_closedBall
  have hw_ne : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, w ≠ 0 := by
    intro w hw h0
    have hwnorm : ‖w‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    rw [h0, norm_zero] at hwnorm
    linarith
  have hwz_norm : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, ρ / 2 ≤ ‖w - z‖ := by
    intro w hw
    have hwnorm : ‖w‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    have htri := norm_sub_norm_le w z
    linarith
  have hwz_ne : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, w - z ≠ 0 := by
    intro w hw h0
    have hge := hwz_norm w hw
    rw [h0, norm_zero] at hge
    linarith
  have hint_main : CircleIntegrable (fun w => (w - z)⁻¹ * f w) 0 ρ := by
    apply ContinuousOn.circleIntegrable hρ.le
    refine ContinuousOn.mul ?_ hf_cont
    exact (continuousOn_id.sub continuousOn_const).inv₀ hwz_ne
  have hint_term : ∀ j : ℕ, CircleIntegrable (fun w => z ^ j * (w⁻¹ ^ (j + 1) * f w)) 0 ρ := by
    intro j
    apply ContinuousOn.circleIntegrable hρ.le
    refine continuousOn_const.mul (ContinuousOn.mul ?_ hf_cont)
    exact (continuousOn_id.inv₀ hw_ne).pow (j + 1)
  have hint_sum_n : ∀ n : ℕ, CircleIntegrable
      (fun w => ∑ j ∈ Finset.range n, z ^ j * (w⁻¹ ^ (j + 1) * f w)) 0 ρ := by
    intro n
    apply ContinuousOn.circleIntegrable hρ.le
    refine continuousOn_finsetSum _ fun j _ => ?_
    exact continuousOn_const.mul (((continuousOn_id.inv₀ hw_ne).pow (j + 1)).mul hf_cont)
  have hsum_eq : ∀ n : ℕ, ∑ j ∈ Finset.range n, cauchyTaylorCoeff ρ f j * z ^ j =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C(0, ρ), ∑ j ∈ Finset.range n, z ^ j * (w⁻¹ ^ (j + 1) * f w) := by
    intro n
    induction n with
    | zero =>
      have h0 : ∮ _w in C(0, ρ), (0 : ℂ) = 0 := by
        simpa using (circleIntegral.integral_const_mul (0 : ℂ) (fun _ : ℂ => (0 : ℂ)) (c := 0) (R := ρ))
      simp [h0]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hstep : ∮ w in C(0, ρ),
          (∑ j ∈ Finset.range n, z ^ j * (w⁻¹ ^ (j + 1) * f w) +
            z ^ n * (w⁻¹ ^ (n + 1) * f w)) =
          (∮ w in C(0, ρ), ∑ j ∈ Finset.range n, z ^ j * (w⁻¹ ^ (j + 1) * f w)) +
            ∮ w in C(0, ρ), z ^ n * (w⁻¹ ^ (n + 1) * f w) :=
        circleIntegral.integral_add (hint_sum_n n) (hint_term n)
      have hmul : ∮ w in C(0, ρ), z ^ n * (w⁻¹ ^ (n + 1) * f w) =
          z ^ n * ∮ w in C(0, ρ), w⁻¹ ^ (n + 1) * f w :=
        circleIntegral.integral_const_mul (z ^ n) _ 0 ρ
      simp only [Finset.sum_range_succ]
      rw [hstep, hmul]
      unfold cauchyTaylorCoeff
      ring
  have hdiff_eq : f z - ∑ j ∈ Finset.range (K + 1), cauchyTaylorCoeff ρ f j * z ^ j =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ *
        ∮ w in C(0, ρ), ((w - z)⁻¹ * f w -
          ∑ j ∈ Finset.range (K + 1), z ^ j * (w⁻¹ ^ (j + 1) * f w)) := by
    rw [hcauchy, hsum_eq (K + 1), ← mul_sub,
      circleIntegral.integral_sub hint_main (hint_sum_n (K + 1))]
  have hbound_integrand : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
      ‖(w - z)⁻¹ * f w - ∑ j ∈ Finset.range (K + 1), z ^ j * (w⁻¹ ^ (j + 1) * f w)‖ ≤
        ‖z‖ ^ (K + 1) * ρ⁻¹ ^ (K + 1) * (ρ / 2)⁻¹ * B := by
    intro w hw
    have hfactor : (w - z)⁻¹ * f w -
        ∑ j ∈ Finset.range (K + 1), z ^ j * (w⁻¹ ^ (j + 1) * f w) =
        ((w - z)⁻¹ - ∑ j ∈ Finset.range (K + 1), z ^ j * w⁻¹ ^ (j + 1)) * f w := by
      rw [sub_mul, Finset.sum_mul]
      refine congr_arg₂ _ rfl (Finset.sum_congr rfl fun j _ => by ring)
    rw [hfactor, cauchy_kernel_geom_sub (hw_ne w hw) (hwz_ne w hw) (K + 1)]
    have hwnorm : ‖w‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_inv, norm_inv, hwnorm]
    have hinv_wz : ‖w - z‖⁻¹ ≤ (ρ / 2)⁻¹ :=
      inv_anti₀ (by positivity) (hwz_norm w hw)
    have h1 : ‖z‖ ^ (K + 1) * ρ⁻¹ ^ (K + 1) * ‖w - z‖⁻¹ ≤
        ‖z‖ ^ (K + 1) * ρ⁻¹ ^ (K + 1) * (ρ / 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_wz (by positivity)
    exact mul_le_mul h1 (hf_bound w hw) (norm_nonneg _) (by positivity)
  rw [hdiff_eq, norm_mul, norm_two_pi_i_inv]
  have hcircle := circleIntegral.norm_integral_le_of_norm_le_const hρ.le hbound_integrand
  have hpi : 0 ≤ (2 * Real.pi)⁻¹ := by positivity [Real.pi_pos]
  calc (2 * Real.pi)⁻¹ * ‖∮ w in C(0, ρ), ((w - z)⁻¹ * f w -
        ∑ j ∈ Finset.range (K + 1), z ^ j * (w⁻¹ ^ (j + 1) * f w))‖
      ≤ (2 * Real.pi)⁻¹ *
          (2 * Real.pi * ρ * (‖z‖ ^ (K + 1) * ρ⁻¹ ^ (K + 1) * (ρ / 2)⁻¹ * B)) :=
        mul_le_mul_of_nonneg_left hcircle hpi
    _ = 2 * B * (‖z‖ / ρ) ^ (K + 1) := by
        have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity [Real.pi_pos]
        have hρ_ne : ρ ≠ 0 := hρ.ne'
        rw [div_pow, inv_pow]
        field_simp [hpi_ne, hρ_ne]

private theorem passage_analyticAt_finAppend_local {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {m n : ℕ} {f : V → ComplexSpace m} {g : V → ComplexSpace n}
    {x : V} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    AnalyticAt ℂ (fun y => Fin.append (f y) (g y)) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using (analyticAt_pi_iff.mp hf) j
  · simpa only [Fin.append_right] using (analyticAt_pi_iff.mp hg) j

private theorem passage_analyticAt_scaleVector_local {m : ℕ} (v : ComplexSpace m) (x : ℂ) :
    AnalyticAt ℂ (fun t : ℂ => t • v) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  change AnalyticAt ℂ (fun t : ℂ => t * v i) x
  exact analyticAt_id.mul (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => v i) x)

/-- Schwarz bound for the residual field `S.field.value`: since `S.field.value` vanishes when both
fast profiles are `0`, on `‖X‖ ≤ S.profileRadius / 2`, `‖E‖, ‖H‖ ≤ S.profileRadius / 4`,
`‖η - parameterCenter‖ ≤ S.parameterRadius / 2`, and `‖z - stateCenter‖ < S.stateRadius`,
`‖S.field.value (X, E, H, z, η)‖ ≤ 8 * S.field.bound / S.profileRadius * (‖E‖ + ‖H‖)`.
Source: `06-additive.tex:62–68, 155–158`. -/
private theorem passage_field_value_bound_local (S : AdditiveBSpec)
    {X : ComplexSpace S.slow.count} {E : ComplexSpace S.left.count}
    {H : ComplexSpace S.right.count} {η : ComplexSpace S.ordinaryDimension} {z : ℂ}
    (hX : ‖X‖ ≤ S.profileRadius / 2)
    (hE : ‖E‖ ≤ S.profileRadius / 4) (hH : ‖H‖ ≤ S.profileRadius / 4)
    (hη : ‖η - complexify S.parameterCenter‖ ≤ S.parameterRadius / 2)
    (hz : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius) :
    ‖S.field.value (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
      (fun _ : Fin 1 => z)) η)‖ ≤
        8 * S.field.bound / S.profileRadius * (‖E‖ + ‖H‖) := by
  have hprof := S.profileRadius_positive
  have hparam := S.parameterRadius_positive
  have hXlt : ‖X‖ < S.profileRadius := by
    calc ‖X‖ ≤ S.profileRadius / 2 := hX
      _ < S.profileRadius := half_lt_self hprof
  have hηlt : ‖η - complexify S.parameterCenter‖ < S.parameterRadius := by
    calc ‖η - complexify S.parameterCenter‖ ≤ S.parameterRadius / 2 := hη
      _ < S.parameterRadius := half_lt_self hparam
  let t : ℝ := max ‖E‖ ‖H‖
  have hEt : ‖E‖ ≤ t := le_max_left _ _
  have hHt : ‖H‖ ≤ t := le_max_right _ _
  have htsum : t ≤ ‖E‖ + ‖H‖ := by
    dsimp [t]
    exact max_le (le_add_of_nonneg_right (norm_nonneg H))
      (le_add_of_nonneg_left (norm_nonneg E))
  by_cases ht0 : t = 0
  · have hE0 : E = 0 := norm_eq_zero.mp (by dsimp [t] at ht0; linarith [hEt, norm_nonneg E])
    have hH0 : H = 0 := norm_eq_zero.mp (by dsimp [t] at ht0; linarith [hHt, norm_nonneg H])
    subst E
    subst H
    have hzero := S.zero_fast X z η hXlt hz hηlt
    simpa using hzero
  · have ht_nonneg : 0 ≤ t := by dsimp [t]; positivity
    have htpos : 0 < t := by
      by_contra h
      have htle : t ≤ 0 := le_of_not_gt h
      have : t = 0 := le_antisymm htle ht_nonneg
      exact ht0 this
    have htroom : t < S.profileRadius := by
      have hmax : t ≤ S.profileRadius / 4 := by
        dsimp [t]
        exact max_le hE hH
      linarith [hprof]
    let ρ : ℝ := S.profileRadius / t
    have hρone : 1 < ρ := by
      dsimp [ρ]
      exact (lt_div_iff₀ htpos).2 (by simpa using htroom)
    let arg : ℂ → ComplexSpace
        (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
      fun w => Fin.append (Fin.append (Fin.append (Fin.append X (w • E)) (w • H))
        (fun _ : Fin 1 => z)) η
    let f : ℂ → ℂ := fun w => S.field.value (arg w)
    have hdomain : ∀ w ∈ Metric.ball (0 : ℂ) ρ,
        arg w ∈ S.field.domain := by
      intro w hw
      have hwnorm : ‖w‖ < ρ := by
        simpa [Metric.mem_ball, dist_zero_right] using hw
      have hwt : ‖w‖ * t < S.profileRadius := by
        dsimp [ρ] at hwnorm
        exact (lt_div_iff₀ htpos).mp hwnorm
      have hEw : ‖w • E‖ < S.profileRadius := by
        calc ‖w • E‖ = ‖w‖ * ‖E‖ := norm_smul _ _
          _ ≤ ‖w‖ * t := mul_le_mul_of_nonneg_left hEt (norm_nonneg w)
          _ < S.profileRadius := hwt
      have hHw : ‖w • H‖ < S.profileRadius := by
        calc ‖w • H‖ = ‖w‖ * ‖H‖ := norm_smul _ _
          _ ≤ ‖w‖ * t := mul_le_mul_of_nonneg_left hHt (norm_nonneg w)
          _ < S.profileRadius := hwt
      exact S.larger_room X (w • E) (w • H) z η hXlt hEw hHw hz hηlt
    have harg_analytic : ∀ w : ℂ, AnalyticAt ℂ arg w := by
      intro w
      dsimp [arg]
      refine passage_analyticAt_finAppend_local
        (passage_analyticAt_finAppend_local
          (passage_analyticAt_finAppend_local
            (passage_analyticAt_finAppend_local analyticAt_const
              (passage_analyticAt_scaleVector_local E w))
            (passage_analyticAt_scaleVector_local H w))
          ?_) analyticAt_const
      apply analyticAt_pi_iff.mpr
      intro i
      exact analyticAt_const
    have hdiff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) ρ) := by
      intro w hw
      have hf : AnalyticAt ℂ S.field.value (arg w) :=
        S.field.analytic _ (hdomain w hw)
      have hcomp := hf.comp (harg_analytic w)
      simpa [f, Function.comp_def] using hcomp.differentiableAt.differentiableWithinAt
    have hfzero : f 0 = 0 := by
      simpa [f, arg] using S.zero_fast X z η hXlt hz hηlt
    have hmaps : MapsTo f (Metric.ball (0 : ℂ) ρ) (Metric.closedBall (f 0) S.field.bound) := by
      intro w hw
      rw [hfzero, mem_closedBall_zero_iff]
      exact S.field.bounded _ (hdomain w hw)
    have h1ball : (1 : ℂ) ∈ Metric.ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff]
      simpa using hρone
    have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hdiff hmaps h1ball
    rw [hfzero, dist_zero_right, dist_zero_right] at hschwarz
    have hval : ‖f 1‖ ≤ S.field.bound / ρ * ‖(1 : ℂ)‖ := hschwarz
    have hval' : ‖f 1‖ ≤ S.field.bound * t / S.profileRadius := by
      have heq : S.field.bound / ρ * ‖(1 : ℂ)‖ =
          S.field.bound * t / S.profileRadius := by
        dsimp [ρ]
        simp only [norm_one, mul_one]
        field_simp
      rwa [heq] at hval
    have htarget : S.field.bound * t / S.profileRadius ≤
        8 * S.field.bound / S.profileRadius * (‖E‖ + ‖H‖) := by
      calc S.field.bound * t / S.profileRadius =
          (S.field.bound / S.profileRadius) * t := by ring
        _ ≤ (S.field.bound / S.profileRadius) * (‖E‖ + ‖H‖) :=
          mul_le_mul_of_nonneg_left htsum
            (div_nonneg S.field.bound_positive.le hprof.le)
        _ ≤ 8 * S.field.bound / S.profileRadius * (‖E‖ + ‖H‖) := by
          have hsum : 0 ≤ ‖E‖ + ‖H‖ := add_nonneg (norm_nonneg E) (norm_nonneg H)
          have hb : 0 ≤ S.field.bound / S.profileRadius :=
            div_nonneg S.field.bound_positive.le hprof.le
          have hprod : 0 ≤ (S.field.bound / S.profileRadius) * (‖E‖ + ‖H‖) :=
            mul_nonneg hb hsum
          calc
            (S.field.bound / S.profileRadius) * (‖E‖ + ‖H‖) ≤
                8 * (S.field.bound / S.profileRadius) * (‖E‖ + ‖H‖) := by nlinarith
            _ = 8 * S.field.bound / S.profileRadius * (‖E‖ + ‖H‖) := by ring
    have hfeq : f 1 = S.field.value
        (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
          (fun _ : Fin 1 => z)) η) := by
      simp [f, arg]
    rw [← hfeq]
    exact hval'.trans htarget

/-- State Lipschitz bound for the residual field `S.field.value` on `closedBall stateCenter (S.stateRadius / 2)`,
with Lipschitz constant `O(‖E‖ + ‖H‖)`. Source: `06-additive.tex:62–68, 155–158, 1138–1145`. -/
private theorem passage_field_state_lipschitz_local (S : AdditiveBSpec)
    {X : ComplexSpace S.slow.count} {E : ComplexSpace S.left.count}
    {H : ComplexSpace S.right.count} {η : ComplexSpace S.ordinaryDimension}
    (hX : ‖X‖ ≤ S.profileRadius / 2)
    (hE : ‖E‖ ≤ S.profileRadius / 4) (hH : ‖H‖ ≤ S.profileRadius / 4)
    (hη : ‖η - complexify S.parameterCenter‖ ≤ S.parameterRadius / 2)
    {z z' : ℂ} (hz : ‖z - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 2)
    (hz' : ‖z' - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 2) :
    ‖S.field.value (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
        (fun _ : Fin 1 => z)) η) -
      S.field.value (Fin.append (Fin.append (Fin.append (Fin.append X E) H)
        (fun _ : Fin 1 => z')) η)‖ ≤
      32 * S.field.bound / (S.profileRadius * S.stateRadius) *
        (‖E‖ + ‖H‖) * ‖z - z'‖ := by
  let c : ℂ := S.stateCenter
  let arg : ℂ → ComplexSpace
      (S.slow.count + S.left.count + S.right.count + 1 + S.ordinaryDimension) :=
    fun w => Fin.append (Fin.append (Fin.append (Fin.append X E) H)
      (fun _ : Fin 1 => w)) η
  let f : ℂ → ℂ := fun w => S.field.value (arg w)
  let B : ℝ := 8 * S.field.bound / S.profileRadius * (‖E‖ + ‖H‖)
  let C : ℝ := 32 * S.field.bound / (S.profileRadius * S.stateRadius) *
    (‖E‖ + ‖H‖)
  have hXlt : ‖X‖ < S.profileRadius := by
    calc ‖X‖ ≤ S.profileRadius / 2 := hX
      _ < S.profileRadius := half_lt_self S.profileRadius_positive
  have hηlt : ‖η - complexify S.parameterCenter‖ < S.parameterRadius := by
    calc ‖η - complexify S.parameterCenter‖ ≤ S.parameterRadius / 2 := hη
      _ < S.parameterRadius := half_lt_self S.parameterRadius_positive
  have hdomain : ∀ w ∈ Metric.ball c S.stateRadius,
      arg w ∈ S.field.domain := by
    intro w hw
    have hw' : ‖w - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      simpa [c, Metric.mem_ball, dist_eq_norm] using hw
    have hElt : ‖E‖ < S.profileRadius := by
      calc ‖E‖ ≤ S.profileRadius / 4 := hE
        _ < S.profileRadius := by linarith [S.profileRadius_positive]
    have hHlt : ‖H‖ < S.profileRadius := by
      calc ‖H‖ ≤ S.profileRadius / 4 := hH
        _ < S.profileRadius := by linarith [S.profileRadius_positive]
    exact S.larger_room X E H w η hXlt hElt hHlt hw' hηlt
  have hanalytic : ∀ w ∈ Metric.ball c S.stateRadius, AnalyticAt ℂ f w := by
    intro w hw
    have harg : AnalyticAt ℂ arg w := by
      dsimp [arg]
      exact passage_analyticAt_finAppend_local
        (passage_analyticAt_finAppend_local
          (passage_analyticAt_finAppend_local
            (passage_analyticAt_finAppend_local analyticAt_const analyticAt_const)
            analyticAt_const)
          (by
            apply analyticAt_pi_iff.mpr
            intro i
            exact analyticAt_id))
        analyticAt_const
    have hf : AnalyticAt ℂ S.field.value (arg w) := S.field.analytic _ (hdomain w hw)
    have hcomp := hf.comp harg
    simpa [f, Function.comp_def] using hcomp
  have hdiff : DifferentiableOn ℂ f (Metric.ball c S.stateRadius) := by
    intro w hw
    exact (hanalytic w hw).differentiableAt.differentiableWithinAt
  have hbound : ∀ w ∈ Metric.ball c S.stateRadius, ‖f w‖ ≤ B := by
    intro w hw
    have hw' : ‖w - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      simpa [c, Metric.mem_ball, dist_eq_norm] using hw
    simpa [f, B] using passage_field_value_bound_local S hX hE hH hη hw'
  have hzmem : z ∈ Metric.closedBall c (S.stateRadius / 2) := by
    simpa [c, Metric.mem_closedBall, dist_eq_norm] using hz
  have hz'mem : z' ∈ Metric.closedBall c (S.stateRadius / 2) := by
    simpa [c, Metric.mem_closedBall, dist_eq_norm] using hz'
  have hderiv : ∀ w ∈ Metric.closedBall c (S.stateRadius / 2), ‖deriv f w‖ ≤ C := by
    intro w hw
    let δ : ℝ := S.stateRadius / 4
    have hδ : 0 < δ := by dsimp [δ]; positivity [S.stateRadius_positive]
    have hwc : dist w c ≤ S.stateRadius / 2 := by
      simpa [Metric.mem_closedBall] using hw
    have hsub : closure (Metric.ball w δ) ⊆ Metric.ball c S.stateRadius := by
      rw [closure_ball _ hδ.ne']
      intro u hu
      rw [Metric.mem_closedBall] at hu
      have huw : dist u w ≤ δ := by simpa [dist_comm] using hu
      have huc : dist u c < S.stateRadius := calc
        dist u c ≤ dist u w + dist w c := dist_triangle _ _ _
        _ ≤ δ + S.stateRadius / 2 := add_le_add huw hwc
        _ < S.stateRadius := by dsimp [δ]; linarith [S.stateRadius_positive]
      exact Metric.mem_ball.mpr huc
    have hd : DiffContOnCl ℂ f (Metric.ball w δ) := (hdiff.mono hsub).diffContOnCl
    have hsphere : ∀ u ∈ Metric.sphere w δ, ‖f u‖ ≤ B := by
      intro u hu
      apply hbound u
      apply hsub
      rw [closure_ball _ hδ.ne']
      exact Metric.sphere_subset_closedBall hu
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hd hsphere
    have hcoeff : B / δ = C := by
      dsimp [B, C, δ]
      have hprof := S.profileRadius_positive.ne'
      have hstate := S.stateRadius_positive.ne'
      field_simp
      ring
    calc ‖deriv f w‖ ≤ B / δ := hcauchy
      _ = C := hcoeff
  have hdiffClosed : ∀ w ∈ Metric.closedBall c (S.stateRadius / 2), DifferentiableAt ℂ f w := by
    intro w hw
    have hwfull : w ∈ Metric.ball c S.stateRadius := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hwc : dist w c ≤ S.stateRadius / 2 := by simpa [Metric.mem_closedBall] using hw
      have hwc' : dist w c < S.stateRadius := by linarith [S.stateRadius_positive]
      simpa [Metric.mem_ball, dist_eq_norm] using hwc'
    exact (hanalytic w hwfull).differentiableAt
  have hconv := convex_closedBall c (S.stateRadius / 2)
  have hlip := hconv.norm_image_sub_le_of_norm_deriv_le hdiffClosed hderiv hz'mem hzmem
  simpa [f, B, C, c, dist_eq_norm] using hlip

/-! ### 4. Steps (b)–(h): Self-contained helper lemmas for the residual charge expansion -/

private lemma q_ne_zero_of_mem_wideClockRoom {θ₀ s₀ α₀ : ℝ} (hθ₀ : 1 ≤ θ₀)
    {upper : Bool} {q Q : ℂ} (hqQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper) :
    q ≠ 0 := by
  intro hq0
  have hre : θ₀ < q.re := hqQ.1
  rw [hq0, Complex.zero_re] at hre
  linarith

/-- Fundamental theorem of calculus on `Icc 0 1` for a continuous complex-valued integrand. -/
private lemma hasDerivWithinAt_integral_of_continuousOn_Icc_local {f : ℝ → ℂ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (fun τ : ℝ => ∫ s in (0 : ℝ)..τ, f s) (f t) (Icc (0 : ℝ) 1) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hcont : ContinuousWithinAt f (Icc (0 : ℝ) 1) t := hf t ht
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp hcont ε hε
  filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ))
    self_mem_nhdsWithin] with τ ⟨hτ_ball, hτ⟩
  have hτ_dist : |τ - t| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hτ_ball
  have hint1 : IntervalIntegrable f MeasureTheory.volume 0 t :=
    (hf.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht)).intervalIntegrable
  have hint2 : IntervalIntegrable f MeasureTheory.volume t τ :=
    (hf.mono (uIcc_subset_Icc ht hτ)).intervalIntegrable
  have hconst : IntervalIntegrable (fun _ : ℝ => f t) MeasureTheory.volume t τ :=
    intervalIntegrable_const
  have hsplit : (∫ s in (0 : ℝ)..τ, f s) - (∫ s in (0 : ℝ)..t, f s) - (τ - t) • f t =
      ∫ s in t..τ, (f s - f t) := by
    have hadd := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hc : ∫ s in t..τ, f t = (τ - t) • f t := intervalIntegral.integral_const (f t)
    rw [intervalIntegral.integral_sub hint2 hconst, hc, ← hadd]
    abel
  rw [hsplit]
  have hbd : ∀ s ∈ Set.uIoc t τ, ‖f s - f t‖ ≤ ε := by
    intro s hs
    have hs_uIcc : s ∈ Set.uIcc t τ := Set.uIoc_subset_uIcc hs
    have hs_Icc : s ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht hτ hs_uIcc
    have hs_dist : dist s t < δ := by
      rw [Real.dist_eq]
      rcases Set.mem_uIcc.mp hs_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : |s - t| ≤ |τ - t| := by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
        exact lt_of_le_of_lt this hτ_dist
      · have : |s - t| ≤ |τ - t| := by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        exact lt_of_le_of_lt this hτ_dist
    exact le_of_lt (by simpa [dist_eq_norm] using hclose hs_Icc hs_dist)
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  simpa only [Real.norm_eq_abs, mul_comm ε] using hint_norm

/-- Joint continuity of `(p, t) ↦ ∫ s in 0..t, g p s` on `U ×ˢ Icc 0 1` for a bounded continuous
parametric integrand on a finite-dimensional complex space. -/
private lemma continuousOn_param_intervalIntegral_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {M : ℝ} (hM : 0 ≤ M)
    {g : E → ℝ → ℂ} (hg : ContinuousOn (fun ps : E × ℝ => g ps.1 ps.2) (U ×ˢ Icc (0 : ℝ) 1))
    (hbd : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, ‖g p s‖ ≤ M) :
    ContinuousOn (fun pt : E × ℝ => ∫ s in (0 : ℝ)..pt.2, g pt.1 s) (U ×ˢ Icc (0 : ℝ) 1) := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  intro ⟨z₀, t₀⟩ ⟨hz₀, ht₀⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let R : ℝ := r₀ / 2
  have hR : 0 < R := half_pos hr₀
  have hclosed_sub : Metric.closedBall z₀ R ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball
  let K : Set (E × ℝ) := Metric.closedBall z₀ R ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := (isCompact_closedBall z₀ R).prod isCompact_Icc
  have hK_sub : K ⊆ U ×ˢ Icc (0 : ℝ) 1 := Set.prod_mono hclosed_sub Subset.rfl
  have hunif : UniformContinuousOn (fun zs : E × ℝ => g zs.1 zs.2) K :=
    hK.uniformContinuousOn_of_continuous (hg.mono hK_sub)
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 3) (by linarith)
  let δ₂ : ℝ := ε / (3 * (M + 1))
  have hδ₂ : 0 < δ₂ := div_pos (by linarith) (by positivity)
  let δ : ℝ := min R (min δ₁ δ₂)
  have hδ : 0 < δ := lt_min hR (lt_min hδ₁ hδ₂)
  refine ⟨δ, hδ, ?_⟩
  rintro ⟨z, t⟩ ⟨hzU, ht⟩ hdist
  have hdist_z : dist z z₀ < δ := lt_of_le_of_lt (le_max_left _ _) hdist
  have hdist_t : dist t t₀ < δ := lt_of_le_of_lt (le_max_right _ _) hdist
  have hz_closed : z ∈ Metric.closedBall z₀ R :=
    Metric.mem_closedBall.mpr (le_of_lt (lt_of_lt_of_le hdist_z (min_le_left _ _)))
  have hz₀_closed : z₀ ∈ Metric.closedBall z₀ R := Metric.mem_closedBall_self hR.le
  have hcont_z : ContinuousOn (g z) (Icc (0 : ℝ) 1) :=
    hg.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hzU, hs⟩)
  have hcont_z₀ : ContinuousOn (g z₀) (Icc (0 : ℝ) 1) :=
    hg.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hz₀, hs⟩)
  have hint_0_t₀_z : IntervalIntegrable (g z) MeasureTheory.volume 0 t₀ :=
    (hcont_z.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht₀)).intervalIntegrable
  have hint_t₀_t_z : IntervalIntegrable (g z) MeasureTheory.volume t₀ t :=
    (hcont_z.mono (uIcc_subset_Icc ht₀ ht)).intervalIntegrable
  have hint_0_t₀_z₀ : IntervalIntegrable (g z₀) MeasureTheory.volume 0 t₀ :=
    (hcont_z₀.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht₀)).intervalIntegrable
  have hsplit : (∫ s in (0 : ℝ)..t, g z s) - (∫ s in (0 : ℝ)..t₀, g z₀ s) =
      (∫ s in (0 : ℝ)..t₀, (g z s - g z₀ s)) + (∫ s in t₀..t, g z s) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_t₀_z hint_t₀_t_z,
      intervalIntegral.integral_sub hint_0_t₀_z hint_0_t₀_z₀]
    abel
  have hpart1 : ‖∫ s in (0 : ℝ)..t₀, (g z s - g z₀ s)‖ ≤ ε / 3 := by
    have h1 : ∀ s ∈ Set.uIoc (0 : ℝ) t₀, ‖g z s - g z₀ s‖ ≤ ε / 3 := by
      intro s hs
      have hsIcc : s ∈ Icc (0 : ℝ) 1 :=
        uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht₀ (Set.uIoc_subset_uIcc hs)
      have hd_pair : dist (z, s) (z₀, s) < δ₁ := by
        simpa [Prod.dist_eq] using lt_of_lt_of_le hdist_z ((min_le_right _ _).trans (min_le_left _ _))
      have hcl := hclose (z, s) ⟨hz_closed, hsIcc⟩ (z₀, s) ⟨hz₀_closed, hsIcc⟩ hd_pair
      rw [dist_eq_norm] at hcl
      exact hcl.le
    calc ‖∫ s in (0 : ℝ)..t₀, (g z s - g z₀ s)‖
        ≤ (ε / 3) * |t₀ - 0| := intervalIntegral.norm_integral_le_of_norm_le_const h1
      _ ≤ (ε / 3) * 1 := by
          rw [sub_zero, abs_of_nonneg ht₀.1]
          exact mul_le_mul_of_nonneg_left ht₀.2 (by positivity)
      _ = ε / 3 := mul_one _
  have hpart2 : ‖∫ s in t₀..t, g z s‖ ≤ ε / 3 := by
    have h2 : ∀ s ∈ Set.uIoc t₀ t, ‖g z s‖ ≤ M := by
      intro s hs
      exact hbd z hzU s (uIcc_subset_Icc ht₀ ht (Set.uIoc_subset_uIcc hs))
    have ht_lt : |t - t₀| < δ₂ := by
      have : dist t t₀ < δ₂ := lt_of_lt_of_le hdist_t ((min_le_right _ _).trans (min_le_right _ _))
      simpa [Real.dist_eq] using this
    calc ‖∫ s in t₀..t, g z s‖
        ≤ M * |t - t₀| := intervalIntegral.norm_integral_le_of_norm_le_const h2
      _ ≤ (M + 1) * δ₂ := by nlinarith [ht_lt, abs_nonneg (t - t₀)]
      _ = ε / 3 := by dsimp [δ₂]; field_simp
  rw [dist_eq_norm, hsplit]
  calc ‖(∫ s in (0 : ℝ)..t₀, (g z s - g z₀ s)) + (∫ s in t₀..t, g z s)‖
      ≤ ‖∫ s in (0 : ℝ)..t₀, (g z s - g z₀ s)‖ + ‖∫ s in t₀..t, g z s‖ := norm_add_le _ _
    _ ≤ ε / 3 + ε / 3 := add_le_add hpart1 hpart2
    _ < ε := by linarith

/-- Analyticity in parameters of `p ↦ ∫ s in 0..τ, G s p` via uniform convergence of Riemann sums
and `Hilbert16.OneRateLayers.analyticOnNhd_of_tendstoUniformlyOn`. -/
private lemma analyticOnNhd_intervalIntegral_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U) {τ : ℝ} (hτ : 0 ≤ τ)
    {G : ℝ → E → ℂ} (hG_an : ∀ s ∈ Icc (0 : ℝ) τ, AnalyticOnNhd ℂ (G s) U)
    (hG_cont : ContinuousOn (fun ps : E × ℝ => G ps.2 ps.1) (U ×ˢ Icc (0 : ℝ) τ)) :
    AnalyticOnNhd ℂ (fun p : E => ∫ s in (0 : ℝ)..τ, G s p) U := by
  classical
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · have hzero : (fun p : E => ∫ s in (0 : ℝ)..0, G s p) = fun _ => 0 := by
      funext p
      exact intervalIntegral.integral_same
    rw [hzero]
    exact analyticOnNhd_const
  · let n : ℕ := Module.finrank ℂ E
    let e : E ≃L[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ E).equivFunL
    let U' : Set (Fin n → ℂ) := e.symm ⁻¹' U
    have hU' : IsOpen U' := hU.preimage e.symm.continuous
    suffices hF' : AnalyticOnNhd ℂ (fun z : Fin n → ℂ => ∫ s in (0 : ℝ)..τ, G s (e.symm z)) U' by
      have ha := hF'.compContinuousLinearMap (u := e.toContinuousLinearMap)
      have hset : e ⁻¹' U' = U := by ext x; simp [U']
      simpa [Function.comp_def, hset] using ha
    intro z₀ hz₀
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hU' z₀ hz₀
    let R : ℝ := r₀ / 2
    have hR : 0 < R := half_pos hr₀
    have hball_sub : Metric.ball z₀ R ⊆ U' :=
      (Metric.ball_subset_ball (half_le_self hr₀.le)).trans hball
    have hclosed_sub : Metric.closedBall z₀ R ⊆ U' :=
      (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball
    let K : Set ((Fin n → ℂ) × ℝ) := Metric.closedBall z₀ R ×ˢ Icc (0 : ℝ) τ
    have hK : IsCompact K := (isCompact_closedBall z₀ R).prod isCompact_Icc
    have hg_cont : ContinuousOn (fun zs : (Fin n → ℂ) × ℝ => G zs.2 (e.symm zs.1)) K :=
      hG_cont.comp (e.symm.continuous.prodMap continuous_id).continuousOn
        (fun zs hzs => ⟨hclosed_sub hzs.1, hzs.2⟩)
    have hunif : UniformContinuousOn (fun zs : (Fin n → ℂ) × ℝ => G zs.2 (e.symm zs.1)) K :=
      hK.uniformContinuousOn_of_continuous hg_cont
    let S_riem : ℕ → (Fin n → ℂ) → ℂ := fun N z =>
      ∑ k ∈ Finset.range (N + 1),
        (((τ / ((N + 1 : ℕ) : ℝ)) : ℝ) : ℂ) *
          G ((k : ℝ) * τ / ((N + 1 : ℕ) : ℝ)) (e.symm z)
    have h_node_mem : ∀ (N k : ℕ), k ∈ Finset.range (N + 1) →
        (k : ℝ) * τ / ((N + 1 : ℕ) : ℝ) ∈ Icc (0 : ℝ) τ := by
      intro N k hk
      have hk_le : (k : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by
        exact_mod_cast (Finset.mem_range.mp hk).le
      have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hNpos]
      nlinarith
    have hS_an : ∀ N : ℕ, AnalyticOnNhd ℂ (S_riem N) (Metric.ball z₀ R) := by
      intro N z hz
      exact Finset.analyticAt_fun_sum _ fun k hk =>
        analyticAt_const.mul
          (((hG_an _ (h_node_mem N k hk)).compContinuousLinearMap
            (u := e.symm.toContinuousLinearMap)) z (hball_sub hz))
    have hS_tendsto : TendstoUniformlyOn S_riem
        (fun z : Fin n → ℂ => ∫ s in (0 : ℝ)..τ, G s (e.symm z))
        Filter.atTop (Metric.ball z₀ R) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ, hclose⟩ :=
        Metric.uniformContinuousOn_iff.mp hunif (ε / (2 * τ)) (by positivity)
      obtain ⟨N₀, hN₀⟩ := exists_nat_gt (τ / δ)
      refine Filter.eventually_atTop.mpr ⟨N₀, ?_⟩
      intro N hN z hz
      have hz_closed : z ∈ Metric.closedBall z₀ R := Metric.ball_subset_closedBall hz
      let M_step : ℝ := ((N + 1 : ℕ) : ℝ)
      have hM_pos : 0 < M_step := by dsimp [M_step]; positivity
      have hstep_lt : τ / M_step < δ := by
        have h1 : τ / δ < M_step := by
          dsimp [M_step]
          exact lt_trans hN₀ (by exact_mod_cast Nat.lt_succ_of_le hN)
        exact (div_lt_iff₀ hM_pos).mpr ((div_lt_iff₀ hδ).mp h1 |>.trans_eq (mul_comm _ _))
      have hslice_cont : ContinuousOn (fun s => G s (e.symm z)) (Icc (0 : ℝ) τ) :=
        hg_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hz_closed, hs⟩)
      let pts : ℕ → ℝ := fun k => (k : ℝ) * τ / M_step
      have hpts_mem : ∀ k ≤ N + 1, pts k ∈ Icc (0 : ℝ) τ := by
        intro k hk
        have hk_le : (k : ℝ) ≤ M_step := by dsimp [M_step]; exact_mod_cast hk
        refine ⟨by dsimp [pts]; positivity, ?_⟩
        dsimp [pts]
        rw [div_le_iff₀ hM_pos]
        nlinarith
      have hpts_int : ∀ k < N + 1,
          IntervalIntegrable (fun s => G s (e.symm z)) MeasureTheory.volume
            (pts k) (pts (k + 1)) := by
        intro k hk
        exact (hslice_cont.mono
          (uIcc_subset_Icc (hpts_mem k hk.le) (hpts_mem (k + 1) hk))).intervalIntegrable
      have hsum_int := intervalIntegral.sum_integral_adjacent_intervals hpts_int
      have hpts0 : pts 0 = 0 := by simp [pts]
      have hptsN : pts (N + 1) = τ := by
        dsimp [pts, M_step]
        field_simp
      rw [hpts0, hptsN] at hsum_int
      have hdiff_eq : (∫ s in (0 : ℝ)..τ, G s (e.symm z)) - S_riem N z =
          ∑ k ∈ Finset.range (N + 1),
            ∫ s in (pts k)..(pts (k + 1)), (G s (e.symm z) - G (pts k) (e.symm z)) := by
        rw [← hsum_int]
        dsimp [S_riem]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk_lt : k < N + 1 := Finset.mem_range.mp hk
        have hconst_int : IntervalIntegrable (fun _ : ℝ => G (pts k) (e.symm z))
            MeasureTheory.volume (pts k) (pts (k + 1)) := intervalIntegrable_const
        rw [intervalIntegral.integral_sub (hpts_int k hk_lt) hconst_int,
          intervalIntegral.integral_const]
        have hlen : pts (k + 1) - pts k = τ / M_step := by
          dsimp [pts]
          push_cast
          ring
        rw [hlen, Complex.real_smul]
      rw [dist_eq_norm, hdiff_eq]
      have hterm_bd : ∀ k ∈ Finset.range (N + 1),
          ‖∫ s in (pts k)..(pts (k + 1)), (G s (e.symm z) - G (pts k) (e.symm z))‖ ≤
            (ε / (2 * τ)) * (τ / M_step) := by
        intro k hk
        have hk_lt : k < N + 1 := Finset.mem_range.mp hk
        have hpts_le : pts k ≤ pts (k + 1) := by
          have : pts (k + 1) - pts k = τ / M_step := by dsimp [pts]; push_cast; ring
          linarith [div_pos hτ_pos hM_pos]
        have hsub_bd : ∀ s ∈ Set.uIoc (pts k) (pts (k + 1)),
            ‖G s (e.symm z) - G (pts k) (e.symm z)‖ ≤ ε / (2 * τ) := by
          intro s hs
          rw [Set.uIoc_of_le hpts_le] at hs
          have hs_mem : s ∈ Icc (0 : ℝ) τ :=
            ⟨le_trans (hpts_mem k hk_lt.le).1 hs.1.le, le_trans hs.2 (hpts_mem (k + 1) hk_lt).2⟩
          have hd_pair : dist (z, s) (z, pts k) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
              abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
            have hlen : pts (k + 1) - pts k = τ / M_step := by dsimp [pts]; push_cast; ring
            linarith [hs.2]
          have hcl := hclose (z, s) ⟨hz_closed, hs_mem⟩ (z, pts k) ⟨hz_closed, hpts_mem k hk_lt.le⟩ hd_pair
          rw [dist_eq_norm] at hcl
          exact hcl.le
        have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hsub_bd
        have hlen : |pts (k + 1) - pts k| = τ / M_step := by
          rw [abs_of_nonneg (sub_nonneg.mpr hpts_le)]
          dsimp [pts]; push_cast; ring
        rwa [hlen] at hint_le
      calc ‖∑ k ∈ Finset.range (N + 1),
            ∫ s in (pts k)..(pts (k + 1)), (G s (e.symm z) - G (pts k) (e.symm z))‖
          ≤ ∑ k ∈ Finset.range (N + 1),
              ‖∫ s in (pts k)..(pts (k + 1)), (G s (e.symm z) - G (pts k) (e.symm z))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (N + 1), (ε / (2 * τ)) * (τ / M_step) :=
            Finset.sum_le_sum hterm_bd
        _ = ε / 2 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            dsimp [M_step]
            have hτ_ne : τ ≠ 0 := hτ_pos.ne'
            have hM_ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := hM_pos.ne'
            field_simp [hτ_ne, hM_ne]
        _ < ε := half_lt_self hε
    exact Hilbert16.OneRateLayers.analyticOnNhd_of_tendstoUniformlyOn Metric.isOpen_ball
      hS_an hS_tendsto z₀ (Metric.mem_ball_self hR)

/-- Parametric analytic Volterra ODE existence on `Icc 0 1` by Picard iteration:
given `u₀ : E → ℂ` analytic on `U` within `r₀` of `c`, and a drift `K : E → ℝ → ℂ → ℂ`
continuous on `U ×ˢ Icc 0 1 ×ˢ closedBall c (r₀ + r₁)`, analytic in `(p, z)` on
`U ×ˢ ball c r_an` (`r₀ + r₁ < r_an`) for each `t ∈ Icc 0 1`, bounded by `r₁`, and
`z`-Lipschitz with constant `L ≥ 0`, there is a Picard limit `u : E → ℝ → ℂ` analytic in
`p ∈ U`, staying in `closedBall c (r₀ + r₁)`, starting at `u₀`, and solving
`du/dt = K p t (u p t)` on `Icc 0 1`. Source: `06-additive.tex:1118–1125, 1147–1157`. -/
private theorem exists_analytic_volterra_local {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] {U : Set E} (hU : IsOpen U)
    {c : ℂ} {r₀ r₁ r_an L : ℝ} (_hr₀ : 0 ≤ r₀) (hr₁ : 0 < r₁) (hran : r₀ + r₁ < r_an) (hL : 0 ≤ L)
    {u₀ : E → ℂ} (hu₀_an : AnalyticOnNhd ℂ u₀ U)
    (hu₀_bd : ∀ p ∈ U, ‖u₀ p - c‖ ≤ r₀)
    {K : E → ℝ → ℂ → ℂ}
    (hK_cont : ContinuousOn (fun x : E × ℝ × ℂ => K x.1 x.2.1 x.2.2)
      (U ×ˢ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall c (r₀ + r₁)))
    (hK_an : ∀ t ∈ Icc (0 : ℝ) 1,
      AnalyticOnNhd ℂ (fun pz : E × ℂ => K pz.1 t pz.2) (U ×ˢ Metric.ball c r_an))
    (hK_bd : ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ Metric.closedBall c (r₀ + r₁), ‖K p t z‖ ≤ r₁)
    (hK_lip : ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z₁ ∈ Metric.closedBall c (r₀ + r₁),
      ∀ z₂ ∈ Metric.closedBall c (r₀ + r₁), ‖K p t z₁ - K p t z₂‖ ≤ L * ‖z₁ - z₂‖) :
    ∃ u : E → ℝ → ℂ,
      ContinuousOn (fun pt : E × ℝ => u pt.1 pt.2) (U ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun p => u p t) U) ∧
      (∀ p ∈ U, u p 0 = u₀ p) ∧
      (∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, ‖u p t - c‖ ≤ r₀ + r₁ ∧
        HasDerivWithinAt (u p) (K p t (u p t)) (Icc (0 : ℝ) 1) t) := by
  classical
  let r : ℝ := r₀ + r₁
  let iter : ℕ → E → ℝ → ℂ :=
    Nat.rec (fun p _ => u₀ p) (fun _ prev p t => u₀ p + ∫ s in (0 : ℝ)..t, K p s (prev p s))
  have hiter_zero (p : E) (t : ℝ) : iter 0 p t = u₀ p := rfl
  have hiter_succ (k : ℕ) (p : E) (t : ℝ) :
      iter (k + 1) p t = u₀ p + ∫ s in (0 : ℝ)..t, K p s (iter k p s) := rfl
  have hclosed_in_ball : Metric.closedBall c r ⊆ Metric.ball c r_an :=
    Metric.closedBall_subset_ball hran
  have hprops : ∀ k : ℕ,
      ContinuousOn (fun pt : E × ℝ => iter k pt.1 pt.2) (U ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, iter k p t ∈ Metric.closedBall c r) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun p => iter k p t) U) := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, ?_, ?_⟩
        · exact hu₀_an.continuousOn.comp continuousOn_fst (fun pt hpt => hpt.1)
        · intro p hp _ _
          rw [hiter_zero, Metric.mem_closedBall, dist_eq_norm]
          exact (hu₀_bd p hp).trans (by dsimp [r]; linarith)
        · intro _ _
          exact hu₀_an
    | succ k ih =>
        obtain ⟨hcont_k, hmem_k, han_k⟩ := ih
        have hg_cont : ContinuousOn (fun ps : E × ℝ => K ps.1 ps.2 (iter k ps.1 ps.2))
            (U ×ˢ Icc (0 : ℝ) 1) :=
          hK_cont.comp (continuousOn_fst.prodMk (continuousOn_snd.prodMk hcont_k))
            (fun ps hps => ⟨hps.1, hps.2, hmem_k ps.1 hps.1 ps.2 hps.2⟩)
        have hg_bd : ∀ p ∈ U, ∀ s ∈ Icc (0 : ℝ) 1, ‖K p s (iter k p s)‖ ≤ r₁ :=
          fun p hp s hs => hK_bd p hp s hs (iter k p s) (hmem_k p hp s hs)
        have hint_cont := continuousOn_param_intervalIntegral_local hU hr₁.le hg_cont hg_bd
        refine ⟨?_, ?_, ?_⟩
        · exact (hu₀_an.continuousOn.comp continuousOn_fst (fun pt hpt => hpt.1)).add hint_cont
        · intro p hp t ht
          rw [hiter_succ, Metric.mem_closedBall, dist_eq_norm]
          have hsub : (u₀ p + ∫ s in (0 : ℝ)..t, K p s (iter k p s)) - c =
              (u₀ p - c) + ∫ s in (0 : ℝ)..t, K p s (iter k p s) := by ring
          rw [hsub]
          have hint_le : ‖∫ s in (0 : ℝ)..t, K p s (iter k p s)‖ ≤ r₁ := by
            have h1 : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖K p s (iter k p s)‖ ≤ r₁ := by
              intro s hs
              rw [Set.uIoc_of_le ht.1] at hs
              exact hg_bd p hp s ⟨hs.1.le, hs.2.trans ht.2⟩
            calc ‖∫ s in (0 : ℝ)..t, K p s (iter k p s)‖
                ≤ r₁ * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const h1
              _ ≤ r₁ * 1 := by
                  rw [sub_zero, abs_of_nonneg ht.1]
                  exact mul_le_mul_of_nonneg_left ht.2 hr₁.le
              _ = r₁ := mul_one _
          calc ‖(u₀ p - c) + ∫ s in (0 : ℝ)..t, K p s (iter k p s)‖
              ≤ ‖u₀ p - c‖ + ‖∫ s in (0 : ℝ)..t, K p s (iter k p s)‖ := norm_add_le _ _
            _ ≤ r₀ + r₁ := add_le_add (hu₀_bd p hp) hint_le
        · intro t ht
          have hg_an_s : ∀ s ∈ Icc (0 : ℝ) t, AnalyticOnNhd ℂ (fun p => K p s (iter k p s)) U := by
            intro s hs p hp
            have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
            exact AnalyticAt.comp (g := fun pz : E × ℂ => K pz.1 s pz.2)
              (f := fun x : E => (x, iter k x s))
              (hK_an s hs1 (p, iter k p s) ⟨hp, hclosed_in_ball (hmem_k p hp s hs1)⟩)
              (analyticAt_id.prod (han_k s hs1 p hp))
          have hg_cont_t : ContinuousOn (fun ps : E × ℝ => K ps.1 ps.2 (iter k ps.1 ps.2))
              (U ×ˢ Icc (0 : ℝ) t) :=
            hg_cont.mono (Set.prod_mono Subset.rfl (Icc_subset_Icc_right ht.2))
          have hint_an := analyticOnNhd_intervalIntegral_local hU ht.1 hg_an_s hg_cont_t
          exact hu₀_an.add hint_an
  have hstep_diff : ∀ (k : ℕ), ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iter (k + 1) p t - iter k p t‖ ≤ r₁ * (L * t) ^ k / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero =>
        intro p hp t ht
        rw [hiter_succ, hiter_zero, add_sub_cancel_left]
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
        have h1 : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖K p s (u₀ p)‖ ≤ r₁ := by
          intro s hs
          rw [Set.uIoc_of_le ht.1] at hs
          exact hK_bd p hp s ⟨hs.1.le, hs.2.trans ht.2⟩ (u₀ p) ((hprops 0).2.1 p hp s ⟨hs.1.le, hs.2.trans ht.2⟩)
        calc ‖∫ s in (0 : ℝ)..t, K p s (u₀ p)‖
            ≤ r₁ * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const h1
          _ ≤ r₁ * 1 := by
              rw [sub_zero, abs_of_nonneg ht.1]
              exact mul_le_mul_of_nonneg_left ht.2 hr₁.le
          _ = r₁ := mul_one _
    | succ k ih =>
        intro p hp t ht
        have hcont1 : ContinuousOn (fun s => K p s (iter (k + 1) p s)) (Icc (0 : ℝ) 1) :=
          hK_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk
            ((hprops (k + 1)).1.comp (continuousOn_const.prodMk continuousOn_id)
              (fun s hs => ⟨hp, hs⟩))))
            (fun s hs => ⟨hp, hs, (hprops (k + 1)).2.1 p hp s hs⟩)
        have hcont0 : ContinuousOn (fun s => K p s (iter k p s)) (Icc (0 : ℝ) 1) :=
          hK_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk
            ((hprops k).1.comp (continuousOn_const.prodMk continuousOn_id)
              (fun s hs => ⟨hp, hs⟩))))
            (fun s hs => ⟨hp, hs, (hprops k).2.1 p hp s hs⟩)
        have hint1 : IntervalIntegrable (fun s => K p s (iter (k + 1) p s))
            MeasureTheory.volume 0 t :=
          (hcont1.mono (Icc_subset_Icc_right ht.2) |>.mono
            (by rw [Set.uIcc_of_le ht.1])).intervalIntegrable
        have hint0 : IntervalIntegrable (fun s => K p s (iter k p s))
            MeasureTheory.volume 0 t :=
          (hcont0.mono (Icc_subset_Icc_right ht.2) |>.mono
            (by rw [Set.uIcc_of_le ht.1])).intervalIntegrable
        have hsub : iter (k + 2) p t - iter (k + 1) p t =
            ∫ s in (0 : ℝ)..t, (K p s (iter (k + 1) p s) - K p s (iter k p s)) := by
          rw [hiter_succ (k + 1), hiter_succ k, add_sub_add_left_eq_sub,
            ← intervalIntegral.integral_sub hint1 hint0]
        rw [hsub]
        let maj : ℝ → ℝ := fun s => L * (r₁ * (L * s) ^ k / (k.factorial : ℝ))
        let antideriv : ℝ → ℝ := fun s =>
          r₁ * L ^ (k + 1) * (s ^ (k + 1) / ((k + 1).factorial : ℝ))
        have hmaj_int : IntervalIntegrable maj MeasureTheory.volume 0 t :=
          (by fun_prop : Continuous maj).intervalIntegrable 0 t
        have hantideriv : ∀ x ∈ Set.uIcc (0 : ℝ) t, HasDerivAt antideriv (maj x) x := by
          intro x _
          have hd_pow : HasDerivAt (fun s : ℝ => s ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
            simpa using hasDerivAt_pow (k + 1) x
          have hd := (hd_pow.div_const (((k + 1).factorial : ℝ))).const_mul (r₁ * L ^ (k + 1))
          refine hd.congr_deriv ?_
          dsimp [maj]
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ, mul_pow]
          have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hne2 : (k.factorial : ℝ) ≠ 0 := by positivity
          field_simp [hne1, hne2]
        have hint_maj : ∫ s in (0 : ℝ)..t, maj s = r₁ * (L * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hantideriv hmaj_int]
          dsimp [antideriv]
          rw [zero_pow (Nat.succ_ne_zero k), zero_div, mul_zero, sub_zero, mul_pow]
          ring
        have hle_ae : ∀ s ∈ Ioc (0 : ℝ) t,
            ‖K p s (iter (k + 1) p s) - K p s (iter k p s)‖ ≤ maj s := by
          intro s hs
          have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
          calc ‖K p s (iter (k + 1) p s) - K p s (iter k p s)‖
              ≤ L * ‖iter (k + 1) p s - iter k p s‖ :=
                hK_lip p hp s hs1 _ ((hprops (k + 1)).2.1 p hp s hs1) _ ((hprops k).2.1 p hp s hs1)
            _ ≤ maj s := mul_le_mul_of_nonneg_left (ih p hp s hs1) hL
        have hnorm_le := intervalIntegral.norm_integral_le_of_norm_le ht.1
          (Filter.Eventually.of_forall fun s => hle_ae s) hmaj_int
        exact hnorm_le.trans_eq hint_maj
  let b_term : ℕ → ℝ := fun k => r₁ * (L ^ k / (k.factorial : ℝ))
  have hb_summable : Summable b_term :=
    (Real.summable_pow_div_factorial L).mul_left r₁
  have hb_nonneg : ∀ k, 0 ≤ b_term k := fun k => by dsimp [b_term]; positivity
  have hstep_unif : ∀ (k : ℕ) (pt : E × ℝ), pt ∈ U ×ˢ Icc (0 : ℝ) 1 →
      ‖iter (k + 1) pt.1 pt.2 - iter k pt.1 pt.2‖ ≤ b_term k := by
    intro k ⟨p, t⟩ ⟨hp, ht⟩
    have hlt_pow : (L * t) ^ k ≤ L ^ k := by
      rw [mul_pow]
      have ht_pow : t ^ k ≤ 1 := pow_le_one₀ ht.1 ht.2
      nlinarith [pow_nonneg hL k]
    calc ‖iter (k + 1) p t - iter k p t‖
        ≤ r₁ * (L * t) ^ k / (k.factorial : ℝ) := hstep_diff k p hp t ht
      _ ≤ r₁ * L ^ k / (k.factorial : ℝ) := by
          gcongr
      _ = b_term k := by dsimp [b_term]; ring
  have hCauchy : UniformCauchySeqOn (fun k (pt : E × ℝ) => iter k pt.1 pt.2)
      Filter.atTop (U ×ˢ Icc (0 : ℝ) 1) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hcauchy_sum : CauchySeq (fun N : ℕ => ∑ k ∈ Finset.range N, b_term k) :=
      hb_summable.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy_sum ε hε
    refine ⟨N, ?_⟩
    intro m hm n hn pt hpt
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]
      exact this n hn m hm (le_of_not_ge hmn)
    have htel : ‖iter n pt.1 pt.2 - iter m pt.1 pt.2‖ ≤ ∑ k ∈ Finset.Ico m n, b_term k := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
      subst hd
      clear hn hmn
      induction d with
      | zero => simp
      | succ d ihd =>
          rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right m d)]
          calc ‖iter (m + d + 1) pt.1 pt.2 - iter m pt.1 pt.2‖
              ≤ ‖iter (m + d) pt.1 pt.2 - iter m pt.1 pt.2‖ +
                  ‖iter (m + d + 1) pt.1 pt.2 - iter (m + d) pt.1 pt.2‖ := by
                have h : iter (m + d + 1) pt.1 pt.2 - iter m pt.1 pt.2 =
                    (iter (m + d) pt.1 pt.2 - iter m pt.1 pt.2) +
                    (iter (m + d + 1) pt.1 pt.2 - iter (m + d) pt.1 pt.2) := by abel
                rw [h]; exact norm_add_le _ _
            _ ≤ (∑ k ∈ Finset.Ico m (m + d), b_term k) + b_term (m + d) :=
                add_le_add ihd (hstep_unif (m + d) pt hpt)
    have hsum_lt : dist (∑ k ∈ Finset.range n, b_term k) (∑ k ∈ Finset.range m, b_term k) < ε :=
      hN n hn m hm
    rw [Real.dist_eq, ← Finset.sum_Ico_eq_sub _ hmn,
      abs_of_nonneg (Finset.sum_nonneg fun k _ => hb_nonneg k)] at hsum_lt
    rw [dist_eq_norm, norm_sub_rev]
    exact lt_of_le_of_lt htel hsum_lt
  choose lim hlim using fun (pt : E × ℝ) (hpt : pt ∈ U ×ˢ Icc (0 : ℝ) 1) =>
    cauchySeq_tendsto_of_complete (hCauchy.cauchySeq hpt)
  let u : E → ℝ → ℂ := fun p t =>
    if hpt : (p, t) ∈ U ×ˢ Icc (0 : ℝ) 1 then lim (p, t) hpt else 0
  have hulim : ∀ pt ∈ U ×ˢ Icc (0 : ℝ) 1,
      Filter.Tendsto (fun k => iter k pt.1 pt.2) Filter.atTop (nhds (u pt.1 pt.2)) := by
    intro ⟨p, t⟩ hpt
    simp only [u, hpt, ↓reduceDIte]
    exact hlim (p, t) hpt
  have hunif_u : TendstoUniformlyOn (fun k (pt : E × ℝ) => iter k pt.1 pt.2)
      (fun pt : E × ℝ => u pt.1 pt.2) Filter.atTop (U ×ˢ Icc (0 : ℝ) 1) :=
    hCauchy.tendstoUniformlyOn_of_tendsto hulim
  have hu_cont : ContinuousOn (fun pt : E × ℝ => u pt.1 pt.2) (U ×ˢ Icc (0 : ℝ) 1) :=
    hunif_u.continuousOn (Filter.Eventually.frequently
      (Filter.Eventually.of_forall fun k => (hprops k).1))
  have hu_mem : ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, u p t ∈ Metric.closedBall c r := by
    intro p hp t ht
    exact Metric.isClosed_closedBall.mem_of_tendsto (hulim (p, t) ⟨hp, ht⟩)
      (Filter.Eventually.of_forall fun k => (hprops k).2.1 p hp t ht)
  have hu_an : ∀ t ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun p => u p t) U := by
    intro t ht
    let n : ℕ := Module.finrank ℂ E
    let e : E ≃L[ℂ] (Fin n → ℂ) := (Module.finBasis ℂ E).equivFunL
    let U' : Set (Fin n → ℂ) := e.symm ⁻¹' U
    have hU' : IsOpen U' := hU.preimage e.symm.continuous
    have hunif_slice : TendstoUniformlyOn (fun k (z : Fin n → ℂ) => iter k (e.symm z) t)
        (fun z : Fin n → ℂ => u (e.symm z) t) Filter.atTop U' := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_u ε hε] with k hk z hz
      exact hk (e.symm z, t) ⟨hz, ht⟩
    have han_slice : AnalyticOnNhd ℂ (fun z : Fin n → ℂ => u (e.symm z) t) U' :=
      Hilbert16.OneRateLayers.analyticOnNhd_of_tendstoUniformlyOn hU'
        (fun k => ((hprops k).2.2 t ht).compContinuousLinearMap (u := e.symm.toContinuousLinearMap))
        hunif_slice
    have ha := han_slice.compContinuousLinearMap (u := e.toContinuousLinearMap)
    have hset : e ⁻¹' U' = U := by ext x; simp [U']
    simpa [Function.comp_def, hset] using ha
  have hu_eq : ∀ p ∈ U, ∀ t ∈ Icc (0 : ℝ) 1,
      u p t = u₀ p + ∫ s in (0 : ℝ)..t, K p s (u p s) := by
    intro p hp t ht
    have h1 : Filter.Tendsto (fun k => iter (k + 1) p t) Filter.atTop (nhds (u p t)) :=
      (hulim (p, t) ⟨hp, ht⟩).comp (Filter.tendsto_add_atTop_nat 1)
    have h2 : Filter.Tendsto (fun k => u₀ p + ∫ s in (0 : ℝ)..t, K p s (iter k p s))
        Filter.atTop (nhds (u₀ p + ∫ s in (0 : ℝ)..t, K p s (u p s))) := by
      refine tendsto_const_nhds.add ?_
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε' : 0 < ε / (L + 1) := div_pos hε (by positivity)
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif_u (ε / (L + 1)) hε'] with k hk
      have hcont_k : ContinuousOn (fun s => K p s (iter k p s)) (Icc (0 : ℝ) 1) :=
        hK_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk
          ((hprops k).1.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hp, hs⟩))))
          (fun s hs => ⟨hp, hs, (hprops k).2.1 p hp s hs⟩)
      have hcont_u : ContinuousOn (fun s => K p s (u p s)) (Icc (0 : ℝ) 1) :=
        hK_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk
          (hu_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hp, hs⟩))))
          (fun s hs => ⟨hp, hs, hu_mem p hp s hs⟩)
      have hint_k : IntervalIntegrable (fun s => K p s (iter k p s)) MeasureTheory.volume 0 t :=
        (hcont_k.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht)).intervalIntegrable
      have hint_u : IntervalIntegrable (fun s => K p s (u p s)) MeasureTheory.volume 0 t :=
        (hcont_u.mono (uIcc_subset_Icc ⟨le_rfl, zero_le_one⟩ ht)).intervalIntegrable
      rw [dist_eq_norm, ← intervalIntegral.integral_sub hint_k hint_u]
      have hsub_bd : ∀ s ∈ Set.uIoc (0 : ℝ) t,
          ‖K p s (iter k p s) - K p s (u p s)‖ ≤ L * (ε / (L + 1)) := by
        intro s hs
        rw [Set.uIoc_of_le ht.1] at hs
        have hs1 : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hclose_s : ‖iter k p s - u p s‖ ≤ ε / (L + 1) := by
          have hd := hk (p, s) ⟨hp, hs1⟩
          rw [dist_comm, dist_eq_norm] at hd
          exact hd.le
        exact (hK_lip p hp s hs1 _ ((hprops k).2.1 p hp s hs1) _ (hu_mem p hp s hs1)).trans
          (mul_le_mul_of_nonneg_left hclose_s hL)
      calc ‖∫ s in (0 : ℝ)..t, (K p s (iter k p s) - K p s (u p s))‖
          ≤ (L * (ε / (L + 1))) * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hsub_bd
        _ ≤ L * (ε / (L + 1)) := by
            rw [sub_zero, abs_of_nonneg ht.1]
            simpa only [mul_one] using mul_le_mul_of_nonneg_left ht.2 (by positivity)
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
        _ = ε := mul_div_cancel₀ ε (by positivity)
    exact tendsto_nhds_unique h1 h2
  refine ⟨u, hu_cont, hu_an, ?_, ?_⟩
  · intro p hp
    rw [hu_eq p hp 0 ⟨le_rfl, zero_le_one⟩, intervalIntegral.integral_same, add_zero]
  · intro p hp t ht
    refine ⟨by simpa [Metric.mem_closedBall, dist_eq_norm] using hu_mem p hp t ht, ?_⟩
    have hcont_u : ContinuousOn (fun s => K p s (u p s)) (Icc (0 : ℝ) 1) :=
      hK_cont.comp (continuousOn_const.prodMk (continuousOn_id.prodMk
        (hu_cont.comp (continuousOn_const.prodMk continuousOn_id) (fun s hs => ⟨hp, hs⟩))))
        (fun s hs => ⟨hp, hs, hu_mem p hp s hs⟩)
    have hftc := (hasDerivWithinAt_integral_of_continuousOn_Icc_local hcont_u ht).const_add (u₀ p)
    exact hftc.congr (fun τ hτ => hu_eq p hp τ hτ) (hu_eq p hp t ht)

private lemma commonRadii_inside_transformation_local {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    (P : AdditiveBCommonPrimitives A) :
    64 * P.profileRadius < T.profileRadius ∧
    64 * P.ordinaryRadius < T.parameterRadius ∧
    64 * P.ordinaryRadius < T.stateRadius ∧
    2 * A.formal.fastRadius < T.fastRadius := by
  have hp1 := P.profile_inside
  have hp2 := A.formal.profileRoom
  have ho1 := P.ordinary_inside
  have ho2 := (lt_min_iff.mp A.formal.ordinaryRoom).1
  have ho3 := (lt_min_iff.mp A.formal.ordinaryRoom).2
  exact ⟨by linarith, by linarith, by linarith, A.formal.fastRoom⟩

private lemma innerClock_mem_innerRoom_local (G : AdditiveLateralGeometry) (upper : Bool)
    {θ₀ α₀ R : ℝ} {q : ℂ} (hθG : G.threshold < θ₀) (hθ3 : 3 ≤ θ₀)
    (hα_tilt : α₀ ≤ G.tilt / 64) (hα_small : α₀ ≤ 1 / 512)
    (hq : q ∈ additiveInnerRoom θ₀ α₀ upper) (hqR : ‖q‖ < 4 * R) :
    G.threshold < ‖q‖ ∧ 4 * ‖q‖ < 16 * R ∧ q ∈ G.innerRoom upper ‖q‖ (16 * R) ∧
      G.logarithm upper ‖q‖ (16 * R) q = Complex.log q := by
  rcases hq with ⟨hq_re_θ, hq_side⟩
  have hq_re_pos : 0 < q.re := by linarith
  have hq_re_le : q.re ≤ ‖q‖ := Complex.re_le_norm q
  have hq_norm_3 : 3 < ‖q‖ := by linarith
  have hq_thresh : G.threshold < ‖q‖ := by linarith
  have h4qR : 4 * ‖q‖ < 16 * R := by linarith
  have h16R_pos : 0 < 16 * R := by linarith
  let u : ℝ := if upper then q.im else -q.im
  have hu_side : -(α₀ * q.re) < u := hq_side
  have hnorm_le_sum : ‖q‖ ≤ q.re + |u| := by
    have hsq : ‖q‖ ^ 2 ≤ (q.re + |u|) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have him_sq : q.im * q.im = |u| ^ 2 := by
        cases upper <;> simp [u, sq_abs] <;> ring
      have hpos_prod : 0 ≤ 2 * q.re * |u| := by positivity
      linarith
    exact (sq_le_sq₀ (norm_nonneg q) (by positivity)).mp hsq
  have hobs : G.obstacle * ‖q‖ - G.tilt * |q.re| < (if upper then q.im else -q.im) := by
    rw [abs_of_pos hq_re_pos]
    change G.obstacle * ‖q‖ - G.tilt * q.re < u
    have hobs_lt : G.obstacle * ‖q‖ < (G.tilt / 4) * ‖q‖ :=
      mul_lt_mul_of_pos_right G.obstacle_small (by positivity)
    have ht_pos : 0 < G.tilt := G.tilt_positive
    have ht_sm : G.tilt < 1 / 8 := G.tilt_small
    by_cases hu0 : 0 ≤ u
    · have hnorm_u : ‖q‖ ≤ q.re + u := by rwa [abs_of_nonneg hu0] at hnorm_le_sum
      nlinarith
    · replace hu0 : u < 0 := lt_of_not_ge hu0
      have habs_u : |u| = -u := abs_of_neg hu0
      have hu_bound : -u < (1 / 512) * q.re := by nlinarith
      have hq_lt_2re : ‖q‖ < 2 * q.re := by linarith
      nlinarith
  have hpoly : q ∈ additivePolygon G.factor G.slope G.obstacle G.tilt ‖q‖ (16 * R) upper :=
    Hilbert16.AdditiveA.mem_additivePolygon_of_obstacle G.factor_large G.slope_large
      h16R_pos (by linarith) hobs
  have hinner : q ∈ G.innerRoom upper ‖q‖ (16 * R) :=
    ⟨hpoly, by linarith, by linarith⟩
  have hlog : G.logarithm upper ‖q‖ (16 * R) q = Complex.log q :=
    Hilbert16.AdditiveA.lateral_logarithm_eq_log G upper hq_thresh h4qR hpoly (Or.inl hq_re_pos)
  exact ⟨hq_thresh, h4qR, hinner, hlog⟩

private lemma passageLateralPoint_mem_parameterDomain_local {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    (P : AdditiveBCommonPrimitives A) {c' θ : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool)
    {q Q w u : ℂ} {R : ℝ} {y : AdditiveBBoundedPoint S}
    (hq : q ∈ additiveInnerRoom (additiveBChargeTheta0 Pc) (additiveBChargeAngle0 Pc) upper)
    (hqR : ‖q‖ < 4 * R) (hQ_pos : 0 < ‖Q‖) (hR_up : R ≤ 8 * ‖Q‖)
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hw : w ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt ‖q‖ (16 * R) upper)
    (hu : ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius) :
    passageLateralPoint S q Q w y u ∈
      additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
        upper ‖q‖ (16 * R) := by
  obtain ⟨hprof64, hpar64, _, _⟩ := commonRadii_inside_transformation_local P
  have hθG : T.geometry.threshold < additiveBChargeTheta0 Pc :=
    lt_of_le_of_lt (le_max_right 1 T.geometry.threshold)
      (lt_of_lt_of_le Pc.threshold_large (threshold_le_additiveBChargeTheta0 Pc))
  have hα_tilt : additiveBChargeAngle0 Pc ≤ T.geometry.tilt / 64 := by
    have h2 := two_mul_additiveBChargeAngle0_le_tilt Pc
    have hpos := additiveBChargeAngle0_pos Pc
    linarith
  have hα_sm : additiveBChargeAngle0 Pc ≤ 1 / 512 := by
    have h2 := two_mul_additiveBChargeAngle0_le_inv512 Pc
    have hpos := additiveBChargeAngle0_pos Pc
    linarith
  obtain ⟨_, h4qR, hq_inner, _⟩ :=
    innerClock_mem_innerRoom_local T.geometry upper hθG (three_le_additiveBChargeTheta0 Pc)
      hα_tilt hα_sm hq hqR
  have h16R_pos : 0 < 16 * R := by linarith [norm_nonneg q]
  have hc'_small : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeRoomFraction_le_inv4096 _)
  have hc'_anchor : c' * roomSlowAnchorFactor (additiveBRoomData S) ≤ 1 / 2048 := by
    obtain ⟨h1, h2, h3, h4⟩ := roomFactors_pos (additiveBRoomData S)
    have hbr : 1 ≤ 1 + max 0 (additiveBRoomData S).boundRatio := by
      linarith [le_max_left (0 : ℝ) (additiveBRoomData S).boundRatio]
    have hden_pos : 0 < 2048 * (roomSlowPathFactor (additiveBRoomData S) +
        roomSlowAnchorFactor (additiveBRoomData S) + roomOuterRightFactor (additiveBRoomData S) +
        roomFastPathFactor (additiveBRoomData S)) *
        (1 + max 0 (additiveBRoomData S).boundRatio) := by nlinarith
    have hc_le : c' ≤ 1 / (2048 * (roomSlowPathFactor (additiveBRoomData S) +
        roomSlowAnchorFactor (additiveBRoomData S) + roomOuterRightFactor (additiveBRoomData S) +
        roomFastPathFactor (additiveBRoomData S)) *
        (1 + max 0 (additiveBRoomData S).boundRatio)) :=
      hcc.trans (min_le_right _ _)
    rw [le_div_iff₀ hden_pos] at hc_le
    nlinarith
  rcases hy with ⟨hy_δ, hy_χ, _, _, _, hy_η⟩
  have hm_le_prof : min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt ≤
      P.profileRadius := (min_le_left _ _).trans (min_le_left _ _)
  have hy_δ_prof : ‖y.1‖ < 7 / 4 * c' * P.profileRadius :=
    lt_of_lt_of_le (by simpa [mul_assoc] using hy_δ) (by nlinarith)
  have hy_χ_prof : ‖y.2.1‖ < 7 / 4 * c' * P.profileRadius :=
    lt_of_lt_of_le (by simpa [mul_assoc] using hy_χ) (by nlinarith)
  refine ⟨hq_inner, Or.inl (Or.inl hw), ⟨?_, ?_⟩, hu⟩
  · rw [pi_norm_lt_iff T.profileRadius_positive]
    intro i
    have hslot_left : (passageLateralPoint S q Q w y u).1.2.2 (Fin.castAdd S.ordinaryDimension i) =
        Fin.append
          (fun j : Fin S.slow.count =>
            if 0 < S.slow.exponent j then
              y.2.1 j * Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)
            else y.2.1 j)
          (fun _ : Fin 1 => y.1) i := by
      simp [passageLateralPoint, Fin.append_left]
    rw [hslot_left]
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · have hw_eq : additiveSlowWeight S.slow (Fin.castAdd 1 j) = S.slow.exponent j := by
        simp [additiveSlowWeight, Fin.append_left]
      simp only [Fin.append_left, hw_eq]
      by_cases hpos : 0 < S.slow.exponent j
      · simp only [hpos, ↓reduceIte]
        let rj : ℝ := ((S.slow.exponent j : ℚ) : ℝ)
        have hrj_pos : 0 < rj := Rat.cast_pos.mpr hpos
        have hexp_norm : ‖Complex.exp (-((S.slow.exponent j : ℚ) : ℂ) * Complex.log Q)‖ =
            Real.exp (-rj * Real.log ‖Q‖) := by
          rw [Complex.norm_exp]
          congr 1
          have hQ_ne : Q ≠ 0 := norm_pos_iff.mp hQ_pos
          simp [rj, Complex.mul_re, Complex.log_re]
        have hrpow_norm : ‖(Real.rpow (16 * R) rj : ℂ)‖ = Real.exp (Real.log (16 * R) * rj) := by
          change ‖(((16 * R : ℝ) ^ rj : ℝ) : ℂ)‖ = Real.exp (Real.log (16 * R) * rj)
          rw [Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.rpow_nonneg h16R_pos.le rj),
            Real.rpow_def_of_pos h16R_pos rj]
        have hprod_exp : Real.exp (-rj * Real.log ‖Q‖) * Real.exp (Real.log (16 * R) * rj) ≤
            Real.rpow 128 |rj| := by
          change Real.exp (-rj * Real.log ‖Q‖) * Real.exp (Real.log (16 * R) * rj) ≤ (128 : ℝ) ^ |rj|
          rw [← Real.exp_add, abs_of_pos hrj_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 128) rj]
          apply Real.exp_le_exp.mpr
          have hsub : -rj * Real.log ‖Q‖ + Real.log (16 * R) * rj =
              rj * Real.log (16 * R / ‖Q‖) := by
            rw [Real.log_div h16R_pos.ne' hQ_pos.ne']
            ring
          rw [hsub]
          have hdiv_le : 16 * R / ‖Q‖ ≤ 128 := (div_le_iff₀ hQ_pos).mpr (by linarith)
          have hlog_le : Real.log (16 * R / ‖Q‖) ≤ Real.log 128 :=
            Real.log_le_log (div_pos h16R_pos hQ_pos) hdiv_le
          exact (mul_le_mul_of_nonneg_left hlog_le hrj_pos.le).trans_eq (mul_comm _ _)
        have hfac_le : Real.rpow 128 |rj| ≤ roomSlowAnchorFactor (additiveBRoomData S) := by
          unfold roomSlowAnchorFactor additiveBRoomData
          dsimp only
          have hmem : Real.rpow 128 |rj| ≤
              ∑ l : Fin S.slow.count, Real.rpow 128 |((S.slow.exponent l : ℚ) : ℝ)| :=
            Finset.single_le_sum
              (f := fun l : Fin S.slow.count => Real.rpow 128 |((S.slow.exponent l : ℚ) : ℝ)|)
              (fun _ _ => Real.rpow_nonneg (by norm_num) _) (Finset.mem_univ j)
          linarith
        have hj_norm : ‖y.2.1 j‖ ≤ 7 / 4 * c' * P.profileRadius :=
          (norm_le_pi_norm y.2.1 j).trans hy_χ_prof.le
        rw [norm_mul, norm_mul, hexp_norm]
        change ‖y.2.1 j‖ * Real.exp (-rj * Real.log ‖Q‖) * ‖(Real.rpow (16 * R) rj : ℂ)‖ < _
        rw [hrpow_norm, mul_assoc]
        calc ‖y.2.1 j‖ * (Real.exp (-rj * Real.log ‖Q‖) * Real.exp (Real.log (16 * R) * rj))
            ≤ (7 / 4 * c' * P.profileRadius) * roomSlowAnchorFactor (additiveBRoomData S) :=
              mul_le_mul hj_norm (hprod_exp.trans hfac_le)
                (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
                (mul_nonneg (mul_nonneg (by norm_num) hc'.le) P.profileRadius_positive.le)
          _ = 7 / 4 * P.profileRadius * (c' * roomSlowAnchorFactor (additiveBRoomData S)) := by ring
          _ ≤ 7 / 4 * P.profileRadius * (1 / 2048) :=
              mul_le_mul_of_nonneg_left hc'_anchor (mul_nonneg (by norm_num) P.profileRadius_positive.le)
          _ < T.profileRadius := by linarith [P.profileRadius_positive]
      · simp only [hpos, ↓reduceIte, mul_one]
        exact (norm_le_pi_norm y.2.1 j).trans_lt
          (hy_χ_prof.trans (by nlinarith [P.profileRadius_positive]))
    · have hw_eq : additiveSlowWeight S.slow (Fin.natAdd S.slow.count k) = -1 := by
        simp [additiveSlowWeight, Fin.append_right]
      have hnot_pos : ¬ (0 : ℚ) < -1 := by norm_num
      simp only [Fin.append_right, hw_eq, hnot_pos, ↓reduceIte, mul_one]
      exact hy_δ_prof.trans (by nlinarith [P.profileRadius_positive])
  · have hslot_right : (fun i : Fin S.ordinaryDimension =>
        (passageLateralPoint S q Q w y u).1.2.2 (Fin.natAdd (S.slow.count + 1) i)) =
        y.2.2.2.2.2 := by
      funext i; simp [passageLateralPoint, Fin.append_right]
    rw [hslot_right]
    exact hy_η.trans (by nlinarith [P.ordinaryRadius_positive])

private lemma norm_exp_rat_mul_log_sub_le_local {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
    {B : ℝ} (hB1 : 1 ≤ B) (h12 : ‖z₁‖ ≤ B * ‖z₂‖) (h21 : ‖z₂‖ ≤ B * ‖z₁‖) (r : ℚ) :
    ‖Complex.exp (((r : ℚ) : ℂ) * (Complex.log z₁ - Complex.log z₂))‖ ≤
      B ^ (Nat.ceil |(r : ℝ)|) := by
  have hz₁_pos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
  have hz₂_pos : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  rw [Complex.norm_exp]
  have hre : (((r : ℚ) : ℂ) * (Complex.log z₁ - Complex.log z₂)).re =
      (r : ℝ) * (Real.log ‖z₁‖ - Real.log ‖z₂‖) := by
    simp [Complex.mul_re, Complex.sub_re, Complex.log_re]
  rw [hre]
  have hlog1 : Real.log ‖z₁‖ - Real.log ‖z₂‖ ≤ Real.log B := by
    have h := Real.log_le_log hz₁_pos h12
    rw [Real.log_mul hB_pos.ne' hz₂_pos.ne'] at h
    linarith
  have hlog2 : Real.log ‖z₂‖ - Real.log ‖z₁‖ ≤ Real.log B := by
    have h := Real.log_le_log hz₂_pos h21
    rw [Real.log_mul hB_pos.ne' hz₁_pos.ne'] at h
    linarith
  have habs_log : |Real.log ‖z₁‖ - Real.log ‖z₂‖| ≤ Real.log B :=
    abs_le.mpr ⟨by linarith, hlog1⟩
  have hlogB_nonneg : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hprod_le : (r : ℝ) * (Real.log ‖z₁‖ - Real.log ‖z₂‖) ≤
      Real.log (B ^ (Nat.ceil |(r : ℝ)|)) := by
    calc (r : ℝ) * (Real.log ‖z₁‖ - Real.log ‖z₂‖)
        ≤ |(r : ℝ) * (Real.log ‖z₁‖ - Real.log ‖z₂‖)| := le_abs_self _
      _ = |(r : ℝ)| * |Real.log ‖z₁‖ - Real.log ‖z₂‖| := abs_mul _ _
      _ ≤ (Nat.ceil |(r : ℝ)| : ℝ) * Real.log B :=
          mul_le_mul (Nat.le_ceil |(r : ℝ)|) habs_log (abs_nonneg _) (by positivity)
      _ = Real.log (B ^ (Nat.ceil |(r : ℝ)|)) := (Real.log_pow B _).symm
  exact (Real.exp_le_exp.mpr hprod_le).trans_eq (Real.exp_log (pow_pos hB_pos _))

private lemma fastMonomial_zero_local {k : ℕ} (n : Fin k → ℕ) :
    fastMonomial (0 : ComplexSpace k) n = if n = 0 then 1 else 0 := by
  unfold fastMonomial
  by_cases hn : n = 0
  · subst hn
    simp
  · simp only [hn, ↓reduceIte]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)

private lemma fastMonomial_norm_le_local {k : ℕ} (z : ComplexSpace k) (m : Fin k → ℕ) :
    ‖fastMonomial z m‖ ≤ ‖z‖ ^ (∑ i, m i) := by
  unfold fastMonomial
  rw [norm_prod]
  suffices h : ∀ s : Finset (Fin k), (∏ i ∈ s, ‖z i ^ m i‖) ≤ ‖z‖ ^ (∑ i ∈ s, m i) from
    h Finset.univ
  intro s
  refine Finset.induction_on s (by simp) fun a s ha ih => ?_
  rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add, norm_pow]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm z a) (m a)) ih
    (Finset.prod_nonneg fun i _ => norm_nonneg _) (pow_nonneg (norm_nonneg z) _)

private lemma mixedTransform_zero_right_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    {E : ComplexSpace S.left.count} (_hE : ‖E‖ < T.fastRadius) :
    mixedTransform T K upper q R x E 0 = 0 := by
  have h0_lt : ‖(0 : ComplexSpace S.right.count)‖ < T.fastRadius := by
    simpa using T.fastRadius_positive
  have hleft_zero : ∀ m : Fin S.left.count → ℕ,
      T.leftTail true m upper q R x 0 = T.transformCoefficient upper q R (Fin.append m 0) x := by
    intro m
    have hs := T.left_tail_sum true m upper q R x 0 hq hR hx h0_lt
    change HasSum
      (fun n : Fin S.right.count → ℕ =>
        T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial 0 n)
      (T.leftTail true m upper q R x 0) at hs
    have hcongr : (fun n : Fin S.right.count → ℕ =>
        T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial 0 n) =
        fun n => if n = 0 then T.transformCoefficient upper q R (Fin.append m 0) x else 0 := by
      funext n
      rw [fastMonomial_zero_local]
      split_ifs with hn
      · subst hn; simp
      · simp
    rw [hcongr] at hs
    exact hs.unique (hasSum_ite_eq 0 _)
  have h0_memR : (0 : Fin S.right.count → ℕ) ∈ boundedRightIndices S K := by
    rw [mem_boundedRightIndices_iff, (additiveRightSideCharge_eq_zero_iff S 0).mpr rfl]
    exact Nat.zero_le K
  have hsum2 : ∑ n ∈ boundedRightIndices S K,
      T.rightTail true n upper q R x E * fastMonomial (0 : ComplexSpace S.right.count) n =
      pureLeftTransform T upper q R x E := by
    have hcongr : ∀ n ∈ boundedRightIndices S K,
        T.rightTail true n upper q R x E * fastMonomial (0 : ComplexSpace S.right.count) n =
        if n = 0 then T.rightTail true 0 upper q R x E else 0 := by
      intro n _
      rw [fastMonomial_zero_local]
      split_ifs with hn
      · subst hn; simp
      · simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' _ _ _]
    simp [h0_memR, pureLeftTransform]
  have hsum3 : ∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
      T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m *
        fastMonomial (0 : ComplexSpace S.right.count) n =
      ∑ m ∈ boundedLeftIndices S K,
        T.transformCoefficient upper q R (Fin.append m 0) x * fastMonomial E m := by
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcongr : ∀ n ∈ boundedRightIndices S K,
        T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m *
          fastMonomial (0 : ComplexSpace S.right.count) n =
        if n = 0 then T.transformCoefficient upper q R (Fin.append m 0) x * fastMonomial E m
        else 0 := by
      intro n _
      rw [fastMonomial_zero_local]
      split_ifs with hn
      · subst hn; simp
      · simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' _ _ _]
    simp [h0_memR]
  have hpureR : pureRightTransform T upper q R x 0 = 0 := by
    unfold pureRightTransform
    rw [hleft_zero 0]
    apply T.transform_balanced
    unfold additiveImbalance
    rw [additiveRightCharge_append, additiveLeftCharge_append,
      (additiveRightSideCharge_eq_zero_iff S 0).mpr rfl,
      (additiveLeftSideCharge_eq_zero_iff S 0).mpr rfl]
    simp
  unfold mixedTransform truncatedTransform
  simp_rw [hleft_zero]
  rw [hsum2, hsum3, hpureR]
  ring

private lemma mixedTransform_zero_left_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    {H : ComplexSpace S.right.count} (_hH : ‖H‖ < T.fastRadius) :
    mixedTransform T K upper q R x 0 H = 0 := by
  have h0_lt : ‖(0 : ComplexSpace S.left.count)‖ < T.fastRadius := by
    simpa using T.fastRadius_positive
  have hright_zero : ∀ n : Fin S.right.count → ℕ,
      T.rightTail true n upper q R x 0 = T.transformCoefficient upper q R (Fin.append 0 n) x := by
    intro n
    have hs := T.right_tail_sum true n upper q R x 0 hq hR hx h0_lt
    change HasSum
      (fun m : Fin S.left.count → ℕ =>
        T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial 0 m)
      (T.rightTail true n upper q R x 0) at hs
    have hcongr : (fun m : Fin S.left.count → ℕ =>
        T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial 0 m) =
        fun m => if m = 0 then T.transformCoefficient upper q R (Fin.append 0 n) x else 0 := by
      funext m
      rw [fastMonomial_zero_local]
      split_ifs with hm
      · subst hm; simp
      · simp
    rw [hcongr] at hs
    exact hs.unique (hasSum_ite_eq 0 _)
  have h0_memL : (0 : Fin S.left.count → ℕ) ∈ boundedLeftIndices S K := by
    rw [mem_boundedLeftIndices_iff, (additiveLeftSideCharge_eq_zero_iff S 0).mpr rfl]
    exact Nat.zero_le K
  have hsum1 : ∑ m ∈ boundedLeftIndices S K,
      T.leftTail true m upper q R x H * fastMonomial (0 : ComplexSpace S.left.count) m =
      pureRightTransform T upper q R x H := by
    have hcongr : ∀ m ∈ boundedLeftIndices S K,
        T.leftTail true m upper q R x H * fastMonomial (0 : ComplexSpace S.left.count) m =
        if m = 0 then T.leftTail true 0 upper q R x H else 0 := by
      intro m _
      rw [fastMonomial_zero_local]
      split_ifs with hm
      · subst hm; simp
      · simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' _ _ _]
    simp [h0_memL, pureRightTransform]
  have hsum3 : ∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
      T.transformCoefficient upper q R (Fin.append m n) x *
        fastMonomial (0 : ComplexSpace S.left.count) m * fastMonomial H n =
      ∑ n ∈ boundedRightIndices S K,
        T.transformCoefficient upper q R (Fin.append 0 n) x * fastMonomial H n := by
    have hcongr : ∀ m ∈ boundedLeftIndices S K,
        (∑ n ∈ boundedRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m n) x *
            fastMonomial (0 : ComplexSpace S.left.count) m * fastMonomial H n) =
        if m = 0 then ∑ n ∈ boundedRightIndices S K,
          T.transformCoefficient upper q R (Fin.append 0 n) x * fastMonomial H n
        else 0 := by
      intro m _
      rw [fastMonomial_zero_local]
      split_ifs with hm
      · subst hm; simp
      · simp
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq' _ _ _]
    simp [h0_memL]
  have hpureL : pureLeftTransform T upper q R x 0 = 0 := by
    unfold pureLeftTransform
    rw [hright_zero 0]
    apply T.transform_balanced
    unfold additiveImbalance
    rw [additiveRightCharge_append, additiveLeftCharge_append,
      (additiveRightSideCharge_eq_zero_iff S 0).mpr rfl,
      (additiveLeftSideCharge_eq_zero_iff S 0).mpr rfl]
    simp
  unfold mixedTransform truncatedTransform
  simp_rw [hright_zero]
  rw [hsum1, hsum3, hpureL]
  ring

private def mixedMajorantConst {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  T.stateRadius +
    (∑ m ∈ boundedLeftIndices S K,
      (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i)) +
    (∑ n ∈ boundedRightIndices S K,
      (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i)) +
    (∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i))

private lemma mixedMajorantConst_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < mixedMajorantConst T K := by
  unfold mixedMajorantConst
  have h1 : 0 ≤ ∑ m ∈ boundedLeftIndices S K,
      (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i) :=
    Finset.sum_nonneg fun m _ => mul_nonneg
      (tsum_nonneg fun n => mul_nonneg (pow_nonneg T.fastRadius_positive.le _)
        (T.majorant_nonnegative m n))
      (pow_nonneg T.fastRadius_positive.le _)
  have h2 : 0 ≤ ∑ n ∈ boundedRightIndices S K,
      (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i) :=
    Finset.sum_nonneg fun n _ => mul_nonneg
      (tsum_nonneg fun m => mul_nonneg (pow_nonneg T.fastRadius_positive.le _)
        (T.majorant_nonnegative m n))
      (pow_nonneg T.fastRadius_positive.le _)
  have h3 : 0 ≤ ∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (T.majorant_nonnegative m n) (pow_nonneg T.fastRadius_positive.le _))
        (pow_nonneg T.fastRadius_positive.le _)
  linarith [T.stateRadius_positive]

private lemma mixedTransform_norm_le_const_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R)
    {E : ComplexSpace S.left.count} (hE : ‖E‖ < T.fastRadius)
    {H : ComplexSpace S.right.count} (hH : ‖H‖ < T.fastRadius) :
    ‖mixedTransform T K upper q R x E H‖ ≤ mixedMajorantConst T K := by
  have hleft_bd : ∀ m : Fin S.left.count → ℕ,
      ‖T.leftTail true m upper q R x H‖ ≤
        ∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n := by
    intro m
    have hs := T.left_tail_sum true m upper q R x H hq hR hx hH
    rw [← hs.tsum_eq]
    have hterm : ∀ n : Fin S.right.count → ℕ,
        ‖T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial H n‖ ≤
          T.fastRadius ^ (∑ i, n i) * T.majorant m n := by
      intro n
      have hmaj : ‖T.transformCoefficient upper q R (Fin.append m n) x‖ ≤ T.majorant m n := by
        linarith [T.majorizes upper q R m n x hq hR hx,
          norm_nonneg (T.driftCoefficient upper q R (Fin.append m n) x)]
      have hmon : ‖fastMonomial H n‖ ≤ T.fastRadius ^ (∑ i, n i) :=
        (fastMonomial_norm_le_local H n).trans
          (pow_le_pow_left₀ (norm_nonneg H) hH.le _)
      rw [norm_mul, mul_comm (T.fastRadius ^ _)]
      exact mul_le_mul hmaj hmon (norm_nonneg _) (T.majorant_nonnegative m n)
    exact (norm_tsum_le_tsum_norm hs.summable.norm).trans
      (Summable.tsum_le_tsum hterm hs.summable.norm (T.rows_summable m))
  have hright_bd : ∀ n : Fin S.right.count → ℕ,
      ‖T.rightTail true n upper q R x E‖ ≤
        ∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n := by
    intro n
    have hs := T.right_tail_sum true n upper q R x E hq hR hx hE
    rw [← hs.tsum_eq]
    have hterm : ∀ m : Fin S.left.count → ℕ,
        ‖T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m‖ ≤
          T.fastRadius ^ (∑ i, m i) * T.majorant m n := by
      intro m
      have hmaj : ‖T.transformCoefficient upper q R (Fin.append m n) x‖ ≤ T.majorant m n := by
        linarith [T.majorizes upper q R m n x hq hR hx,
          norm_nonneg (T.driftCoefficient upper q R (Fin.append m n) x)]
      have hmon : ‖fastMonomial E m‖ ≤ T.fastRadius ^ (∑ i, m i) :=
        (fastMonomial_norm_le_local E m).trans
          (pow_le_pow_left₀ (norm_nonneg E) hE.le _)
      rw [norm_mul, mul_comm (T.fastRadius ^ _)]
      exact mul_le_mul hmaj hmon (norm_nonneg _) (T.majorant_nonnegative m n)
    exact (norm_tsum_le_tsum_norm hs.summable.norm).trans
      (Summable.tsum_le_tsum hterm hs.summable.norm (T.columns_summable n))
  have hpure := (pure_transforms_small T upper hq hR hx hE hH).2.2.1
  have htrunc_bd : ‖truncatedTransform T K upper q R x E H‖ ≤
      (∑ m ∈ boundedLeftIndices S K,
        (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i)) +
      (∑ n ∈ boundedRightIndices S K,
        (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i)) +
      (∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
        T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i)) := by
    unfold truncatedTransform
    have hs1 : ‖∑ m ∈ boundedLeftIndices S K, T.leftTail true m upper q R x H * fastMonomial E m‖ ≤
        ∑ m ∈ boundedLeftIndices S K,
          (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hleft_bd m)
        ((fastMonomial_norm_le_local E m).trans (pow_le_pow_left₀ (norm_nonneg E) hE.le _))
        (norm_nonneg _) (tsum_nonneg fun n => mul_nonneg (pow_nonneg T.fastRadius_positive.le _)
          (T.majorant_nonnegative m n))
    have hs2 : ‖∑ n ∈ boundedRightIndices S K, T.rightTail true n upper q R x E * fastMonomial H n‖ ≤
        ∑ n ∈ boundedRightIndices S K,
          (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hright_bd n)
        ((fastMonomial_norm_le_local H n).trans (pow_le_pow_left₀ (norm_nonneg H) hH.le _))
        (norm_nonneg _) (tsum_nonneg fun m => mul_nonneg (pow_nonneg T.fastRadius_positive.le _)
          (T.majorant_nonnegative m n))
    have hs3 : ‖∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m * fastMonomial H n‖ ≤
        ∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
          T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_))
      rw [norm_mul, norm_mul]
      have hmaj : ‖T.transformCoefficient upper q R (Fin.append m n) x‖ ≤ T.majorant m n := by
        linarith [T.majorizes upper q R m n x hq hR hx,
          norm_nonneg (T.driftCoefficient upper q R (Fin.append m n) x)]
      exact mul_le_mul
        (mul_le_mul hmaj ((fastMonomial_norm_le_local E m).trans
          (pow_le_pow_left₀ (norm_nonneg E) hE.le _)) (norm_nonneg _) (T.majorant_nonnegative m n))
        ((fastMonomial_norm_le_local H n).trans (pow_le_pow_left₀ (norm_nonneg H) hH.le _))
        (norm_nonneg _) (mul_nonneg (T.majorant_nonnegative m n) (pow_nonneg T.fastRadius_positive.le _))
    calc ‖(∑ m ∈ boundedLeftIndices S K, T.leftTail true m upper q R x H * fastMonomial E m) +
            (∑ n ∈ boundedRightIndices S K, T.rightTail true n upper q R x E * fastMonomial H n) -
            ∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
              T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m * fastMonomial H n‖
        ≤ ‖(∑ m ∈ boundedLeftIndices S K, T.leftTail true m upper q R x H * fastMonomial E m) +
            (∑ n ∈ boundedRightIndices S K, T.rightTail true n upper q R x E * fastMonomial H n)‖ +
          ‖∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
            T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m * fastMonomial H n‖ :=
          norm_sub_le _ _
      _ ≤ _ := add_le_add ((norm_add_le _ _).trans (add_le_add hs1 hs2)) hs3
  have hrew : mixedTransform T K upper q R x E H =
      truncatedTransform T K upper q R x E H -
        (pureLeftTransform T upper q R x E + pureRightTransform T upper q R x H) := by
    unfold mixedTransform; ring
  rw [hrew]
  unfold mixedMajorantConst
  calc ‖truncatedTransform T K upper q R x E H -
          (pureLeftTransform T upper q R x E + pureRightTransform T upper q R x H)‖
      ≤ ‖truncatedTransform T K upper q R x E H‖ +
          ‖pureLeftTransform T upper q R x E + pureRightTransform T upper q R x H‖ :=
        norm_sub_le _ _
    _ ≤ _ := by linarith [T.stateRadius_positive]

private lemma mixedTransform_lipschitz_at_zero_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R) :
    (∀ {E : ComplexSpace S.left.count} {H : ComplexSpace S.right.count},
      ‖E‖ < T.fastRadius → ‖H‖ ≤ T.fastRadius / 4 →
      ‖mixedTransform T K upper q R x E H‖ ≤
        (4 * mixedMajorantConst T K / T.fastRadius) * ‖H‖) ∧
    (∀ {E : ComplexSpace S.left.count} {H : ComplexSpace S.right.count},
      ‖E‖ ≤ T.fastRadius / 4 → ‖H‖ < T.fastRadius →
      ‖mixedTransform T K upper q R x E H‖ ≤
        (4 * mixedMajorantConst T K / T.fastRadius) * ‖E‖) := by
  have hr_pos : 0 < T.fastRadius := T.fastRadius_positive
  refine ⟨?_, ?_⟩
  · intro E H hE hH
    by_cases hH0 : ‖H‖ = 0
    · rw [norm_eq_zero.mp hH0, mixedTransform_zero_right_local T K upper hq hR hx hE]
      simp
    · have hH_pos : 0 < ‖H‖ := lt_of_le_of_ne (norm_nonneg H) (Ne.symm hH0)
      let dir : ComplexSpace S.right.count := ((‖H‖ : ℂ)⁻¹) • H
      have hdir_norm : ‖dir‖ = 1 := by
        dsimp [dir]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH_pos,
          inv_mul_cancel₀ hH_pos.ne']
      let g : ℂ → ℂ := fun z => mixedTransform T K upper q R x E (z • dir)
      have hg_an : ∀ z ∈ Metric.ball (0 : ℂ) T.fastRadius, AnalyticAt ℂ g z := by
        intro z hz
        have hz_norm : ‖z • dir‖ < T.fastRadius := by
          rw [norm_smul, hdir_norm, mul_one]
          simpa [Metric.mem_ball] using hz
        let ray : ℂ →L[ℂ] ComplexSpace S.right.count :=
          ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) dir
        have hmap : AnalyticAt ℂ
            (fun w : ℂ => (x, E, ray w)) z :=
          analyticAt_const.prod (analyticAt_const.prod (ray.analyticAt z))
        exact AnalyticAt.comp
          (g := fun y : AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count =>
            mixedTransform T K upper q R y.1 y.2.1 y.2.2)
          (f := fun w : ℂ => (x, E, ray w))
          (mixedTransform_analytic T K upper hq hR (x, E, z • dir) ⟨hx, hE, hz_norm⟩) hmap
      have hg0 : g 0 = 0 := by
        dsimp [g]
        rw [zero_smul]
        exact mixedTransform_zero_right_local T K upper hq hR hx hE
      have hgH : g (‖H‖ : ℂ) = mixedTransform T K upper q R x E H := by
        have hsmul : (‖H‖ : ℂ) • dir = H := by
          ext j
          simp only [dir, Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hH_pos.ne'), one_mul]
        dsimp only [g]
        rw [hsmul]
      have hderiv_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) (T.fastRadius / 4),
          ‖deriv g w‖ ≤ 4 * mixedMajorantConst T K / T.fastRadius := by
        intro w hw
        have hw_le : ‖w‖ ≤ T.fastRadius / 4 := by simpa [Metric.mem_closedBall] using hw
        let δ : ℝ := T.fastRadius / 4
        have hδ : 0 < δ := by dsimp [δ]; positivity
        have hsub : closure (Metric.ball w δ) ⊆ Metric.ball (0 : ℂ) T.fastRadius := by
          rw [closure_ball _ hδ.ne']
          intro u hu
          have huw : ‖u - w‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
          rw [Metric.mem_ball, dist_zero_right]
          have htri : ‖u‖ ≤ ‖u - w‖ + ‖w‖ := by
            simpa using norm_add_le (u - w) w
          dsimp [δ] at huw
          linarith
        have hdiff_on : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) T.fastRadius) :=
          fun u hu => (hg_an u hu).differentiableAt.differentiableWithinAt
        have hd : DiffContOnCl ℂ g (Metric.ball w δ) := (hdiff_on.mono hsub).diffContOnCl
        have hsphere : ∀ u ∈ Metric.sphere w δ, ‖g u‖ ≤ mixedMajorantConst T K := by
          intro u hu
          have hu_ball : u ∈ Metric.ball (0 : ℂ) T.fastRadius := by
            apply hsub
            rw [closure_ball _ hδ.ne']
            exact Metric.sphere_subset_closedBall hu
          have hu_dir : ‖u • dir‖ < T.fastRadius := by
            rw [norm_smul, hdir_norm, mul_one]
            simpa [Metric.mem_ball] using hu_ball
          exact mixedTransform_norm_le_const_local T K upper hq hR hx hE hu_dir
        have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hd hsphere
        calc ‖deriv g w‖ ≤ mixedMajorantConst T K / δ := hc
          _ = 4 * mixedMajorantConst T K / T.fastRadius := by
              dsimp [δ]; field_simp [hr_pos.ne']
      have hdiff_cb : ∀ w ∈ Metric.closedBall (0 : ℂ) (T.fastRadius / 4),
          DifferentiableAt ℂ g w := by
        intro w hw
        have hw_le : ‖w‖ ≤ T.fastRadius / 4 := by simpa [Metric.mem_closedBall] using hw
        exact (hg_an w (by rw [Metric.mem_ball, dist_zero_right]; linarith)).differentiableAt
      have hH_mem : (‖H‖ : ℂ) ∈ Metric.closedBall (0 : ℂ) (T.fastRadius / 4) := by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hH_pos]
        exact hH
      have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (T.fastRadius / 4) :=
        Metric.mem_closedBall_self (by positivity)
      have hlip := (convex_closedBall (0 : ℂ) (T.fastRadius / 4)).norm_image_sub_le_of_norm_deriv_le
        hdiff_cb hderiv_bd h0_mem hH_mem
      rw [hgH, hg0, sub_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hH_pos] at hlip
      exact hlip
  · intro E H hE hH
    by_cases hE0 : ‖E‖ = 0
    · rw [norm_eq_zero.mp hE0, mixedTransform_zero_left_local T K upper hq hR hx hH]
      simp
    · have hE_pos : 0 < ‖E‖ := lt_of_le_of_ne (norm_nonneg E) (Ne.symm hE0)
      let dir : ComplexSpace S.left.count := ((‖E‖ : ℂ)⁻¹) • E
      have hdir_norm : ‖dir‖ = 1 := by
        dsimp [dir]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE_pos,
          inv_mul_cancel₀ hE_pos.ne']
      let g : ℂ → ℂ := fun z => mixedTransform T K upper q R x (z • dir) H
      have hg_an : ∀ z ∈ Metric.ball (0 : ℂ) T.fastRadius, AnalyticAt ℂ g z := by
        intro z hz
        have hz_norm : ‖z • dir‖ < T.fastRadius := by
          rw [norm_smul, hdir_norm, mul_one]
          simpa [Metric.mem_ball] using hz
        let ray : ℂ →L[ℂ] ComplexSpace S.left.count :=
          ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) dir
        have hmap : AnalyticAt ℂ
            (fun w : ℂ => (x, ray w, H)) z :=
          analyticAt_const.prod ((ray.analyticAt z).prod analyticAt_const)
        exact AnalyticAt.comp
          (g := fun y : AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count =>
            mixedTransform T K upper q R y.1 y.2.1 y.2.2)
          (f := fun w : ℂ => (x, ray w, H))
          (mixedTransform_analytic T K upper hq hR (x, z • dir, H) ⟨hx, hz_norm, hH⟩) hmap
      have hg0 : g 0 = 0 := by
        dsimp [g]
        rw [zero_smul]
        exact mixedTransform_zero_left_local T K upper hq hR hx hH
      have hgE : g (‖E‖ : ℂ) = mixedTransform T K upper q R x E H := by
        have hsmul : (‖E‖ : ℂ) • dir = E := by
          ext j
          simp only [dir, Pi.smul_apply, smul_eq_mul]
          rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hE_pos.ne'), one_mul]
        dsimp only [g]
        rw [hsmul]
      have hderiv_bd : ∀ w ∈ Metric.closedBall (0 : ℂ) (T.fastRadius / 4),
          ‖deriv g w‖ ≤ 4 * mixedMajorantConst T K / T.fastRadius := by
        intro w hw
        have hw_le : ‖w‖ ≤ T.fastRadius / 4 := by simpa [Metric.mem_closedBall] using hw
        let δ : ℝ := T.fastRadius / 4
        have hδ : 0 < δ := by dsimp [δ]; positivity
        have hsub : closure (Metric.ball w δ) ⊆ Metric.ball (0 : ℂ) T.fastRadius := by
          rw [closure_ball _ hδ.ne']
          intro u hu
          have huw : ‖u - w‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
          rw [Metric.mem_ball, dist_zero_right]
          have htri : ‖u‖ ≤ ‖u - w‖ + ‖w‖ := by
            simpa using norm_add_le (u - w) w
          dsimp [δ] at huw
          linarith
        have hdiff_on : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) T.fastRadius) :=
          fun u hu => (hg_an u hu).differentiableAt.differentiableWithinAt
        have hd : DiffContOnCl ℂ g (Metric.ball w δ) := (hdiff_on.mono hsub).diffContOnCl
        have hsphere : ∀ u ∈ Metric.sphere w δ, ‖g u‖ ≤ mixedMajorantConst T K := by
          intro u hu
          have hu_ball : u ∈ Metric.ball (0 : ℂ) T.fastRadius := by
            apply hsub
            rw [closure_ball _ hδ.ne']
            exact Metric.sphere_subset_closedBall hu
          have hu_dir : ‖u • dir‖ < T.fastRadius := by
            rw [norm_smul, hdir_norm, mul_one]
            simpa [Metric.mem_ball] using hu_ball
          exact mixedTransform_norm_le_const_local T K upper hq hR hx hu_dir hH
        have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ hd hsphere
        calc ‖deriv g w‖ ≤ mixedMajorantConst T K / δ := hc
          _ = 4 * mixedMajorantConst T K / T.fastRadius := by
              dsimp [δ]; field_simp [hr_pos.ne']
      have hdiff_cb : ∀ w ∈ Metric.closedBall (0 : ℂ) (T.fastRadius / 4),
          DifferentiableAt ℂ g w := by
        intro w hw
        have hw_le : ‖w‖ ≤ T.fastRadius / 4 := by simpa [Metric.mem_closedBall] using hw
        exact (hg_an w (by rw [Metric.mem_ball, dist_zero_right]; linarith)).differentiableAt
      have hE_mem : (‖E‖ : ℂ) ∈ Metric.closedBall (0 : ℂ) (T.fastRadius / 4) := by
        rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hE_pos]
        exact hE
      have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) (T.fastRadius / 4) :=
        Metric.mem_closedBall_self (by positivity)
      have hlip := (convex_closedBall (0 : ℂ) (T.fastRadius / 4)).norm_image_sub_le_of_norm_deriv_le
        hdiff_cb hderiv_bd h0_mem hE_mem
      rw [hgE, hg0, sub_zero, sub_zero, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hE_pos] at hlip
      exact hlip

private lemma smoothStep_Icc_and_deriv_local :
    smoothStep 0 = 0 ∧ smoothStep 1 = 1 ∧ smoothStepDeriv 0 = 0 ∧ smoothStepDeriv 1 = 0 ∧
    (∀ x ∈ Icc (0 : ℝ) 1, smoothStep x ∈ Icc (0 : ℝ) 1 ∧ |smoothStepDeriv x| ≤ 3 / 2) ∧
    (∀ x : ℝ, HasDerivAt smoothStep (smoothStepDeriv x) x) := by
  refine ⟨by unfold smoothStep; ring, by unfold smoothStep; ring,
    by unfold smoothStepDeriv; ring, by unfold smoothStepDeriv; ring, ?_, ?_⟩
  · intro x ⟨hx0, hx1⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold smoothStep
      calc 0 ≤ x ^ 2 * (3 - 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
        _ = 3 * x ^ 2 - 2 * x ^ 3 := by ring
    · unfold smoothStep
      have h : 0 ≤ (1 - x) ^ 2 * (1 + 2 * x) := mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
    · unfold smoothStepDeriv
      rw [abs_of_nonneg (by nlinarith)]
      nlinarith [sq_nonneg (2 * x - 1)]
  · intro x
    unfold smoothStep smoothStepDeriv
    have hd2 : HasDerivAt (fun s : ℝ => 3 * s ^ 2) (3 * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul 3
    have hd3 : HasDerivAt (fun s : ℝ => 2 * s ^ 3) (2 * (3 * x ^ 2)) x :=
      (hasDerivAt_pow 3 x).const_mul 2
    exact (hd2.sub hd3).congr_deriv (by ring)

private lemma hasDerivWithinAt_Icc_glue_local {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f f' : ℝ → ℂ}
    (hdA : ∀ t ∈ Icc a b, HasDerivWithinAt f (f' t) (Icc a b) t)
    (hdB : ∀ t ∈ Icc b c, HasDerivWithinAt f (f' t) (Icc b c) t) :
    ∀ t ∈ Icc a c, HasDerivWithinAt f (f' t) (Icc a c) t := by
  intro t ht
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  refine HasDerivWithinAt.union ?_ ?_
  · by_cases htb : t ≤ b
    · exact hdA t ⟨ht.1, htb⟩
    · rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε _
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge htb)),
        self_mem_nhdsWithin] with s hs1 hs2
      exfalso
      linarith [hs2.2, Set.mem_Ioi.mp hs1]
  · by_cases hbt : b ≤ t
    · exact hdB t ⟨hbt, ht.2⟩
    · rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε _
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_of_not_ge hbt)),
        self_mem_nhdsWithin] with s hs1 hs2
      exfalso
      linarith [hs2.1, Set.mem_Iio.mp hs1]

private lemma continuousOn_Icc_glue_local {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {f : ℝ → ℂ} (hcA : ContinuousOn f (Icc a b)) (hcB : ContinuousOn f (Icc b c)) :
    ContinuousOn f (Icc a c) := by
  intro t ht
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases htb : t ≤ b
    · exact hcA t ⟨ht.1, htb⟩
    · rw [Metric.continuousWithinAt_iff]
      intro ε _
      refine ⟨t - b, by linarith, fun s hs hdist => ?_⟩
      exfalso
      rw [Real.dist_eq] at hdist
      linarith [hs.2, (abs_lt.mp hdist).1]
  · by_cases hbt : b ≤ t
    · exact hcB t ⟨hbt, ht.2⟩
    · rw [Metric.continuousWithinAt_iff]
      intro ε _
      refine ⟨b - t, by linarith, fun s hs hdist => ?_⟩
      exfalso
      rw [Real.dist_eq] at hdist
      linarith [hs.1, (abs_lt.mp hdist).2]

private lemma cone_segment_bounds_local {κ R_low R_high : ℝ} {upper : Bool} {x y : ℂ} {t : ℝ}
    (hκ0 : 0 ≤ κ) (hκ_sm : κ ≤ 1 / 512) (hR_low : 0 ≤ R_low)
    (hx_re : 0 < x.re) (hy_re : 0 < y.re)
    (hx_cone : -(κ * x.re) < Hilbert16.AdditiveA.sideIm upper x)
    (hy_cone : -(κ * y.re) < Hilbert16.AdditiveA.sideIm upper y)
    (hx_lo : 63 / 64 * R_low ≤ ‖x‖) (hy_lo : 63 / 64 * R_low ≤ ‖y‖)
    (hx_hi : ‖x‖ ≤ R_high) (hy_hi : ‖y‖ ≤ R_high)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    let z := x + (t : ℂ) * (y - x)
    0 < z.re ∧ -(κ * z.re) < Hilbert16.AdditiveA.sideIm upper z ∧
      3 / 5 * R_low ≤ ‖z‖ ∧ ‖z‖ ≤ R_high ∧
      -(κ * ‖x‖ * ‖y‖) < (x * starRingEnd ℂ y).re := by
  let a := 1 - t
  let b := t
  have ha : 0 ≤ a := by dsimp [a]; linarith [ht.2]
  have hb : 0 ≤ b := ht.1
  have hab : a + b = 1 := by dsimp [a, b]; ring
  have hz_eq : x + (t : ℂ) * (y - x) = (a : ℂ) * x + (b : ℂ) * y := by
    dsimp [a, b]; push_cast; ring
  let sx := Hilbert16.AdditiveA.sideIm upper x
  let sy := Hilbert16.AdditiveA.sideIm upper y
  have hdot_eq : (x * starRingEnd ℂ y).re = x.re * y.re + sx * sy := by
    cases upper <;>
      simp [sx, sy, Hilbert16.AdditiveA.sideIm, Complex.mul_re, Complex.conj_re,
        Complex.conj_im]
  have hsx_lo : -(κ * ‖x‖) < sx :=
    lt_of_le_of_lt (neg_le_neg (mul_le_mul_of_nonneg_left (Complex.re_le_norm x) hκ0)) hx_cone
  have hsy_lo : -(κ * ‖y‖) < sy :=
    lt_of_le_of_lt (neg_le_neg (mul_le_mul_of_nonneg_left (Complex.re_le_norm y) hκ0)) hy_cone
  have hsx_hi : sx ≤ ‖x‖ := by
    have h := abs_le.mp (Complex.abs_im_le_norm x)
    cases upper <;> dsimp [sx, Hilbert16.AdditiveA.sideIm] <;> linarith
  have hsy_hi : sy ≤ ‖y‖ := by
    have h := abs_le.mp (Complex.abs_im_le_norm y)
    cases upper <;> dsimp [sy, Hilbert16.AdditiveA.sideIm] <;> linarith
  have hdot : -(κ * ‖x‖ * ‖y‖) < (x * starRingEnd ℂ y).re := by
    rw [hdot_eq]
    have hre_pos : 0 < x.re * y.re := mul_pos hx_re hy_re
    by_cases hxn : sx < 0
    · by_cases hyn : sy < 0
      · have : 0 ≤ sx * sy := mul_nonneg_of_nonpos_of_nonpos hxn.le hyn.le
        have : 0 ≤ κ * ‖x‖ * ‖y‖ := by positivity
        linarith
      · have hy0 : 0 ≤ sy := le_of_not_gt hyn
        have h1 : -(κ * ‖x‖) * sy ≤ sx * sy := mul_le_mul_of_nonneg_right hsx_lo.le hy0
        have h2 : -(κ * ‖x‖) * ‖y‖ ≤ -(κ * ‖x‖) * sy :=
          mul_le_mul_of_nonpos_left hsy_hi (neg_nonpos.mpr (mul_nonneg hκ0 (norm_nonneg x)))
        linarith [show -(κ * ‖x‖ * ‖y‖) = -(κ * ‖x‖) * ‖y‖ by ring]
    · have hx0 : 0 ≤ sx := le_of_not_gt hxn
      by_cases hyn : sy < 0
      · have h1 : -(κ * ‖y‖) * sx ≤ sy * sx := mul_le_mul_of_nonneg_right hsy_lo.le hx0
        have h2 : -(κ * ‖y‖) * ‖x‖ ≤ -(κ * ‖y‖) * sx :=
          mul_le_mul_of_nonpos_left hsx_hi (neg_nonpos.mpr (mul_nonneg hκ0 (norm_nonneg y)))
        linarith [show -(κ * ‖x‖ * ‖y‖) = -(κ * ‖y‖) * ‖x‖ by ring,
          show sy * sx = sx * sy by ring]
      · have hy0 : 0 ≤ sy := le_of_not_gt hyn
        have : 0 ≤ sx * sy := mul_nonneg hx0 hy0
        have : 0 ≤ κ * ‖x‖ * ‖y‖ := by positivity
        linarith
  have hz_re : ((a : ℂ) * x + (b : ℂ) * y).re = a * x.re + b * y.re := by
    simp [Complex.add_re, Complex.mul_re]
  have hz_side : Hilbert16.AdditiveA.sideIm upper ((a : ℂ) * x + (b : ℂ) * y) =
      a * sx + b * sy := by
    cases upper <;> simp [sx, sy, Hilbert16.AdditiveA.sideIm, Complex.add_im, Complex.mul_im]; ring
  have hre_pos : 0 < a * x.re + b * y.re := by
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      rw [ha1, hb0]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx_re.le)
        (mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hy_re)
  have hcone_z : -(κ * (a * x.re + b * y.re)) < a * sx + b * sy := by
    have hx_p : 0 < sx + κ * x.re := by dsimp [sx]; linarith
    have hy_p : 0 < sy + κ * y.re := by dsimp [sy]; linarith
    have hsum : 0 < a * (sx + κ * x.re) + b * (sy + κ * y.re) := by
      by_cases hb0 : b = 0
      · have ha1 : a = 1 := by linarith
        rw [ha1, hb0]; linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hx_p.le)
          (mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hy_p)
    linarith [show a * (sx + κ * x.re) + b * (sy + κ * y.re) =
      (a * sx + b * sy) + κ * (a * x.re + b * y.re) by ring]
  have hnorm_hi : ‖(a : ℂ) * x + (b : ℂ) * y‖ ≤ R_high := by
    calc ‖(a : ℂ) * x + (b : ℂ) * y‖
        ≤ ‖(a : ℂ) * x‖ + ‖(b : ℂ) * y‖ := norm_add_le _ _
      _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * R_high + b * R_high := add_le_add (mul_le_mul_of_nonneg_left hx_hi ha)
          (mul_le_mul_of_nonneg_left hy_hi hb)
      _ = (a + b) * R_high := by ring
      _ = R_high := by rw [hab, one_mul]
  have hnorm_lo : 3 / 5 * R_low ≤ ‖(a : ℂ) * x + (b : ℂ) * y‖ := by
    have hcombo : ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + 2 * (a * b) * (x * starRingEnd ℂ y).re := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_mul, Complex.normSq_mul,
        Complex.normSq_ofReal, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
      have hcr : (((a : ℂ) * x) * starRingEnd ℂ ((b : ℂ) * y)).re =
          (a * b) * (x * starRingEnd ℂ y).re := by
        simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
      rw [hcr]; ring
    have hcross : 2 * (a * b) * (-(κ * ‖x‖ * ‖y‖)) ≤ 2 * (a * b) * (x * starRingEnd ℂ y).re :=
      mul_le_mul_of_nonneg_left hdot.le (by positivity)
    have hsq1 : (1 - κ) * (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2) ≤
        ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 := by
      rw [hcombo]
      have h0 : 0 ≤ κ * (a * ‖x‖ - b * ‖y‖) ^ 2 := mul_nonneg hκ0 (sq_nonneg _)
      linarith [show (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + 2 * (a * b) * (-(κ * ‖x‖ * ‖y‖))) -
        (1 - κ) * (a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2) = κ * (a * ‖x‖ - b * ‖y‖) ^ 2 by ring]
    have hxsq : (63 / 64 * R_low) ^ 2 ≤ ‖x‖ ^ 2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg x)).mpr hx_lo
    have hysq : (63 / 64 * R_low) ^ 2 ≤ ‖y‖ ^ 2 :=
      (sq_le_sq₀ (by positivity) (norm_nonneg y)).mpr hy_lo
    have hab_sq : 1 / 2 ≤ a ^ 2 + b ^ 2 := by
      have h0 : 0 ≤ 2 * (t - 1 / 2) ^ 2 := by positivity
      linarith [show a ^ 2 + b ^ 2 - 1 / 2 = 2 * (t - 1 / 2) ^ 2 by dsimp [a, b]; ring]
    have hsum_sq : ((63 / 64 * R_low) ^ 2) / 2 ≤ a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 := by
      have h1 := add_le_add (mul_le_mul_of_nonneg_left hxsq (sq_nonneg a))
        (mul_le_mul_of_nonneg_left hysq (sq_nonneg b))
      have h2 := mul_le_mul_of_nonneg_right hab_sq (sq_nonneg (63 / 64 * R_low))
      linarith [show a ^ 2 * (63 / 64 * R_low) ^ 2 + b ^ 2 * (63 / 64 * R_low) ^ 2 =
        (a ^ 2 + b ^ 2) * (63 / 64 * R_low) ^ 2 by ring,
        show (1 / 2) * (63 / 64 * R_low) ^ 2 = ((63 / 64 * R_low) ^ 2) / 2 by ring]
    have hsq_final : (3 / 5 * R_low) ^ 2 ≤ ‖(a : ℂ) * x + (b : ℂ) * y‖ ^ 2 := by
      have hfac : (3 / 5 * R_low) ^ 2 ≤ (1 - κ) * (((63 / 64 * R_low) ^ 2) / 2) := by
        have h1 : (1 - (1 / 512 : ℝ)) * (((63 / 64 * R_low) ^ 2) / 2) ≤
            (1 - κ) * (((63 / 64 * R_low) ^ 2) / 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (div_nonneg (sq_nonneg _) (by norm_num))
        have h2 : (3 / 5 * R_low) ^ 2 ≤ (1 - (1 / 512 : ℝ)) * (((63 / 64 * R_low) ^ 2) / 2) := by
          have hnn : 0 ≤ ((1 - (1 / 512 : ℝ)) * ((63 / 64) ^ 2 / 2) - (3 / 5) ^ 2) * R_low ^ 2 :=
            mul_nonneg (by norm_num) (sq_nonneg R_low)
          linarith [show (1 - (1 / 512 : ℝ)) * (((63 / 64 * R_low) ^ 2) / 2) - (3 / 5 * R_low) ^ 2 =
            ((1 - (1 / 512 : ℝ)) * ((63 / 64) ^ 2 / 2) - (3 / 5) ^ 2) * R_low ^ 2 by ring]
        exact h2.trans h1
      exact hfac.trans ((mul_le_mul_of_nonneg_left hsum_sq (by linarith)).trans hsq1)
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_final
  refine ⟨?_, ?_, ?_, ?_, hdot⟩
  · rw [hz_eq, hz_re]; exact hre_pos
  · rw [hz_eq, hz_re, hz_side]; exact hcone_z
  · rw [hz_eq]; exact hnorm_lo
  · rw [hz_eq]; exact hnorm_hi

private def passagePathThreshold_local (M_path α₀ : ℝ) : ℝ :=
  max (128 * (M_path + 1) ^ 2 + 64) (Real.exp (16 * (M_path + 1) / α₀))

private lemma actionPath_cone_and_room_local {θ₀ s₀ α₀ M_path : ℝ}
    (hθ3 : 3 ≤ θ₀) (hM_pos : 0 < M_path) (hs₀ : 2 * M_path + 1 ≤ s₀)
    (hα_pos : 0 < α₀) (hα_sm : 2 * α₀ ≤ 1 / 512)
    (upper : Bool) {q Q δ : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper)
    (hQ_cut : passagePathThreshold_local M_path α₀ < ‖Q‖)
    (hδ : ‖δ‖ < 1 / 1024) :
    let S_step := (M_path : ℂ) * Complex.log Q
    ‖S_step‖ ≤ ‖Q‖ / 4 ∧
    (∀ τ ∈ Icc (0 : ℝ) 1,
      0 < (additiveBActionPath M_path q Q τ).re ∧
      -(2 * α₀ * (additiveBActionPath M_path q Q τ).re) <
        Hilbert16.AdditiveA.sideIm upper (additiveBActionPath M_path q Q τ) ∧
      3 / 5 * ‖q‖ ≤ ‖additiveBActionPath M_path q Q τ‖ ∧
      ‖additiveBActionPath M_path q Q τ‖ ≤ 5 / 4 * ‖Q‖ ∧
      (q, δ, additiveBActionPath M_path q Q τ) ∈ Hilbert16.AdditiveA.inverseActionRoom ∧
      ‖additiveBActionPathDeriv M_path q Q τ‖ ≤ 18 * (1 + ‖Q‖)) := by
  rcases hqQ with ⟨hq_re_θ, h3qQ, hslope_log, hq_side, hQ_side⟩
  have hq_re_pos : 0 < q.re := by linarith
  have hq_norm_pos : 0 < ‖q‖ := lt_of_lt_of_le hq_re_pos (Complex.re_le_norm q)
  have hQ_gt1 : 128 * (M_path + 1) ^ 2 + 64 < ‖Q‖ :=
    lt_of_le_of_lt (le_max_left _ _) hQ_cut
  have hQ_gt2 : Real.exp (16 * (M_path + 1) / α₀) < ‖Q‖ :=
    lt_of_le_of_lt (le_max_right _ _) hQ_cut
  have hQ_pos : 0 < ‖Q‖ := by linarith [sq_nonneg (M_path + 1)]
  let L := Real.log ‖Q‖
  have hL_large : 16 * (M_path + 1) / α₀ < L := by
    have h := Real.log_lt_log (Real.exp_pos _) hQ_gt2
    rwa [Real.log_exp] at h
  have hL_gt4 : 4 < L := by
    have : 4 < 16 * (M_path + 1) / α₀ := by
      rw [lt_div_iff₀ hα_pos]
      linarith
    linarith
  have hQ_re_gt : (2 * M_path + 1) * L < Q.re := by
    have h1 : (2 * M_path + 1) * L ≤ s₀ * L := mul_le_mul_of_nonneg_right hs₀ (by linarith)
    linarith [Complex.sub_re Q q]
  have hML_pos : 0 < M_path * L := mul_pos hM_pos (by linarith)
  have h2ML : 2 * (M_path * L) + L = (2 * M_path + 1) * L := by ring
  have hQ_re_pos : 0 < Q.re := by linarith
  let S_step : ℂ := (M_path : ℂ) * Complex.log Q
  have hS_re : S_step.re = M_path * L := by
    simp [S_step, L, Complex.mul_re, Complex.log_re]
  have hS_im_abs : |S_step.im| ≤ M_path * Real.pi := by
    have him : S_step.im = M_path * (Complex.log Q).im := by simp [S_step, Complex.mul_im]
    rw [him, abs_mul, abs_of_pos hM_pos, Complex.log_im]
    exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi Q) hM_pos.le
  have hlog_sub : L ≤ 8 * (M_path + 1) + ‖Q‖ / (8 * (M_path + 1)) := by
    let C := 8 * (M_path + 1)
    have hC_pos : 0 < C := by dsimp [C]; positivity
    have hdiv_pos : 0 < ‖Q‖ / C := div_pos hQ_pos hC_pos
    have h1 : Real.log C ≤ C - 1 := Real.log_le_sub_one_of_pos hC_pos
    have h2 : Real.log (‖Q‖ / C) ≤ ‖Q‖ / C - 1 := Real.log_le_sub_one_of_pos hdiv_pos
    have hsplit : L = Real.log C + Real.log (‖Q‖ / C) := by
      dsimp [L]
      rw [← Real.log_mul hC_pos.ne' hdiv_pos.ne', mul_div_cancel₀ _ hC_pos.ne']
    linarith
  have hS_norm : ‖S_step‖ ≤ ‖Q‖ / 4 := by
    have hnorm_sum : ‖S_step‖ ≤ |S_step.re| + |S_step.im| := by
      have hsq : ‖S_step‖ ^ 2 ≤ (|S_step.re| + |S_step.im|) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        have hnn : 0 ≤ 2 * |S_step.re| * |S_step.im| := by positivity
        have h1 := sq_abs S_step.re
        have h2 := sq_abs S_step.im
        linarith [show (|S_step.re| + |S_step.im|) ^ 2 =
            |S_step.re| ^ 2 + |S_step.im| ^ 2 + 2 * |S_step.re| * |S_step.im| by ring,
          show S_step.re ^ 2 = S_step.re * S_step.re by ring,
          show S_step.im ^ 2 = S_step.im * S_step.im by ring]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    rw [hS_re, abs_of_pos hML_pos] at hnorm_sum
    have hMpi4 : M_path * Real.pi ≤ 4 * M_path :=
      (mul_le_mul_of_nonneg_left Real.pi_le_four hM_pos.le).trans_eq (mul_comm _ _)
    have hML : M_path * L + 4 * M_path ≤ (M_path + 1) * L + 4 * (M_path + 1) := by linarith
    have hmul : (M_path + 1) * L ≤ 8 * (M_path + 1) ^ 2 + ‖Q‖ / 8 := by
      have h := mul_le_mul_of_nonneg_left hlog_sub (by positivity : 0 ≤ M_path + 1)
      have hdiv : (M_path + 1) * (‖Q‖ / (8 * (M_path + 1))) = ‖Q‖ / 8 := by
        have hne : M_path + 1 ≠ 0 := by positivity
        field_simp [hne]
      linarith [show (M_path + 1) * (8 * (M_path + 1) + ‖Q‖ / (8 * (M_path + 1))) =
        8 * (M_path + 1) ^ 2 + (M_path + 1) * (‖Q‖ / (8 * (M_path + 1))) by ring]
    have hsq_M : 4 * (M_path + 1) ≤ 4 * (M_path + 1) ^ 2 + 4 := by
      have : 0 ≤ 4 * M_path ^ 2 + 4 * M_path + 4 := by positivity
      linarith [show 4 * (M_path + 1) ^ 2 + 4 - 4 * (M_path + 1) =
        4 * M_path ^ 2 + 4 * M_path + 4 by ring]
    linarith
  have hMpi_lt : M_path * Real.pi < (α₀ / 4) * (M_path * L) ∧ M_path * Real.pi < (α₀ / 4) * Q.re := by
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hαL : 16 * (M_path + 1) < L * α₀ := (div_lt_iff₀ hα_pos).mp hL_large
    have h16 : 16 < α₀ * L := by linarith
    have h1 : M_path * Real.pi < M_path * 4 := mul_lt_mul_of_pos_left hpi4 hM_pos
    have h2 : M_path * 4 < (α₀ / 4) * (M_path * L) := by
      have h := mul_lt_mul_of_pos_left h16 hM_pos
      linarith [show M_path * (α₀ * L) = 4 * ((α₀ / 4) * (M_path * L)) by ring]
    have h3 : (α₀ / 4) * (M_path * L) < (α₀ / 4) * Q.re :=
      mul_lt_mul_of_pos_left (by linarith) (by positivity)
    exact ⟨h1.trans h2, (h1.trans h2).trans h3⟩
  -- Check the 4 corners: q, U = q + S_step, V = Q - S_step, Q
  let U := q + S_step
  let V := Q - S_step
  have hS_re_pos : 0 < S_step.re := by rw [hS_re]; exact hML_pos
  have hS_cone : -(2 * α₀ * S_step.re) < Hilbert16.AdditiveA.sideIm upper S_step := by
    have habs : |Hilbert16.AdditiveA.sideIm upper S_step| ≤ M_path * Real.pi := by
      cases upper <;> simpa [Hilbert16.AdditiveA.sideIm] using hS_im_abs
    have hαML : 0 < α₀ * (M_path * L) := mul_pos hα_pos hML_pos
    rw [hS_re]
    linarith [(abs_le.mp habs).1, hMpi_lt.1,
      show α₀ / 4 * (M_path * L) = (1 / 4) * (α₀ * (M_path * L)) by ring,
      show 2 * α₀ * (M_path * L) = 2 * (α₀ * (M_path * L)) by ring]
  have hq_cone2 : -(2 * α₀ * q.re) < Hilbert16.AdditiveA.sideIm upper q := by
    have : -(2 * α₀ * q.re) < -(α₀ * q.re) := by linarith [mul_pos hα_pos hq_re_pos]
    exact this.trans hq_side
  have hQ_cone2 : -(2 * α₀ * Q.re) < Hilbert16.AdditiveA.sideIm upper Q := by
    have : -(2 * α₀ * Q.re) < -(α₀ * Q.re) := by linarith [mul_pos hα_pos hQ_re_pos]
    exact this.trans hQ_side
  have hU_re : 0 < U.re := by simp [U, Complex.add_re]; linarith
  have hU_cone : -(2 * α₀ * U.re) < Hilbert16.AdditiveA.sideIm upper U := by
    have hU_im : Hilbert16.AdditiveA.sideIm upper U =
        Hilbert16.AdditiveA.sideIm upper q + Hilbert16.AdditiveA.sideIm upper S_step := by
      cases upper <;> simp [U, Hilbert16.AdditiveA.sideIm, Complex.add_im]; ring
    rw [hU_im]; simp only [U, Complex.add_re]; linarith
  have hU_lo : 63 / 64 * ‖q‖ ≤ ‖U‖ := by
    have hdot_qS := (cone_segment_bounds_local (by positivity) hα_sm (le_refl (0 : ℝ)) hq_re_pos
      hS_re_pos hq_cone2 hS_cone (by simp) (by simp)
      (le_max_left ‖q‖ ‖S_step‖) (le_max_right ‖q‖ ‖S_step‖) ⟨le_rfl, zero_le_one⟩).2.2.2.2
    have hU_sq : ‖U‖ ^ 2 = ‖q‖ ^ 2 + ‖S_step‖ ^ 2 + 2 * (q * starRingEnd ℂ S_step).re := by
      dsimp [U]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add, Complex.normSq_eq_norm_sq,
        Complex.normSq_eq_norm_sq]
    have hsq_lo : (63 / 64 * ‖q‖) ^ 2 ≤ ‖U‖ ^ 2 := by
      rw [hU_sq]
      have hcross : 2 * (-(2 * α₀ * ‖q‖ * ‖S_step‖)) ≤ 2 * (q * starRingEnd ℂ S_step).re :=
        mul_le_mul_of_nonneg_left hdot_qS.le (by norm_num)
      have h1 : 0 ≤ 2 * α₀ * (‖q‖ - ‖S_step‖) ^ 2 := mul_nonneg (by positivity) (sq_nonneg _)
      have h2 : 0 ≤ (1 - 2 * α₀) * ‖S_step‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have h3 : 0 ≤ ((1 - 2 * α₀) - (63 / 64) ^ 2) * ‖q‖ ^ 2 :=
        mul_nonneg (by linarith) (sq_nonneg _)
      linarith [show ‖q‖ ^ 2 + ‖S_step‖ ^ 2 + 2 * (-(2 * α₀ * ‖q‖ * ‖S_step‖)) - (63 / 64 * ‖q‖) ^ 2 =
        2 * α₀ * (‖q‖ - ‖S_step‖) ^ 2 + (1 - 2 * α₀) * ‖S_step‖ ^ 2 +
          ((1 - 2 * α₀) - (63 / 64) ^ 2) * ‖q‖ ^ 2 by ring]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg U)).mp hsq_lo
  have hU_hi : ‖U‖ ≤ 5 / 4 * ‖Q‖ := by
    calc ‖U‖ ≤ ‖q‖ + ‖S_step‖ := norm_add_le _ _
      _ ≤ 5 / 4 * ‖Q‖ := by linarith
  have hV_re : 0 < V.re := by
    simp only [V, Complex.sub_re, hS_re]
    linarith
  have hV_cone : -(2 * α₀ * V.re) < Hilbert16.AdditiveA.sideIm upper V := by
    have hV_im : Hilbert16.AdditiveA.sideIm upper V =
        Hilbert16.AdditiveA.sideIm upper Q - Hilbert16.AdditiveA.sideIm upper S_step := by
      cases upper <;> simp [V, Hilbert16.AdditiveA.sideIm, Complex.sub_im]; ring
    have habs : |Hilbert16.AdditiveA.sideIm upper S_step| ≤ M_path * Real.pi := by
      cases upper <;> simpa [Hilbert16.AdditiveA.sideIm] using hS_im_abs
    rw [hV_im]
    simp only [V, Complex.sub_re, hS_re]
    have hαL : 16 * (M_path + 1) < L * α₀ := (div_lt_iff₀ hα_pos).mp hL_large
    have hpi4 : M_path * Real.pi < M_path * 4 := mul_lt_mul_of_pos_left Real.pi_lt_four hM_pos
    have hS_lt_αL : Hilbert16.AdditiveA.sideIm upper S_step < α₀ * L := by
      linarith [(abs_le.mp habs).2, hpi4, hαL, hM_pos]
    have hgap : Q.re + L < 2 * (Q.re - M_path * L) := by linarith [hQ_re_gt, h2ML]
    have hmul_gap : α₀ * (Q.re + L) < α₀ * (2 * (Q.re - M_path * L)) :=
      mul_lt_mul_of_pos_left hgap hα_pos
    have hQ_side' : -(α₀ * Q.re) < Hilbert16.AdditiveA.sideIm upper Q := hQ_side
    linarith [hS_lt_αL, hmul_gap, hQ_side',
      show α₀ * (Q.re + L) = α₀ * Q.re + α₀ * L by ring,
      show α₀ * (2 * (Q.re - M_path * L)) = 2 * α₀ * (Q.re - M_path * L) by ring]
  have hV_lo : 63 / 64 * ‖q‖ ≤ ‖V‖ := by
    have htri : ‖Q‖ - ‖S_step‖ ≤ ‖V‖ := norm_sub_norm_le Q S_step
    linarith
  have hV_hi : ‖V‖ ≤ 5 / 4 * ‖Q‖ := by
    calc ‖V‖ ≤ ‖Q‖ + ‖S_step‖ := norm_sub_le _ _
      _ ≤ 5 / 4 * ‖Q‖ := by linarith
  refine ⟨hS_norm, ?_⟩
  intro τ hτ
  obtain ⟨_, _, _, _, hstep_Icc, _⟩ := smoothStep_Icc_and_deriv_local
  have hseg : 0 < (additiveBActionPath M_path q Q τ).re ∧
      -(2 * α₀ * (additiveBActionPath M_path q Q τ).re) <
        Hilbert16.AdditiveA.sideIm upper (additiveBActionPath M_path q Q τ) ∧
      3 / 5 * ‖q‖ ≤ ‖additiveBActionPath M_path q Q τ‖ ∧
      ‖additiveBActionPath M_path q Q τ‖ ≤ 5 / 4 * ‖Q‖ := by
    unfold additiveBActionPath
    split_ifs with h1 h2
    · have hs_mem := (hstep_Icc (3 * τ) ⟨by linarith [hτ.1], by linarith⟩).1
      have hc := cone_segment_bounds_local (by positivity) hα_sm (norm_nonneg q) hq_re_pos hU_re
        hq_cone2 hU_cone (by linarith) hU_lo (by linarith) hU_hi hs_mem
      have heq : q + (smoothStep (3 * τ) : ℂ) * (U - q) =
          q + (smoothStep (3 * τ) : ℂ) * S_step := by dsimp [U]; ring
      rw [heq] at hc
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    · have hs_mem := (hstep_Icc (3 * τ - 1) ⟨by linarith, by linarith⟩).1
      have hc := cone_segment_bounds_local (by positivity) hα_sm (norm_nonneg q) hU_re hV_re
        hU_cone hV_cone hU_lo hV_lo hU_hi hV_hi hs_mem
      have heq : U + (smoothStep (3 * τ - 1) : ℂ) * (V - U) =
          (q + S_step) + (smoothStep (3 * τ - 1) : ℂ) * (Q - q - 2 * S_step) := by
        dsimp [U, V]; ring
      rw [heq] at hc
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
    · have hs_mem := (hstep_Icc (3 * τ - 2) ⟨by linarith, by linarith [hτ.2]⟩).1
      have hc := cone_segment_bounds_local (by positivity) hα_sm (norm_nonneg q) hV_re hQ_re_pos
        hV_cone hQ_cone2 hV_lo (by linarith) hV_hi (by linarith) hs_mem
      have heq : V + (smoothStep (3 * τ - 2) : ℂ) * (Q - V) =
          (Q - S_step) + (smoothStep (3 * τ - 2) : ℂ) * S_step := by dsimp [V]; ring
      rw [heq] at hc
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1⟩
  rcases hseg with ⟨hA_re, hA_cone, hA_lo, hA_hi⟩
  have hroom : (q, δ, additiveBActionPath M_path q Q τ) ∈ Hilbert16.AdditiveA.inverseActionRoom := by
    have hdot_Aq := (cone_segment_bounds_local (by positivity) hα_sm (le_refl (0 : ℝ)) hA_re hq_re_pos
      hA_cone hq_cone2 (by simp) (by simp) (le_max_left _ _) (le_max_right _ _)
      ⟨le_rfl, zero_le_one⟩).2.2.2.2
    refine ⟨by linarith, by linarith, ?_⟩
    show -(‖additiveBActionPath M_path q Q τ‖ * ‖q‖ / 2) <
      (additiveBActionPath M_path q Q τ * starRingEnd ℂ q).re
    have hAq_pos : 0 < ‖additiveBActionPath M_path q Q τ‖ * ‖q‖ :=
      mul_pos (by linarith) hq_norm_pos
    have hcmp : 2 * α₀ * (‖additiveBActionPath M_path q Q τ‖ * ‖q‖) <
        (1 / 2) * (‖additiveBActionPath M_path q Q τ‖ * ‖q‖) :=
      mul_lt_mul_of_pos_right (by linarith) hAq_pos
    linarith [show -(2 * α₀ * ‖additiveBActionPath M_path q Q τ‖ * ‖q‖) =
      -(2 * α₀ * (‖additiveBActionPath M_path q Q τ‖ * ‖q‖)) by ring]
  have hspeed : ‖additiveBActionPathDeriv M_path q Q τ‖ ≤ 18 * (1 + ‖Q‖) := by
    unfold additiveBActionPathDeriv
    split_ifs with h1 h2
    · have hs_d := (hstep_Icc (3 * τ) ⟨by linarith [hτ.1], by linarith⟩).2
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      calc 3 * |smoothStepDeriv (3 * τ)| * ‖S_step‖
          ≤ (9 / 2) * (‖Q‖ / 4) := mul_le_mul (by linarith) hS_norm (norm_nonneg _) (by norm_num)
        _ ≤ 18 * (1 + ‖Q‖) := by linarith
    · have hs_d := (hstep_Icc (3 * τ - 1) ⟨by linarith, by linarith⟩).2
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      have hmid_norm : ‖Q - q - 2 * S_step‖ ≤ 2 * ‖Q‖ := by
        calc ‖Q - q - 2 * S_step‖
            ≤ ‖Q - q‖ + ‖(2 : ℂ) * S_step‖ := norm_sub_le _ _
          _ ≤ (‖Q‖ + ‖q‖) + 2 * ‖S_step‖ :=
              add_le_add (norm_sub_le Q q) (by rw [norm_mul, Complex.norm_ofNat])
          _ ≤ 2 * ‖Q‖ := by linarith
      calc 3 * |smoothStepDeriv (3 * τ - 1)| * ‖Q - q - 2 * S_step‖
          ≤ (9 / 2) * (2 * ‖Q‖) := mul_le_mul (by linarith) hmid_norm (norm_nonneg _) (by norm_num)
        _ ≤ 18 * (1 + ‖Q‖) := by linarith
    · have hs_d := (hstep_Icc (3 * τ - 2) ⟨by linarith, by linarith [hτ.2]⟩).2
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      calc 3 * |smoothStepDeriv (3 * τ - 2)| * ‖S_step‖
          ≤ (9 / 2) * (‖Q‖ / 4) := mul_le_mul (by linarith) hS_norm (norm_nonneg _) (by norm_num)
        _ ≤ 18 * (1 + ‖Q‖) := by linarith
  exact ⟨hA_re, hA_cone, hA_lo, hA_hi, hroom, hspeed⟩

private lemma passagePath_polygon_and_deriv_local (G : AdditiveLateralGeometry)
    {θ₀ s₀ α₀ M_path R : ℝ}
    (hθ3 : 3 ≤ θ₀) (hM_pos : 0 < M_path) (hs₀ : 2 * M_path + 1 ≤ s₀)
    (hα_pos : 0 < α₀) (hα_tilt : 2 * α₀ ≤ G.tilt / 64) (hα_sm : 2 * α₀ ≤ 1 / 512)
    (upper : Bool) {q Q δ : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper)
    (hQ_cut : passagePathThreshold_local M_path α₀ < ‖Q‖)
    (hδ_sm : ‖δ‖ < 1 / 1024) (hδ_tilt : ‖δ‖ < G.tilt / 1000)
    (hQR : ‖Q‖ ≤ 8 * R) :
    additiveBPassagePath M_path q δ Q 0 = q ∧
    additiveBPassagePath M_path q δ Q 1 = Hilbert16.AdditiveA.inverseAction (q, δ, Q) ∧
    AdditiveA.complexAction q δ (Hilbert16.AdditiveA.inverseAction (q, δ, Q)) = Q ∧
    ‖Hilbert16.AdditiveA.inverseAction (q, δ, Q) - Q‖ ≤ ‖Q‖ / 64 ∧
    ContinuousOn (additiveBPassagePath M_path q δ Q) (Icc 0 1) ∧
    ContinuousOn (additiveBPassagePathDeriv M_path q δ Q) (Icc 0 1) ∧
    ∀ τ ∈ Icc (0 : ℝ) 1,
      additiveBPassagePath M_path q δ Q τ ∈
        additivePolygon G.factor G.slope G.obstacle G.tilt ‖q‖ (16 * R) upper ∧
      additiveBPassagePath M_path q δ Q τ ∈ Complex.slitPlane ∧
      (0 < (additiveBPassagePath M_path q δ Q τ).re ∨
        0 < Hilbert16.AdditiveA.sideIm upper (additiveBPassagePath M_path q δ Q τ)) ∧
      ‖q‖ / 2 ≤ ‖additiveBPassagePath M_path q δ Q τ‖ ∧
      ‖additiveBPassagePath M_path q δ Q τ‖ ≤ 2 * ‖Q‖ ∧
      ‖additiveBPassagePathDeriv M_path q δ Q τ‖ ≤ 36 * (1 + ‖Q‖) ∧
      HasDerivWithinAt (additiveBPassagePath M_path q δ Q)
        (additiveBPassagePathDeriv M_path q δ Q τ) (Icc 0 1) τ := by
  obtain ⟨hs0, hs1, hsd0, hsd1, hstep_Icc, hstep_deriv⟩ := smoothStep_Icc_and_deriv_local
  obtain ⟨hS_norm, hact⟩ :=
    actionPath_cone_and_room_local hθ3 hM_pos hs₀ hα_pos hα_sm upper hqQ hQ_cut hδ_sm
  have hq_re_pos : 0 < q.re := lt_trans (by linarith) hqQ.1
  have hq_norm_pos : 0 < ‖q‖ := lt_of_lt_of_le hq_re_pos (Complex.re_le_norm q)
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq_norm_pos
  have h16R_pos : 0 < 16 * R := by linarith [hqQ.2.1]
  have hw0 : additiveBPassagePath M_path q δ Q 0 = q := by
    have hA0 : additiveBActionPath M_path q Q 0 = q := by
      unfold additiveBActionPath
      simp [hs0]
    have hr0 := (hact 0 ⟨le_rfl, zero_le_one⟩).2.2.2.2.1
    rw [hA0] at hr0
    unfold additiveBPassagePath
    rw [hA0]
    refine ((Hilbert16.AdditiveA.inverseAction_spec.2 (q, δ, q) hr0).2.2 q
      (by simp; positivity) ?_).symm
    simp [div_self hq_ne]
  have hA1 : additiveBActionPath M_path q Q 1 = Q := by
    unfold additiveBActionPath
    have h1 : ¬ ((1 : ℝ) ≤ 1 / 3) := by norm_num
    have h2 : ¬ ((1 : ℝ) ≤ 2 / 3) := by norm_num
    simp only [h1, h2, ↓reduceIte]
    have h3 : (3 : ℝ) * 1 - 2 = 1 := by ring
    rw [h3, hs1]
    push_cast
    ring
  have hw1 : additiveBPassagePath M_path q δ Q 1 = Hilbert16.AdditiveA.inverseAction (q, δ, Q) := by
    unfold additiveBPassagePath
    rw [hA1]
  have hp_act : AdditiveA.complexAction q δ (Hilbert16.AdditiveA.inverseAction (q, δ, Q)) = Q := by
    have hr1 := (hact 1 ⟨zero_le_one, le_rfl⟩).2.2.2.2.1
    rw [hA1] at hr1
    exact (Hilbert16.AdditiveA.inverseAction_spec.2 (q, δ, Q) hr1).1
  have hp_near : ‖Hilbert16.AdditiveA.inverseAction (q, δ, Q) - Q‖ ≤ ‖Q‖ / 64 := by
    have hr1 := (hact 1 ⟨zero_le_one, le_rfl⟩).2.2.2.2.1
    rw [hA1] at hr1
    have hn16 := (Hilbert16.AdditiveA.inverseAction_spec.2 (q, δ, Q) hr1).2.1
    change ‖Hilbert16.AdditiveA.inverseAction (q, δ, Q) - Q‖ ≤ 16 * ‖δ‖ * ‖Q‖ at hn16
    have : 16 * ‖δ‖ * ‖Q‖ ≤ 16 * (1 / 1024) * ‖Q‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg Q)
    linarith
  have hpt : ∀ τ ∈ Icc (0 : ℝ) 1,
      additiveBPassagePath M_path q δ Q τ ∈
        additivePolygon G.factor G.slope G.obstacle G.tilt ‖q‖ (16 * R) upper ∧
      additiveBPassagePath M_path q δ Q τ ∈ Complex.slitPlane ∧
      (0 < (additiveBPassagePath M_path q δ Q τ).re ∨
        0 < Hilbert16.AdditiveA.sideIm upper (additiveBPassagePath M_path q δ Q τ)) ∧
      ‖q‖ / 2 ≤ ‖additiveBPassagePath M_path q δ Q τ‖ ∧
      ‖additiveBPassagePath M_path q δ Q τ‖ ≤ 2 * ‖Q‖ ∧
      ‖additiveBPassagePathDeriv M_path q δ Q τ‖ ≤ 36 * (1 + ‖Q‖) ∧
      1 / 2 ≤ ‖1 + δ * q / additiveBPassagePath M_path q δ Q τ‖ := by
    intro τ hτ
    obtain ⟨hA_re, hA_cone, hA_lo, hA_hi, hroom, hA_speed⟩ := hact τ hτ
    let A := additiveBActionPath M_path q Q τ
    let w := additiveBPassagePath M_path q δ Q τ
    obtain ⟨heq, hnear16, _⟩ := Hilbert16.AdditiveA.inverseAction_spec.2 (q, δ, A) hroom
    change w + δ * q * Complex.log (w / q) = A at heq
    change ‖w - A‖ ≤ 16 * ‖δ‖ * ‖A‖ at hnear16
    have hnear : ‖w - A‖ ≤ ‖A‖ / 64 := by
      have : 16 * ‖δ‖ * ‖A‖ ≤ 16 * (1 / 1024) * ‖A‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg A)
      linarith
    have hq_cone2 : -(2 * α₀ * q.re) < Hilbert16.AdditiveA.sideIm upper q := by
      have : -(2 * α₀ * q.re) < -(α₀ * q.re) := by linarith [mul_pos hα_pos hq_re_pos]
      exact this.trans hqQ.2.2.2.1
    have hδ_im : |δ.im| < G.tilt / 1000 :=
      lt_of_le_of_lt (Complex.abs_im_le_norm δ) hδ_tilt
    obtain ⟨hsec_obs, hsec_side⟩ :=
      Hilbert16.AdditiveA.passage_sector G.tilt_positive G.tilt_small
        (by positivity : 0 < 2 * α₀) hα_tilt le_rfl upper hq_re_pos hq_cone2 hA_re hA_cone hA_lo
        hδ_sm hδ_im hδ_tilt.le heq hnear
    have hobs : G.obstacle * ‖q‖ - G.tilt * |w.re| < (if upper then w.im else -w.im) := by
      change G.obstacle * ‖q‖ - G.tilt * |w.re| < Hilbert16.AdditiveA.sideIm upper w
      have hobs_lt : G.obstacle * ‖q‖ < (G.tilt / 4) * ‖q‖ :=
        mul_lt_mul_of_pos_right G.obstacle_small hq_norm_pos
      have ht_lt : (G.tilt / 4) * ‖q‖ < (5 / 16 * G.tilt) * ‖q‖ :=
        mul_lt_mul_of_pos_right (by linarith [G.tilt_positive]) hq_norm_pos
      linarith
    have hw_lo : ‖q‖ / 2 ≤ ‖w‖ := by
      have h := norm_sub_norm_le A w
      rw [norm_sub_rev] at h
      linarith
    have hw_hi : ‖w‖ ≤ 2 * ‖Q‖ := by
      have htri : ‖w‖ - ‖A‖ ≤ ‖w - A‖ := norm_sub_norm_le w A
      linarith [norm_nonneg Q]
    have hpoly : w ∈ additivePolygon G.factor G.slope G.obstacle G.tilt ‖q‖ (16 * R) upper :=
      Hilbert16.AdditiveA.mem_additivePolygon_of_obstacle G.factor_large G.slope_large
        h16R_pos (by linarith) hobs
    have hside_or : 0 < w.re ∨ 0 < Hilbert16.AdditiveA.sideIm upper w :=
      hsec_side.imp id And.left
    have hslit : w ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff]
      rcases hside_or with hre | him
      · exact Or.inl hre
      · right
        intro h0
        cases upper <;> simp [Hilbert16.AdditiveA.sideIm, h0] at him
    have hw_pos : 0 < ‖w‖ := lt_of_lt_of_le (half_pos hq_norm_pos) hw_lo
    have hquot_small : ‖δ * q / w‖ ≤ 1 / 512 := by
      rw [norm_div, norm_mul, div_le_iff₀ hw_pos]
      calc ‖δ‖ * ‖q‖ ≤ (1 / 1024) * (2 * ‖w‖) :=
            mul_le_mul hδ_sm.le (by linarith) (norm_nonneg q) (by norm_num)
        _ = 1 / 512 * ‖w‖ := by ring
    have hdenom_lo : 1 / 2 ≤ ‖1 + δ * q / w‖ := by
      have h1 : (1 : ℝ) = ‖(1 + δ * q / w) - δ * q / w‖ := by simp
      have h2 : ‖(1 + δ * q / w) - δ * q / w‖ ≤ ‖1 + δ * q / w‖ + ‖δ * q / w‖ := norm_sub_le _ _
      linarith
    have hspeed_w : ‖additiveBPassagePathDeriv M_path q δ Q τ‖ ≤ 36 * (1 + ‖Q‖) := by
      unfold additiveBPassagePathDeriv
      change ‖additiveBActionPathDeriv M_path q Q τ / (1 + δ * q / w)‖ ≤ 36 * (1 + ‖Q‖)
      rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hdenom_lo)]
      calc ‖additiveBActionPathDeriv M_path q Q τ‖
          ≤ 18 * (1 + ‖Q‖) := hA_speed
        _ = 36 * (1 + ‖Q‖) * (1 / 2) := by ring
        _ ≤ 36 * (1 + ‖Q‖) * ‖1 + δ * q / w‖ :=
            mul_le_mul_of_nonneg_left hdenom_lo (by linarith [norm_nonneg Q])
    exact ⟨hpoly, hslit, hside_or, hw_lo, hw_hi, hspeed_w, hdenom_lo⟩
  -- 3-piece derivative and continuity gluing along [0, 1/3], [1/3, 2/3], [2/3, 1]
  have hnear_inv : ∀ p ∈ Hilbert16.AdditiveA.inverseActionRoom,
      ‖Hilbert16.AdditiveA.inverseAction p - p.2.2‖ ≤ ‖p.2.2‖ / 4 := by
    intro p hp
    have h16 := (Hilbert16.AdditiveA.inverseAction_spec.2 p hp).2.1
    calc ‖Hilbert16.AdditiveA.inverseAction p - p.2.2‖
        ≤ 16 * ‖p.2.1‖ * ‖p.2.2‖ := h16
      _ ≤ 16 * (1 / 64) * ‖p.2.2‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp.1.le (by norm_num)) (norm_nonneg _)
      _ = ‖p.2.2‖ / 4 := by ring
  have hpiece : ∀ (a b k : ℝ) (A₀ dA : ℂ),
      Icc a b ⊆ Icc (0 : ℝ) 1 →
      (∀ σ ∈ Icc a b,
        additiveBActionPath M_path q Q σ = A₀ + (smoothStep (3 * σ - k) : ℂ) * dA) →
      (∀ σ ∈ Icc a b,
        additiveBActionPathDeriv M_path q Q σ =
          (3 * smoothStepDeriv (3 * σ - k) : ℂ) * dA) →
      ContinuousOn (additiveBActionPathDeriv M_path q Q) (Icc a b) ∧
      ∀ τ ∈ Icc a b,
        HasDerivWithinAt (additiveBPassagePath M_path q δ Q)
          (additiveBPassagePathDeriv M_path q δ Q τ) (Icc a b) τ := by
    intro a b k A₀ dA hsub h_eq_act h_eq_der
    refine ⟨?_, ?_⟩
    · have hcont_model : Continuous (fun σ : ℝ =>
          (3 * smoothStepDeriv (3 * σ - k) : ℂ) * dA) := by
        unfold smoothStepDeriv
        fun_prop
      exact hcont_model.continuousOn.congr fun σ hσ => h_eq_der σ hσ
    · intro τ hτ
      let s₀ : ℝ := smoothStep (3 * τ - k)
      have hact_s₀ : A₀ + (s₀ : ℂ) * ((A₀ + dA) - A₀) = additiveBActionPath M_path q Q τ := by
        rw [add_sub_cancel_left, ← h_eq_act τ hτ]
      have hroom_s₀ :
          (q, δ, A₀ + (s₀ : ℂ) * ((A₀ + dA) - A₀)) ∈ Hilbert16.AdditiveA.inverseActionRoom := by
        rw [hact_s₀]
        exact (hact τ (hsub hτ)).2.2.2.2.1
      have hinv := (Hilbert16.AdditiveA.hasDerivAt_inverseAction
        Hilbert16.AdditiveA.inverseAction_spec.1
        (fun p hp => (Hilbert16.AdditiveA.inverseAction_spec.2 p hp).1)
        hnear_inv hroom_s₀).2
      have hlin : HasDerivAt (fun σ : ℝ => 3 * σ - k) 3 τ := by
        simpa using ((hasDerivAt_id τ).const_mul (3 : ℝ)).sub_const k
      have hstep_τ : HasDerivAt (smoothStep ∘ fun σ : ℝ => 3 * σ - k)
          (smoothStepDeriv (3 * τ - k) * 3) τ :=
        HasDerivAt.comp τ (hstep_deriv (3 * τ - k)) hlin
      have hcomp := (hinv.scomp τ hstep_τ).hasDerivWithinAt (s := Icc a b)
      have hfun_eq : ∀ σ ∈ Icc a b,
          additiveBPassagePath M_path q δ Q σ =
            Hilbert16.AdditiveA.inverseAction
              (q, δ, A₀ + (smoothStep (3 * σ - k) : ℂ) * ((A₀ + dA) - A₀)) := by
        intro σ hσ
        unfold additiveBPassagePath
        rw [add_sub_cancel_left, h_eq_act σ hσ]
      refine (hcomp.congr hfun_eq (hfun_eq τ hτ)).congr_deriv ?_
      rw [Complex.real_smul, hact_s₀, add_sub_cancel_left]
      unfold additiveBPassagePathDeriv additiveBPassagePath
      rw [h_eq_der τ hτ]
      push_cast
      ring
  let S_step : ℂ := (M_path : ℂ) * Complex.log Q
  have hp1 := hpiece 0 (1 / 3) 0 q S_step
    (fun σ hσ => ⟨hσ.1, by linarith [hσ.2]⟩)
    (fun σ hσ => by unfold additiveBActionPath; simp only [hσ.2, ↓reduceIte, sub_zero, S_step])
    (fun σ hσ => by
      unfold additiveBActionPathDeriv
      simp only [hσ.2, ↓reduceIte, sub_zero, S_step])
  have hp2 := hpiece (1 / 3) (2 / 3) 1 (q + S_step) (Q - q - 2 * S_step)
    (fun σ hσ => ⟨by linarith [hσ.1], by linarith [hσ.2]⟩)
    (fun σ hσ => by
      unfold additiveBActionPath
      split_ifs with h1 h2
      · have hσ_eq : σ = 1 / 3 := le_antisymm h1 hσ.1
        rw [hσ_eq]
        have c1 : (3 : ℝ) * (1 / 3) = 1 := by ring
        have c2 : (3 : ℝ) * (1 / 3) - 1 = 0 := by ring
        rw [c2, c1, hs1, hs0]
        push_cast; dsimp only [S_step]; ring
      · rfl
      · exfalso; exact h2 hσ.2)
    (fun σ hσ => by
      unfold additiveBActionPathDeriv
      split_ifs with h1 h2
      · have hσ_eq : σ = 1 / 3 := le_antisymm h1 hσ.1
        rw [hσ_eq]
        have c1 : (3 : ℝ) * (1 / 3) = 1 := by ring
        have c2 : (3 : ℝ) * (1 / 3) - 1 = 0 := by ring
        rw [c2, c1, hsd1, hsd0]
        push_cast; ring
      · rfl
      · exfalso; exact h2 hσ.2)
  have hp3 := hpiece (2 / 3) 1 2 (Q - S_step) S_step
    (fun σ hσ => ⟨by linarith [hσ.1], hσ.2⟩)
    (fun σ hσ => by
      unfold additiveBActionPath
      split_ifs with h1 h2
      · exfalso; linarith [hσ.1]
      · have hσ_eq : σ = 2 / 3 := le_antisymm h2 hσ.1
        rw [hσ_eq]
        have h31 : (3 : ℝ) * (2 / 3) - 1 = 1 := by ring
        have h32 : (3 : ℝ) * (2 / 3) - 2 = 0 := by ring
        rw [h31, h32, hs1, hs0]
        push_cast; dsimp only [S_step]; ring
      · rfl)
    (fun σ hσ => by
      unfold additiveBActionPathDeriv
      split_ifs with h1 h2
      · exfalso; linarith [hσ.1]
      · have hσ_eq : σ = 2 / 3 := le_antisymm h2 hσ.1
        rw [hσ_eq]
        have h31 : (3 : ℝ) * (2 / 3) - 1 = 1 := by ring
        have h32 : (3 : ℝ) * (2 / 3) - 2 = 0 := by ring
        rw [h31, h32, hsd1, hsd0]
        push_cast; ring
      · rfl)
  have hderiv_023 :=
    hasDerivWithinAt_Icc_glue_local (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 : ℝ) / 3 ≤ 2 / 3)
      hp1.2 hp2.2
  have hderiv_all :=
    hasDerivWithinAt_Icc_glue_local (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1)
      hderiv_023 hp3.2
  have hw_cont : ContinuousOn (additiveBPassagePath M_path q δ Q) (Icc 0 1) :=
    fun τ hτ => (hderiv_all τ hτ).continuousWithinAt
  have hA'_cont : ContinuousOn (additiveBActionPathDeriv M_path q Q) (Icc 0 1) :=
    continuousOn_Icc_glue_local (by norm_num : (0 : ℝ) ≤ 2 / 3) (by norm_num : (2 : ℝ) / 3 ≤ 1)
      (continuousOn_Icc_glue_local (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 : ℝ) / 3 ≤ 2 / 3)
        hp1.1 hp2.1)
      hp3.1
  have hw'_cont : ContinuousOn (additiveBPassagePathDeriv M_path q δ Q) (Icc 0 1) := by
    unfold additiveBPassagePathDeriv
    refine hA'_cont.div (continuousOn_const.add (continuousOn_const.div hw_cont ?_)) ?_
    · intro τ hτ
      have hw_lo := (hpt τ hτ).2.2.2.1
      exact norm_pos_iff.mp (lt_of_lt_of_le (half_pos hq_norm_pos) hw_lo)
    · intro τ hτ
      have hden_lo := (hpt τ hτ).2.2.2.2.2.2
      exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hden_lo)
  refine ⟨hw0, hw1, hp_act, hp_near, hw_cont, hw'_cont, fun τ hτ => ?_⟩
  obtain ⟨hp_poly, hp_slit, hp_side, hp_lo, hp_hi, hp_sp, _⟩ := hpt τ hτ
  exact ⟨hp_poly, hp_slit, hp_side, hp_lo, hp_hi, hp_sp, hderiv_all τ hτ⟩

private def dummyPowerBound (S : AdditiveBSpec) : ℕ :=
  Nat.ceil (passageMargin (additiveBRoomData S))

private def dummyRadiusExp (S : AdditiveBSpec) (K : ℕ) : ℕ :=
  dummyPowerBound S * (K + 1) + 1

private def driftMajorantConst {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  1 + ∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
    T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i)

private lemma driftMajorantConst_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < driftMajorantConst T K := by
  unfold driftMajorantConst
  have h : 0 ≤ ∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
      T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) :=
    Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun n _ =>
      mul_nonneg (mul_nonneg (T.majorant_nonnegative m n) (pow_nonneg T.fastRadius_positive.le _))
        (pow_nonneg T.fastRadius_positive.le _)
  linarith

private def dummyRadiusConst {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  min (1 / 8)
    (min (T.stateRadius / (128 * mixedMajorantConst T K))
      (T.stateRadius / (576 * driftMajorantConst T K))) /
    (2 : ℝ) ^ (dummyRadiusExp S K)

private lemma dummyRadiusConst_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < dummyRadiusConst T K := by
  unfold dummyRadiusConst
  have hm := mixedMajorantConst_pos T K
  have hd := driftMajorantConst_pos T K
  have hs := T.stateRadius_positive
  refine div_pos (lt_min (by norm_num) (lt_min (div_pos hs (by positivity))
    (div_pos hs (by positivity)))) (pow_pos (by norm_num) _)

def dummyRadius {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) : ℝ :=
  dummyRadiusConst T K / (1 + ‖Q‖) ^ (dummyRadiusExp S K)

private lemma dummyRadius_pos {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (Q : ℂ) :
    0 < dummyRadius T K Q := by
  unfold dummyRadius
  exact div_pos (dummyRadiusConst_pos T K) (pow_pos (by linarith [norm_nonneg Q]) _)

private lemma dummyRadius_scaled_bounds_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) {Q w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T K Q)) :
    let Λ := min (1 / 4)
      (min (T.stateRadius / (64 * mixedMajorantConst T K))
        (T.stateRadius / (288 * driftMajorantConst T K)))
    (2 * (1 + ‖Q‖)) ^ (dummyRadiusExp S K) * ‖w‖ ≤ Λ ∧
    (2 * (1 + ‖Q‖)) ^ (dummyPowerBound S) * ‖w‖ ≤ Λ ∧
    ‖w‖ ≤ 1 / 4 ∧
    (4 * mixedMajorantConst T K) * ((2 * (1 + ‖Q‖)) ^ (dummyPowerBound S) * ‖w‖) ≤
      T.stateRadius / 16 ∧
    (36 * driftMajorantConst T K) * ((2 * (1 + ‖Q‖)) ^ (dummyRadiusExp S K) * ‖w‖) ≤
      T.stateRadius / 8 := by
  intro Λ
  have hw_lt : ‖w‖ < 2 * dummyRadius T K Q := by simpa [Metric.mem_ball] using hw
  have h1Q_pos : 0 < 1 + ‖Q‖ := by linarith [norm_nonneg Q]
  have h2_1Q_ge1 : 1 ≤ 2 * (1 + ‖Q‖) := by linarith [norm_nonneg Q]
  have hΛ_eq : (2 * (1 + ‖Q‖)) ^ (dummyRadiusExp S K) * (2 * dummyRadius T K Q) = Λ := by
    unfold dummyRadius dummyRadiusConst Λ
    rw [mul_pow]
    have hpow2_ne : ((2 : ℝ) ^ (dummyRadiusExp S K)) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hpowQ_ne : ((1 + ‖Q‖) ^ (dummyRadiusExp S K)) ≠ 0 := pow_ne_zero _ h1Q_pos.ne'
    have hmin_two :
        2 * min (1 / 8)
          (min (T.stateRadius / (128 * mixedMajorantConst T K))
            (T.stateRadius / (576 * driftMajorantConst T K))) =
        min (1 / 4)
          (min (T.stateRadius / (64 * mixedMajorantConst T K))
            (T.stateRadius / (288 * driftMajorantConst T K))) := by
      rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      · norm_num
      · congr 1 <;> ring
    calc (2 : ℝ) ^ dummyRadiusExp S K * (1 + ‖Q‖) ^ dummyRadiusExp S K *
          (2 * (min (1 / 8)
            (min (T.stateRadius / (128 * mixedMajorantConst T K))
              (T.stateRadius / (576 * driftMajorantConst T K))) /
            (2 : ℝ) ^ dummyRadiusExp S K / (1 + ‖Q‖) ^ dummyRadiusExp S K))
        = 2 * min (1 / 8)
            (min (T.stateRadius / (128 * mixedMajorantConst T K))
              (T.stateRadius / (576 * driftMajorantConst T K))) := by
          field_simp [hpow2_ne, hpowQ_ne]
      _ = _ := hmin_two
  have h1 : (2 * (1 + ‖Q‖)) ^ (dummyRadiusExp S K) * ‖w‖ ≤ Λ := by
    rw [← hΛ_eq]
    exact mul_le_mul_of_nonneg_left hw_lt.le (by positivity)
  have hexp_le : dummyPowerBound S ≤ dummyRadiusExp S K := by
    unfold dummyRadiusExp
    nlinarith
  have h2 : (2 * (1 + ‖Q‖)) ^ (dummyPowerBound S) * ‖w‖ ≤ Λ :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h2_1Q_ge1 hexp_le) (norm_nonneg w)).trans h1
  have hΛ_14 : Λ ≤ 1 / 4 := min_le_left _ _
  have hΛ_mix : Λ ≤ T.stateRadius / (64 * mixedMajorantConst T K) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hΛ_dr : Λ ≤ T.stateRadius / (288 * driftMajorantConst T K) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hw_le : ‖w‖ ≤ (2 * (1 + ‖Q‖)) ^ (dummyPowerBound S) * ‖w‖ := by
    have hp1 : 1 ≤ (2 * (1 + ‖Q‖)) ^ (dummyPowerBound S) := one_le_pow₀ h2_1Q_ge1
    nlinarith [norm_nonneg w]
  have hm_pos := mixedMajorantConst_pos T K
  have hd_pos := driftMajorantConst_pos T K
  have hmix_mul : (4 * mixedMajorantConst T K) * Λ ≤ T.stateRadius / 16 := by
    have h64 : 0 < 64 * mixedMajorantConst T K := by positivity
    have := (le_div_iff₀ h64).mp hΛ_mix
    linarith
  have hdr_mul : (36 * driftMajorantConst T K) * Λ ≤ T.stateRadius / 8 := by
    have h288 : 0 < 288 * driftMajorantConst T K := by positivity
    have := (le_div_iff₀ h288).mp hΛ_dr
    linarith
  exact ⟨h1, h2, hw_le.trans (h2.trans hΛ_14),
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans hmix_mul,
    (mul_le_mul_of_nonneg_left h1 (by positivity)).trans hdr_mul⟩

private lemma ceil_fastPower_le_dummyPowerBound_local (S : AdditiveBSpec) :
    (∀ j : Fin S.left.count, Nat.ceil |((S.leftPower j : ℚ) : ℝ)| ≤ dummyPowerBound S) ∧
    (∀ j : Fin S.right.count, Nat.ceil |((S.rightPower j : ℚ) : ℝ)| ≤ dummyPowerBound S) := by
  refine ⟨fun j => Nat.ceil_mono ?_, fun j => Nat.ceil_mono ?_⟩
  · unfold passageMargin additiveBRoomData
    dsimp only
    have h1 : |((S.leftPower j : ℚ) : ℝ)| ≤ ∑ l, |((S.leftPower l : ℚ) : ℝ)| :=
      Finset.single_le_sum (f := fun l : Fin S.left.count => |((S.leftPower l : ℚ) : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h2 : 0 ≤ ∑ l, |((S.rightPower l : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · unfold passageMargin additiveBRoomData
    dsimp only
    have h1 : 0 ≤ ∑ l, |((S.leftPower l : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : |((S.rightPower j : ℚ) : ℝ)| ≤ ∑ l, |((S.rightPower l : ℚ) : ℝ)| :=
      Finset.single_le_sum (f := fun l : Fin S.right.count => |((S.rightPower l : ℚ) : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    linarith

private lemma dummyFastProfiles_bounds_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ)
    {q Q w_path p : ℂ} (hq3 : 3 < ‖q‖) (hqQ : 3 * ‖q‖ < ‖Q‖)
    (hw_lo : ‖q‖ / 2 ≤ ‖w_path‖) (hw_hi : ‖w_path‖ ≤ 2 * ‖Q‖)
    (hp_near : ‖p - Q‖ ≤ ‖Q‖ / 64)
    {e : ComplexSpace S.left.count} {d : ComplexSpace S.right.count}
    (he : ‖e‖ < T.fastRadius) (hd : ‖d‖ < T.fastRadius)
    (hd_out : ‖d‖ * roomOuterRightFactor (additiveBRoomData S) < T.fastRadius) :
    AnalyticOnNhd ℂ (fun w => dummyInnerRightProfiles S q Q d w) Set.univ ∧
    AnalyticOnNhd ℂ (fun w => dummyOuterLeftProfiles S q p e w) Set.univ ∧
    ‖dummyOuterRightProfiles S Q w_path d‖ ≤
      T.fastRadius * (2 * (1 + ‖Q‖)) ^ (dummyPowerBound S) ∧
    ‖dummyOuterRightProfiles S Q p d‖ < T.fastRadius ∧
    ∀ w ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T K Q),
      ‖dummyInnerRightProfiles S q Q d w‖ ≤ T.fastRadius / 4 ∧
      (4 * mixedMajorantConst T K / T.fastRadius) *
        ‖dummyInnerRightProfiles S q Q d w‖ ≤ T.stateRadius / 16 ∧
      ‖dummyOuterLeftProfiles S q w_path e w‖ ≤
        T.fastRadius * (2 * (1 + ‖Q‖)) ^ (dummyPowerBound S) * ‖w‖ ∧
      ‖dummyOuterLeftProfiles S q p e w‖ ≤ T.fastRadius / 4 ∧
      (4 * mixedMajorantConst T K / T.fastRadius) *
        ‖dummyOuterLeftProfiles S q p e w‖ ≤ T.stateRadius / 16 := by
  obtain ⟨hceil_L, hceil_R⟩ := ceil_fastPower_le_dummyPowerBound_local S
  have hfast_pos : 0 < T.fastRadius := T.fastRadius_positive
  have hq_ne : q ≠ 0 := norm_pos_iff.mp (by linarith)
  have hQ_pos : 0 < ‖Q‖ := by linarith
  have hQ_ne : Q ≠ 0 := norm_pos_iff.mp hQ_pos
  have hw_pos : 0 < ‖w_path‖ := by linarith
  have hw_ne : w_path ≠ 0 := norm_pos_iff.mp hw_pos
  have hp_lo : 63 / 64 * ‖Q‖ ≤ ‖p‖ := by
    have h := norm_sub_norm_le Q p
    rw [norm_sub_rev] at h
    linarith
  have hp_hi : ‖p‖ ≤ 65 / 64 * ‖Q‖ := by
    have h := norm_sub_norm_le p Q
    linarith
  have hp_pos : 0 < ‖p‖ := by linarith
  have hp_ne : p ≠ 0 := norm_pos_iff.mp hp_pos
  let B := 2 * (1 + ‖Q‖)
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg Q]
  have han_in : AnalyticOnNhd ℂ (fun w => dummyInnerRightProfiles S q Q d w) Set.univ := by
    intro w _
    rw [analyticAt_pi_iff]
    intro j
    unfold dummyInnerRightProfiles
    exact analyticAt_const.mul (analyticAt_id.pow _)
  have han_out : AnalyticOnNhd ℂ (fun w => dummyOuterLeftProfiles S q p e w) Set.univ := by
    intro w _
    rw [analyticAt_pi_iff]
    intro j
    unfold dummyOuterLeftProfiles
    exact analyticAt_const.mul (analyticAt_id.pow _)
  have hR_path : ‖dummyOuterRightProfiles S Q w_path d‖ ≤
      T.fastRadius * B ^ (dummyPowerBound S) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    unfold dummyOuterRightProfiles
    rw [norm_mul]
    have hexp := (norm_exp_rat_mul_log_sub_le_local hw_ne hQ_ne hB1
      (by dsimp [B]; nlinarith) (by dsimp [B]; nlinarith) (S.rightPower j)).trans
      (pow_le_pow_right₀ hB1 (hceil_R j))
    exact mul_le_mul ((norm_le_pi_norm d j).trans hd.le) hexp (norm_nonneg _)
      T.fastRadius_positive.le
  have hR_end : ‖dummyOuterRightProfiles S Q p d‖ < T.fastRadius := by
    have hle : ‖dummyOuterRightProfiles S Q p d‖ ≤
        ‖d‖ * roomOuterRightFactor (additiveBRoomData S) := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg d)
        (by linarith [(roomFactors_pos (additiveBRoomData S)).2.2.1]))).mpr fun j => ?_
      unfold dummyOuterRightProfiles
      rw [norm_mul]
      let νj : ℝ := ((S.rightPower j : ℚ) : ℝ)
      have hexp_re : (((S.rightPower j : ℚ) : ℂ) * (Complex.log p - Complex.log Q)).re =
          νj * (Real.log ‖p‖ - Real.log ‖Q‖) := by
        simp [νj, Complex.mul_re, Complex.sub_re, Complex.log_re]
      have hlog1 : Real.log ‖p‖ - Real.log ‖Q‖ ≤ Real.log 2 := by
        have h := Real.log_le_log hp_pos (by linarith : ‖p‖ ≤ 2 * ‖Q‖)
        rw [Real.log_mul (by norm_num) hQ_pos.ne'] at h
        linarith
      have hlog2 : Real.log ‖Q‖ - Real.log ‖p‖ ≤ Real.log 2 := by
        have h := Real.log_le_log hQ_pos (by linarith : ‖Q‖ ≤ 2 * ‖p‖)
        rw [Real.log_mul (by norm_num) hp_pos.ne'] at h
        linarith
      have habs : |Real.log ‖p‖ - Real.log ‖Q‖| ≤ Real.log 2 := abs_le.mpr ⟨by linarith, hlog1⟩
      have hexp_le : ‖Complex.exp (((S.rightPower j : ℚ) : ℂ) * (Complex.log p - Complex.log Q))‖ ≤
          roomOuterRightFactor (additiveBRoomData S) := by
        rw [Complex.norm_exp, hexp_re]
        have hprod : νj * (Real.log ‖p‖ - Real.log ‖Q‖) ≤ Real.log (Real.rpow 2 |νj|) := by
          change νj * (Real.log ‖p‖ - Real.log ‖Q‖) ≤ Real.log ((2 : ℝ) ^ |νj|)
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
            Real.log_exp, mul_comm (Real.log 2)]
          exact (le_abs_self _).trans ((abs_mul _ _).le.trans
            (mul_le_mul_of_nonneg_left habs (abs_nonneg _)))
        have h1 : Real.exp (νj * (Real.log ‖p‖ - Real.log ‖Q‖)) ≤ Real.rpow 2 |νj| :=
          (Real.exp_le_exp.mpr hprod).trans_eq (Real.exp_log (Real.rpow_pos_of_pos (by norm_num) _))
        have h2 : Real.rpow 2 |νj| ≤ roomOuterRightFactor (additiveBRoomData S) := by
          unfold roomOuterRightFactor additiveBRoomData
          dsimp only
          have hs : Real.rpow 2 |νj| ≤
              ∑ l : Fin S.right.count, Real.rpow 2 |((S.rightPower l : ℚ) : ℝ)| :=
            Finset.single_le_sum
              (f := fun l : Fin S.right.count => Real.rpow 2 |((S.rightPower l : ℚ) : ℝ)|)
              (fun _ _ => Real.rpow_nonneg (by norm_num) _) (Finset.mem_univ j)
          linarith
        exact h1.trans h2
      exact mul_le_mul (norm_le_pi_norm d j) hexp_le (norm_nonneg _) (norm_nonneg d)
    exact lt_of_le_of_lt hle hd_out
  refine ⟨han_in, han_out, hR_path, hR_end, fun w hw => ?_⟩
  obtain ⟨_, hpow_B, hw_14, hmix_bd, _⟩ := dummyRadius_scaled_bounds_local T K hw
  have hw_le1 : ‖w‖ ≤ 1 := by linarith
  have hL_gen : ∀ u : ℂ, ‖q‖ / 2 ≤ ‖u‖ → ‖u‖ ≤ 2 * ‖Q‖ →
      ‖dummyOuterLeftProfiles S q u e w‖ ≤ T.fastRadius * B ^ (dummyPowerBound S) * ‖w‖ := by
    intro u hu_lo hu_hi
    have hu_pos : 0 < ‖u‖ := by linarith
    have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    unfold dummyOuterLeftProfiles
    rw [norm_mul, norm_mul, norm_pow]
    have hexp := (norm_exp_rat_mul_log_sub_le_local hu_ne hq_ne hB1
      (by dsimp [B]; nlinarith) (by dsimp [B]; nlinarith) (S.leftPower j)).trans
      (pow_le_pow_right₀ hB1 (hceil_L j))
    have hw_pow : ‖w‖ ^ S.left.weight j ≤ ‖w‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg w) hw_le1 (S.left.positive j)
    exact mul_le_mul
      (mul_le_mul ((norm_le_pi_norm e j).trans he.le) hexp (norm_nonneg _) T.fastRadius_positive.le)
      hw_pow (by positivity) (by positivity)
  have h_in_raw : ‖dummyInnerRightProfiles S q Q d w‖ ≤
      T.fastRadius * B ^ (dummyPowerBound S) * ‖w‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
    unfold dummyInnerRightProfiles
    rw [norm_mul, norm_mul, norm_pow]
    have hexp := (norm_exp_rat_mul_log_sub_le_local hq_ne hQ_ne hB1
      (by dsimp [B]; nlinarith) (by dsimp [B]; nlinarith) (S.rightPower j)).trans
      (pow_le_pow_right₀ hB1 (hceil_R j))
    have hw_pow : ‖w‖ ^ S.right.weight j ≤ ‖w‖ := by
      simpa using pow_le_pow_of_le_one (norm_nonneg w) hw_le1 (S.right.positive j)
    exact mul_le_mul
      (mul_le_mul ((norm_le_pi_norm d j).trans hd.le) hexp (norm_nonneg _) T.fastRadius_positive.le)
      hw_pow (by positivity) (by positivity)
  have hB_w_14 : B ^ (dummyPowerBound S) * ‖w‖ ≤ 1 / 4 := by
    have hm := mixedMajorantConst_pos T K
    have := hpow_B.trans (min_le_left _ _)
    exact this
  have h_in_14 : ‖dummyInnerRightProfiles S q Q d w‖ ≤ T.fastRadius / 4 :=
    h_in_raw.trans (by
      have := mul_le_mul_of_nonneg_left hB_w_14 T.fastRadius_positive.le
      linarith)
  have h_out_p_raw : ‖dummyOuterLeftProfiles S q p e w‖ ≤
      T.fastRadius * B ^ (dummyPowerBound S) * ‖w‖ :=
    hL_gen p (by linarith) (by linarith)
  have h_out_14 : ‖dummyOuterLeftProfiles S q p e w‖ ≤ T.fastRadius / 4 :=
    h_out_p_raw.trans (by
      have := mul_le_mul_of_nonneg_left hB_w_14 T.fastRadius_positive.le
      linarith)
  have h_in_mix : (4 * mixedMajorantConst T K / T.fastRadius) *
      ‖dummyInnerRightProfiles S q Q d w‖ ≤ T.stateRadius / 16 := by
    have hpos_r := T.fastRadius_positive
    have hm := mixedMajorantConst_pos T K
    calc (4 * mixedMajorantConst T K / T.fastRadius) * ‖dummyInnerRightProfiles S q Q d w‖
        ≤ (4 * mixedMajorantConst T K / T.fastRadius) *
            (T.fastRadius * (B ^ dummyPowerBound S * ‖w‖)) :=
          mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using h_in_raw) (by positivity)
      _ = (4 * mixedMajorantConst T K) * (B ^ dummyPowerBound S * ‖w‖) := by
          field_simp [hpos_r.ne']
      _ ≤ T.stateRadius / 16 := hmix_bd
  have h_out_mix : (4 * mixedMajorantConst T K / T.fastRadius) *
      ‖dummyOuterLeftProfiles S q p e w‖ ≤ T.stateRadius / 16 := by
    have hpos_r := T.fastRadius_positive
    have hm := mixedMajorantConst_pos T K
    calc (4 * mixedMajorantConst T K / T.fastRadius) * ‖dummyOuterLeftProfiles S q p e w‖
        ≤ (4 * mixedMajorantConst T K / T.fastRadius) *
            (T.fastRadius * (B ^ dummyPowerBound S * ‖w‖)) :=
          mul_le_mul_of_nonneg_left (by simpa [mul_assoc] using h_out_p_raw) (by positivity)
      _ = (4 * mixedMajorantConst T K) * (B ^ dummyPowerBound S * ‖w‖) := by
          field_simp [hpos_r.ne']
      _ ≤ T.stateRadius / 16 := hmix_bd
  exact ⟨h_in_14, h_in_mix, hL_gen w_path hw_lo hw_hi, h_out_14, h_out_mix⟩

private lemma dummyTruncatedDrift_bound_and_lip_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {R : ℝ}
    {q Q : ℂ} {y : AdditiveBBoundedPoint S}
    (hq_th : T.geometry.threshold < ‖q‖) (hqR : 4 * ‖q‖ < 16 * R)
    (hq3 : 3 < ‖q‖) (hqQ : 3 * ‖q‖ < ‖Q‖)
    (he : ‖y.2.2.1‖ < T.fastRadius) (hd : ‖y.2.2.2.1‖ < T.fastRadius)
    {w_path w_deriv : ℝ → ℂ}
    (hw_cont : ContinuousOn w_path (Icc (0 : ℝ) 1))
    (hw'_cont : ContinuousOn w_deriv (Icc (0 : ℝ) 1))
    (hw_slit : ∀ τ ∈ Icc (0 : ℝ) 1, w_path τ ∈ Complex.slitPlane)
    (hw_lo : ∀ τ ∈ Icc (0 : ℝ) 1, ‖q‖ / 2 ≤ ‖w_path τ‖)
    (hw_hi : ∀ τ ∈ Icc (0 : ℝ) 1, ‖w_path τ‖ ≤ 2 * ‖Q‖)
    (hw_sp : ∀ τ ∈ Icc (0 : ℝ) 1, ‖w_deriv τ‖ ≤ 36 * (1 + ‖Q‖))
    (hdom : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
      passageLateralPoint S q Q (w_path τ) y u ∈
        additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
          T.stateRadius upper ‖q‖ (16 * R)) :
    let U := Metric.ball (0 : ℂ) (2 * dummyRadius T K Q)
    let K_drift : ℂ → ℝ → ℂ → ℂ := fun w τ u =>
      w_deriv τ * dummyTruncatedDrift T K upper ‖q‖ (16 * R) q Q (w_path τ) y w u
    ContinuousOn (fun x : ℂ × ℝ × ℂ => K_drift x.1 x.2.1 x.2.2)
      (U ×ˢ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (S.stateCenter : ℂ) (T.stateRadius / 2)) ∧
    (∀ τ ∈ Icc (0 : ℝ) 1,
      AnalyticOnNhd ℂ (fun pz : ℂ × ℂ => K_drift pz.1 τ pz.2)
        (U ×ˢ Metric.ball (S.stateCenter : ℂ) (3 / 4 * T.stateRadius))) ∧
    (∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
      ‖K_drift w τ u‖ ≤ T.stateRadius / 8) ∧
    (∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1,
      ∀ u₁ ∈ Metric.closedBall (S.stateCenter : ℂ) (T.stateRadius / 2),
      ∀ u₂ ∈ Metric.closedBall (S.stateCenter : ℂ) (T.stateRadius / 2),
        ‖K_drift w τ u₁ - K_drift w τ u₂‖ ≤ (1 / 2) * ‖u₁ - u₂‖) := by
  intro U K_drift
  let c : ℂ := S.stateCenter
  have hfast_pos : 0 < T.fastRadius := T.fastRadius_positive
  -- 1. Joint continuity on U ×ˢ Icc 0 1 ×ˢ closedBall c (T.stateRadius / 2)
  have hlog_cont : ContinuousOn (fun τ : ℝ => Complex.log (w_path τ)) (Icc (0 : ℝ) 1) := fun τ hτ =>
    (Complex.hasDerivAt_log (hw_slit τ hτ)).continuousAt.comp_continuousWithinAt (hw_cont τ hτ)
  have hK_cont : ContinuousOn (fun x : ℂ × ℝ × ℂ => K_drift x.1 x.2.1 x.2.2)
      (U ×ˢ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall c (T.stateRadius / 2)) := by
    refine (hw'_cont.comp (continuousOn_fst.comp continuousOn_snd (fun _ hx => hx.2))
      (fun _ hx => hx.2.1)).mul ?_
    unfold dummyTruncatedDrift truncatedDrift
    refine continuousOn_finsetSum _ fun m _ => continuousOn_finsetSum _ fun n _ => ?_
    have hlat_cont : ContinuousOn
        (fun x : ℂ × ℝ × ℂ => passageLateralPoint S q Q (w_path x.2.1) y x.2.2)
        (U ×ˢ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall c (T.stateRadius / 2)) := by
      unfold passageLateralPoint
      exact continuousOn_const.prodMk ((hw_cont.comp
        (continuousOn_fst.comp continuousOn_snd (fun _ hx => hx.2))
        (fun _ hx => hx.2.1)).prodMk continuousOn_const) |>.prodMk
        (continuousOn_snd.comp continuousOn_snd (fun _ hx => hx.2))
    have hcoeff_cont : ContinuousOn
        (fun x : ℂ × ℝ × ℂ => T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n)
          (passageLateralPoint S q Q (w_path x.2.1) y x.2.2))
        (U ×ˢ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall c (T.stateRadius / 2)) := by
      refine (T.drift_analytic upper ‖q‖ (16 * R) (Fin.append m n) hq_th hqR).continuousOn.comp
        hlat_cont fun x hx => hdom x.2.1 hx.2.1 x.2.2 ?_
      have hdist : ‖x.2.2 - c‖ ≤ T.stateRadius / 2 := by
        simpa [c, Metric.mem_closedBall, dist_eq_norm] using hx.2.2
      linarith [T.stateRadius_positive]
    have hmonL_cont : ContinuousOn
        (fun x : ℂ × ℝ × ℂ => fastMonomial (dummyOuterLeftProfiles S q (w_path x.2.1) y.2.2.1 x.1) m)
        (U ×ˢ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall c (T.stateRadius / 2)) := by
      unfold fastMonomial dummyOuterLeftProfiles
      refine continuousOn_finsetProd _ fun j _ => ContinuousOn.pow ?_ (m j)
      refine (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul ((hlog_cont.comp
          (continuousOn_fst.comp continuousOn_snd (fun _ hx => hx.2))
          (fun _ hx => hx.2.1)).sub continuousOn_const)))).mul
        (continuousOn_fst.pow _)
    have hmonR_cont : ContinuousOn
        (fun x : ℂ × ℝ × ℂ => fastMonomial (dummyOuterRightProfiles S Q (w_path x.2.1) y.2.2.2.1) n)
        (U ×ˢ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall c (T.stateRadius / 2)) := by
      unfold fastMonomial dummyOuterRightProfiles
      refine continuousOn_finsetProd _ fun j _ => ContinuousOn.pow ?_ (n j)
      exact continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul ((hlog_cont.comp
          (continuousOn_fst.comp continuousOn_snd (fun _ hx => hx.2))
          (fun _ hx => hx.2.1)).sub continuousOn_const)))
    exact (hcoeff_cont.mul hmonL_cont).mul hmonR_cont
  -- 2. Analyticity in (w, u) for fixed τ ∈ Icc 0 1
  have hK_an : ∀ τ ∈ Icc (0 : ℝ) 1,
      AnalyticOnNhd ℂ (fun pz : ℂ × ℂ => K_drift pz.1 τ pz.2)
        (U ×ˢ Metric.ball c (3 / 4 * T.stateRadius)) := by
    intro τ hτ pz ⟨hp, hz⟩
    have hz_lt : ‖pz.2 - c‖ < T.stateRadius := by
      have hz' : ‖pz.2 - c‖ < 3 / 4 * T.stateRadius := by
        simpa [c, Metric.mem_ball, dist_eq_norm] using hz
      linarith [T.stateRadius_positive]
    refine analyticAt_const.mul ?_
    unfold dummyTruncatedDrift truncatedDrift
    refine analyticAt_finset_sum _ fun m _ => analyticAt_finset_sum _ fun n _ => ?_
    let latMap : ℂ × ℂ → AdditiveBPoint S :=
      fun wu => passageLateralPoint S q Q (w_path τ) y wu.2
    have hlat_an : AnalyticAt ℂ latMap pz := by
      dsimp [latMap, passageLateralPoint]
      exact analyticAt_const.prod ((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt pz)
    have hcoeff_an : AnalyticAt ℂ
        (fun wu : ℂ × ℂ => T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n) (latMap wu)) pz :=
      (T.drift_analytic upper ‖q‖ (16 * R) (Fin.append m n) hq_th hqR (latMap pz)
        (hdom τ hτ pz.2 hz_lt)).comp hlat_an
    have hL_an : AnalyticAt ℂ
        (fun wu : ℂ × ℂ => dummyOuterLeftProfiles S q (w_path τ) y.2.2.1 wu.1) pz := by
      rw [analyticAt_pi_iff]
      intro j
      unfold dummyOuterLeftProfiles
      exact analyticAt_const.mul (((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt pz).pow _)
    exact (hcoeff_an.mul (analyticAt_fastMonomial hL_an m)).mul analyticAt_const
  -- 3. Norm bound ≤ T.stateRadius / 8 on U × Icc 0 1 × ball c T.stateRadius
  obtain ⟨hceil_L, hceil_R⟩ := ceil_fastPower_le_dummyPowerBound_local S
  have hq_ne : q ≠ 0 := norm_pos_iff.mp (by linarith)
  have hQ_pos : 0 < ‖Q‖ := by linarith
  have hQ_ne : Q ≠ 0 := norm_pos_iff.mp hQ_pos
  let B := 2 * (1 + ‖Q‖)
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg Q]
  have hK_bd : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u : ℂ, ‖u - c‖ < T.stateRadius →
      ‖K_drift w τ u‖ ≤ T.stateRadius / 8 := by
    intro w hw τ hτ u hu
    obtain ⟨_, hpow_B, hw_14, _, hdr_bd⟩ := dummyRadius_scaled_bounds_local T K hw
    have hw_le1 : ‖w‖ ≤ 1 := by linarith
    have hBw_le1 : B ^ (dummyPowerBound S) * ‖w‖ ≤ 1 :=
      (hpow_B.trans (min_le_left _ _)).trans (by norm_num)
    have hwp_pos : 0 < ‖w_path τ‖ := lt_of_lt_of_le (by linarith) (hw_lo τ hτ)
    have hwp_ne : w_path τ ≠ 0 := norm_pos_iff.mp hwp_pos
    have hE_bd : ‖dummyOuterLeftProfiles S q (w_path τ) y.2.2.1 w‖ ≤
        T.fastRadius * (B ^ (dummyPowerBound S) * ‖w‖) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      unfold dummyOuterLeftProfiles
      rw [norm_mul, norm_mul, norm_pow]
      have hexp := (norm_exp_rat_mul_log_sub_le_local hwp_ne hq_ne hB1
        (by dsimp [B]; nlinarith [hw_hi τ hτ]) (by dsimp [B]; nlinarith [hw_lo τ hτ])
        (S.leftPower j)).trans (pow_le_pow_right₀ hB1 (hceil_L j))
      have hw_pow : ‖w‖ ^ S.left.weight j ≤ ‖w‖ := by
        simpa using pow_le_pow_of_le_one (norm_nonneg w) hw_le1 (S.left.positive j)
      have := mul_le_mul
        (mul_le_mul ((norm_le_pi_norm y.2.2.1 j).trans he.le) hexp (norm_nonneg _)
          T.fastRadius_positive.le)
        hw_pow (by positivity) (by positivity)
      linarith
    have hH_bd : ‖dummyOuterRightProfiles S Q (w_path τ) y.2.2.2.1‖ ≤
        T.fastRadius * B ^ (dummyPowerBound S) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      unfold dummyOuterRightProfiles
      rw [norm_mul]
      have hexp := (norm_exp_rat_mul_log_sub_le_local hwp_ne hQ_ne hB1
        (by dsimp [B]; nlinarith [hw_hi τ hτ]) (by dsimp [B]; nlinarith [hw_lo τ hτ])
        (S.rightPower j)).trans (pow_le_pow_right₀ hB1 (hceil_R j))
      exact mul_le_mul ((norm_le_pi_norm y.2.2.2.1 j).trans hd.le) hexp (norm_nonneg _)
        T.fastRadius_positive.le
    have hdrift_norm :
        ‖dummyTruncatedDrift T K upper ‖q‖ (16 * R) q Q (w_path τ) y w u‖ ≤
          driftMajorantConst T K * (B ^ (dummyPowerBound S * (K + 1)) * ‖w‖) := by
      unfold dummyTruncatedDrift truncatedDrift
      have hsum_le :
          ‖∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
            T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n)
              (passageLateralPoint S q Q (w_path τ) y u) *
            fastMonomial (dummyOuterLeftProfiles S q (w_path τ) y.2.2.1 w) m *
            fastMonomial (dummyOuterRightProfiles S Q (w_path τ) y.2.2.2.1) n‖ ≤
          ∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
            (T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i)) *
              (B ^ (dummyPowerBound S * (K + 1)) * ‖w‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_))
        by_cases hm0 : m = 0
        · subst hm0
          have h0_ch : additiveLeftCharge S (Fin.append (0 : Fin S.left.count → ℕ) n) = 0 := by
            rw [additiveLeftCharge_append, (additiveLeftSideCharge_eq_zero_iff S 0).mpr rfl]
          have hzero := T.drift_support upper ‖q‖ (16 * R) (Fin.append 0 n)
            (passageLateralPoint S q Q (w_path τ) y u) (Or.inl h0_ch)
          rw [hzero]
          simp only [zero_mul, norm_zero]
          exact mul_nonneg
            (mul_nonneg (mul_nonneg (T.majorant_nonnegative 0 n)
              (pow_nonneg T.fastRadius_positive.le _)) (pow_nonneg T.fastRadius_positive.le _))
            (by positivity)
        · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hm0
          have hm_pos : 1 ≤ ∑ i, m i := by
            have h1 : 1 ≤ m i₀ := Nat.one_le_iff_ne_zero.mpr hi₀
            exact h1.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀))
          have hn_le_K : ∑ i, n i ≤ K := by
            have hle : ∑ i, n i ≤ additiveRightSideCharge S n :=
              Finset.sum_le_sum fun i _ => by
                simpa using Nat.mul_le_mul_right (n i) (S.right.positive i)
            exact hle.trans ((mem_boundedRightIndices_iff S K n).mp hn)
          have hmaj : ‖T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n)
              (passageLateralPoint S q Q (w_path τ) y u)‖ ≤ T.majorant m n := by
            linarith [T.majorizes upper ‖q‖ (16 * R) m n
              (passageLateralPoint S q Q (w_path τ) y u) hq_th hqR (hdom τ hτ u hu),
              norm_nonneg (T.transformCoefficient upper ‖q‖ (16 * R) (Fin.append m n)
                (passageLateralPoint S q Q (w_path τ) y u))]
          have hmonE : ‖fastMonomial (dummyOuterLeftProfiles S q (w_path τ) y.2.2.1 w) m‖ ≤
              T.fastRadius ^ (∑ i, m i) * (B ^ (dummyPowerBound S) * ‖w‖) := by
            calc ‖fastMonomial (dummyOuterLeftProfiles S q (w_path τ) y.2.2.1 w) m‖
                ≤ (T.fastRadius * (B ^ (dummyPowerBound S) * ‖w‖)) ^ (∑ i, m i) :=
                  (fastMonomial_norm_le_local _ m).trans
                    (pow_le_pow_left₀ (norm_nonneg _) hE_bd _)
              _ = T.fastRadius ^ (∑ i, m i) * (B ^ (dummyPowerBound S) * ‖w‖) ^ (∑ i, m i) :=
                  mul_pow _ _ _
              _ ≤ T.fastRadius ^ (∑ i, m i) * (B ^ (dummyPowerBound S) * ‖w‖) :=
                  mul_le_mul_of_nonneg_left
                    (by simpa using pow_le_pow_of_le_one (by positivity) hBw_le1 hm_pos)
                    (pow_nonneg T.fastRadius_positive.le _)
          have hmonH : ‖fastMonomial (dummyOuterRightProfiles S Q (w_path τ) y.2.2.2.1) n‖ ≤
              T.fastRadius ^ (∑ i, n i) * B ^ (dummyPowerBound S * K) := by
            have hBK : (B ^ (dummyPowerBound S)) ^ (∑ i, n i) ≤ B ^ (dummyPowerBound S * K) := by
              rw [← pow_mul]
              exact pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left _ hn_le_K)
            calc ‖fastMonomial (dummyOuterRightProfiles S Q (w_path τ) y.2.2.2.1) n‖
                ≤ (T.fastRadius * B ^ (dummyPowerBound S)) ^ (∑ i, n i) :=
                  (fastMonomial_norm_le_local _ n).trans
                    (pow_le_pow_left₀ (norm_nonneg _) hH_bd _)
              _ = T.fastRadius ^ (∑ i, n i) * (B ^ (dummyPowerBound S)) ^ (∑ i, n i) :=
                  mul_pow _ _ _
              _ ≤ T.fastRadius ^ (∑ i, n i) * B ^ (dummyPowerBound S * K) :=
                  mul_le_mul_of_nonneg_left hBK (pow_nonneg T.fastRadius_positive.le _)
          rw [norm_mul, norm_mul]
          have hprod := mul_le_mul
            (mul_le_mul hmaj hmonE (norm_nonneg _) (T.majorant_nonnegative m n))
            hmonH (norm_nonneg _) (mul_nonneg (T.majorant_nonnegative m n) (by positivity))
          have hpow_merge : B ^ (dummyPowerBound S) * B ^ (dummyPowerBound S * K) =
              B ^ (dummyPowerBound S * (K + 1)) := by
            rw [← pow_add]
            congr 1
            ring
          calc ‖T.driftCoefficient upper ‖q‖ (16 * R) (Fin.append m n)
                (passageLateralPoint S q Q (w_path τ) y u)‖ *
              ‖fastMonomial (dummyOuterLeftProfiles S q (w_path τ) y.2.2.1 w) m‖ *
              ‖fastMonomial (dummyOuterRightProfiles S Q (w_path τ) y.2.2.2.1) n‖
              ≤ T.majorant m n *
                (T.fastRadius ^ (∑ i, m i) * (B ^ (dummyPowerBound S) * ‖w‖)) *
                (T.fastRadius ^ (∑ i, n i) * B ^ (dummyPowerBound S * K)) := hprod
            _ = (T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i)) *
                ((B ^ (dummyPowerBound S) * B ^ (dummyPowerBound S * K)) * ‖w‖) := by ring
            _ = (T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i)) *
                (B ^ (dummyPowerBound S * (K + 1)) * ‖w‖) := by rw [hpow_merge]
      have hfactor :
          (∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
            (T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i)) *
              (B ^ (dummyPowerBound S * (K + 1)) * ‖w‖)) ≤
          driftMajorantConst T K * (B ^ (dummyPowerBound S * (K + 1)) * ‖w‖) := by
        simp_rw [← Finset.sum_mul]
        unfold driftMajorantConst
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      exact hsum_le.trans hfactor
    have hsp_le : ‖w_deriv τ‖ ≤ 18 * B := by
      have := hw_sp τ hτ
      dsimp [B]
      linarith
    have hB_exp : B * B ^ (dummyPowerBound S * (K + 1)) = B ^ (dummyRadiusExp S K) := by
      unfold dummyRadiusExp
      rw [← pow_succ']
    dsimp [K_drift]
    rw [norm_mul]
    calc ‖w_deriv τ‖ * ‖dummyTruncatedDrift T K upper ‖q‖ (16 * R) q Q (w_path τ) y w u‖
        ≤ (18 * B) * (driftMajorantConst T K * (B ^ (dummyPowerBound S * (K + 1)) * ‖w‖)) :=
          mul_le_mul hsp_le hdrift_norm (norm_nonneg _) (by positivity)
      _ = (18 * driftMajorantConst T K) * ((B * B ^ (dummyPowerBound S * (K + 1))) * ‖w‖) := by ring
      _ = (18 * driftMajorantConst T K) * (B ^ (dummyRadiusExp S K) * ‖w‖) := by rw [hB_exp]
      _ ≤ (36 * driftMajorantConst T K) * (B ^ (dummyRadiusExp S K) * ‖w‖) :=
          mul_le_mul_of_nonneg_right (by linarith [driftMajorantConst_pos T K]) (by positivity)
      _ ≤ T.stateRadius / 8 := hdr_bd
  -- 4. Cauchy state Lipschitz ≤ 1 / 2 on closedBall c (T.stateRadius / 2)
  refine ⟨hK_cont, hK_an, hK_bd, ?_⟩
  intro w hw τ hτ u₁ hu₁ u₂ hu₂
  let f : ℂ → ℂ := fun u => K_drift w τ u
  have hf_an : ∀ u ∈ Metric.ball c T.stateRadius, AnalyticAt ℂ f u := by
    intro u hu
    have hu' : ‖u - c‖ < T.stateRadius := by simpa [c, Metric.mem_ball, dist_eq_norm] using hu
    dsimp [f, K_drift]
    refine analyticAt_const.mul ?_
    unfold dummyTruncatedDrift truncatedDrift
    refine analyticAt_finset_sum _ fun m _ => analyticAt_finset_sum _ fun n _ => ?_
    have hlat_u : AnalyticAt ℂ (fun z : ℂ => passageLateralPoint S q Q (w_path τ) y z) u := by
      unfold passageLateralPoint
      exact analyticAt_const.prod analyticAt_id
    exact ((T.drift_analytic upper ‖q‖ (16 * R) (Fin.append m n) hq_th hqR _
      (hdom τ hτ u hu')).comp hlat_u).mul analyticAt_const |>.mul analyticAt_const
  have hf_diff : DifferentiableOn ℂ f (Metric.ball c T.stateRadius) :=
    fun z hz => (hf_an z hz).differentiableAt.differentiableWithinAt
  have hderiv : ∀ z ∈ Metric.closedBall c (T.stateRadius / 2), ‖deriv f z‖ ≤ 1 / 2 := by
    intro z hz
    have hzc : dist z c ≤ T.stateRadius / 2 := by simpa [Metric.mem_closedBall] using hz
    let δ_r : ℝ := T.stateRadius / 4
    have hδ_pos : 0 < δ_r := div_pos T.stateRadius_positive (by norm_num)
    have hsub : closure (Metric.ball z δ_r) ⊆ Metric.ball c T.stateRadius := by
      rw [closure_ball _ hδ_pos.ne']
      intro u hu
      rw [Metric.mem_closedBall] at hu
      have huz : dist u z ≤ δ_r := by simpa [dist_comm] using hu
      rw [Metric.mem_ball]
      calc dist u c ≤ dist u z + dist z c := dist_triangle _ _ _
        _ ≤ δ_r + T.stateRadius / 2 := add_le_add huz hzc
        _ < T.stateRadius := by dsimp [δ_r]; linarith [T.stateRadius_positive]
    have hd_cl : DiffContOnCl ℂ f (Metric.ball z δ_r) := (hf_diff.mono hsub).diffContOnCl
    have hsphere : ∀ u ∈ Metric.sphere z δ_r, ‖f u‖ ≤ T.stateRadius / 8 := by
      intro u hu
      have hu_ball : u ∈ Metric.ball c T.stateRadius := by
        apply hsub
        rw [closure_ball _ hδ_pos.ne']
        exact Metric.sphere_subset_closedBall hu
      exact hK_bd w hw τ hτ u (by simpa [c, Metric.mem_ball, dist_eq_norm] using hu_ball)
    have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ_pos hd_cl hsphere
    calc ‖deriv f z‖ ≤ (T.stateRadius / 8) / δ_r := hcauchy
      _ = 1 / 2 := by
          dsimp [δ_r]
          have hs := T.stateRadius_positive.ne'
          field_simp [hs]
          norm_num
  have hdiff_cl : ∀ z ∈ Metric.closedBall c (T.stateRadius / 2), DifferentiableAt ℂ f z := by
    intro z hz
    have hzc : dist z c ≤ T.stateRadius / 2 := by simpa [Metric.mem_closedBall] using hz
    have hz_ball : z ∈ Metric.ball c T.stateRadius := by
      rw [Metric.mem_ball]
      linarith [T.stateRadius_positive]
    exact (hf_an z hz_ball).differentiableAt
  have hlip := (convex_closedBall c (T.stateRadius / 2)).norm_image_sub_le_of_norm_deriv_le
    hdiff_cl hderiv hu₂ hu₁
  simpa [f, c, dist_eq_norm] using hlip

private lemma boundedBox_radii_bounds_local {S : AdditiveBSpec}
    {T : AdditiveBResidualTransformation S} {A : AdditiveBSlowCoefficientLibrary T}
    (P : AdditiveBCommonPrimitives A) {c' : ℝ} (hc' : 0 < c')
    (hcc : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S))
    {y : AdditiveBBoundedPoint S}
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) :
    ‖y.1‖ < 1 / 1024 ∧
    ‖y.1‖ < T.geometry.tilt / 1000 ∧
    ‖y.2.2.1‖ < T.fastRadius ∧
    ‖y.2.2.2.1‖ < T.fastRadius ∧
    ‖y.2.2.2.1‖ * roomOuterRightFactor (additiveBRoomData S) < T.fastRadius ∧
    ‖y.2.2.2.2.1 - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 16 := by
  obtain ⟨_, _, hstate64, hfast2⟩ := commonRadii_inside_transformation_local P
  have hc'_small : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeRoomFraction_le_inv4096 _)
  have hc'_out : c' * roomOuterRightFactor (additiveBRoomData S) ≤ 1 / 2048 := by
    obtain ⟨h1, h2, h3, h4⟩ := roomFactors_pos (additiveBRoomData S)
    have hbr : 1 ≤ 1 + max 0 (additiveBRoomData S).boundRatio := by
      linarith [le_max_left (0 : ℝ) (additiveBRoomData S).boundRatio]
    have hden_pos : 0 < 2048 * (roomSlowPathFactor (additiveBRoomData S) +
        roomSlowAnchorFactor (additiveBRoomData S) + roomOuterRightFactor (additiveBRoomData S) +
        roomFastPathFactor (additiveBRoomData S)) *
        (1 + max 0 (additiveBRoomData S).boundRatio) := by nlinarith
    have hc_le : c' ≤ 1 / (2048 * (roomSlowPathFactor (additiveBRoomData S) +
        roomSlowAnchorFactor (additiveBRoomData S) + roomOuterRightFactor (additiveBRoomData S) +
        roomFastPathFactor (additiveBRoomData S)) *
        (1 + max 0 (additiveBRoomData S).boundRatio)) :=
      hcc.trans (min_le_right _ _)
    rw [le_div_iff₀ hden_pos] at hc_le
    nlinarith
  rcases hy with ⟨hy_δ, _, hy_e, hy_d, hy_z, _⟩
  have hm_tilt : min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt ≤ T.geometry.tilt :=
    min_le_right _ _
  have hm_fast : min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt ≤
      A.formal.fastRadius := (min_le_left _ _).trans (min_le_right _ _)
  have h74_pos : (0 : ℝ) ≤ 7 / 4 * c' := by positivity
  have hy_δ_tilt : ‖y.1‖ < T.geometry.tilt / 1000 := by
    have h1 : ‖y.1‖ < 7 / 4 * c' * T.geometry.tilt :=
      lt_of_lt_of_le (by simpa [mul_assoc] using hy_δ) (mul_le_mul_of_nonneg_left hm_tilt h74_pos)
    have h2 : 7 / 4 * c' < 1 / 1000 := by linarith
    have h3 := mul_lt_mul_of_pos_right h2 T.geometry.tilt_positive
    linarith
  have hy_δ_sm : ‖y.1‖ < 1 / 1024 := by
    linarith [T.geometry.tilt_small, T.geometry.tilt_positive]
  have hy_e_fast : ‖y.2.2.1‖ < 7 / 4 * c' * A.formal.fastRadius :=
    lt_of_lt_of_le (by simpa [mul_assoc] using hy_e) (mul_le_mul_of_nonneg_left hm_fast h74_pos)
  have hy_d_fast : ‖y.2.2.2.1‖ < 7 / 4 * c' * A.formal.fastRadius :=
    lt_of_lt_of_le (by simpa [mul_assoc] using hy_d) (mul_le_mul_of_nonneg_left hm_fast h74_pos)
  have hfast_bound : 7 / 4 * c' * A.formal.fastRadius < T.fastRadius := by
    have h1 : 7 / 4 * c' ≤ 7 / 4 * (1 / 4096) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 A.formal.fastRadius_positive.le
    linarith [A.formal.fastRadius_positive]
  have hd_out : ‖y.2.2.2.1‖ * roomOuterRightFactor (additiveBRoomData S) < T.fastRadius := by
    have hfac_pos : 0 < roomOuterRightFactor (additiveBRoomData S) := by
      linarith [(roomFactors_pos (additiveBRoomData S)).2.2.1]
    calc ‖y.2.2.2.1‖ * roomOuterRightFactor (additiveBRoomData S)
        ≤ (7 / 4 * c' * A.formal.fastRadius) * roomOuterRightFactor (additiveBRoomData S) :=
          mul_le_mul_of_nonneg_right hy_d_fast.le hfac_pos.le
      _ = (7 / 4 * A.formal.fastRadius) * (c' * roomOuterRightFactor (additiveBRoomData S)) := by ring
      _ ≤ (7 / 4 * A.formal.fastRadius) * (1 / 2048) :=
          mul_le_mul_of_nonneg_left hc'_out (mul_nonneg (by norm_num) A.formal.fastRadius_positive.le)
      _ < T.fastRadius := by linarith [A.formal.fastRadius_positive]
  have hz_in : ‖y.2.2.2.2.1 - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 16 := by
    have h1 : 7 / 4 * c' ≤ 7 / 4 * (1 / 4096) := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 P.ordinaryRadius_positive.le
    linarith [P.ordinaryRadius_positive]
  exact ⟨hy_δ_sm, hy_δ_tilt, hy_e_fast.trans hfast_bound, hy_d_fast.trans hfast_bound,
    hd_out, hz_in⟩

/-- Specification of the analytic dummy-`P` truncated flow on `ball 0 (2 * dummyRadius T K_budget Q)`
at internal polygon anchor `16 * R` along `additiveBPassagePath (passageMargin (additiveBRoomData S))`.
Source: `06-additive.tex:1102–1125, 1147–1157`. -/
def IsDummyTruncatedFlow {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K_budget : ℕ) (upper : Bool) (R : ℝ) (q Q : ℂ) (y : AdditiveBBoundedPoint S)
    (u : ℂ → ℝ → ℂ) : Prop :=
  let U := Metric.ball (0 : ℂ) (2 * dummyRadius T K_budget Q)
  let M := passageMargin (additiveBRoomData S)
  ContinuousOn (fun wt : ℂ × ℝ => u wt.1 wt.2) (U ×ˢ Icc (0 : ℝ) 1) ∧
  (∀ τ ∈ Icc (0 : ℝ) 1, AnalyticOnNhd ℂ (fun w => u w τ) U) ∧
  ∀ w ∈ U,
    u w 0 + dummyInnerTruncatedTransform T K_budget upper ‖q‖ (16 * R) q Q y w (u w 0) =
      y.2.2.2.2.1 ∧
    ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖u w τ - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 2 ∧
      HasDerivWithinAt (u w)
        (additiveBPassagePathDeriv M q y.1 Q τ *
          dummyTruncatedDrift T K_budget upper ‖q‖ (16 * R) q Q
            (additiveBPassagePath M q y.1 Q τ) y w (u w τ))
        (Icc 0 1) τ

/-- Outer transformed endpoint `u(1) + dummyOuterTruncatedTransform(p, u(1))` at internal polygon
anchor `16 * R`. Source: `06-additive.tex:1147–1157`. -/
def dummyEndpointValue {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K_budget : ℕ) (upper : Bool) (R : ℝ) (q Q : ℂ) (y : AdditiveBBoundedPoint S)
    (u : ℂ → ℝ → ℂ) (w : ℂ) : ℂ :=
  u w 1 +
    dummyOuterTruncatedTransform T K_budget upper ‖q‖ (16 * R) q Q
      (inverseAction (q, y.1, Q)) y w (u w 1)

/-- Steps (b)–(c): Dummy-`P` initial state inversion and Volterra flow along the passage path.
For `c' ≤ additiveBChargeRoomFraction (additiveBRoomData S)` and any charge budget `K_budget`,
on the wide clock room `(θ₀, s₀, α₀)` beyond `T_cut` and the bounded box of fraction `7/4`, for
any anchor `R ∈ [‖Q‖ / 8, 8 ‖Q‖]`, inverting `u ↦ u + dummyInnerTruncatedTransform` at `q`
(step (b)) and solving `du/dw = dummyTruncatedDrift` along `additiveBPassagePath` (step (c))
at internal polygon anchor `16 * R` yields an analytic dummy-`P` trajectory `u_dummy R q Q y` on
`ball 0 (2 * dummyRadius T K_budget Q)` staying within `T.stateRadius / 2` of `S.stateCenter`.
Source: `06-additive.tex:1102–1125, 1147–1157`. -/
private lemma exists_additiveB_dummy_truncated_flow
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) (K_budget : ℕ) :
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let box := additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∃ (T_cut : ℝ) (u_dummy : ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ),
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T_cut < ‖Q‖ →
        ∀ y ∈ box, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
          IsDummyTruncatedFlow T K_budget upper R q Q y (u_dummy R q Q y) := by
  classical
  let θ₀ := additiveBChargeTheta0 Pc
  let s₀ := additiveBChargeSlope0 S Pc
  let α₀ := additiveBChargeAngle0 Pc
  let M := passageMargin (additiveBRoomData S)
  let box := additiveBBoundedBox S
    (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
    (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
  let T_cut := passagePathThreshold_local M α₀
  have hM_pos : 0 < M := by
    dsimp [M]
    unfold passageMargin additiveBRoomData
    dsimp only
    have h1 : 0 ≤ ∑ j, |((S.leftPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ j, |((S.rightPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let Valid (R : ℝ) (q Q : ℂ) (y : AdditiveBBoundedPoint S) : Prop :=
    (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper ∧ T_cut < ‖Q‖ ∧ y ∈ box ∧
      ‖Q‖ ≤ 4 * 2 * R ∧ R ≤ 4 * 2 * ‖Q‖
  have hex : ∀ (R : ℝ) (q Q : ℂ) (y : AdditiveBBoundedPoint S),
      Valid R q Q y → ∃ u : ℂ → ℝ → ℂ, IsDummyTruncatedFlow T K_budget upper R q Q y u := by
    intro R q Q y ⟨hqQ, hQ_cut, hy, hR1, hR2⟩
    obtain ⟨hδ_sm, hδ_tilt, he, hd, hd_out, hz_in⟩ :=
      boundedBox_radii_bounds_local P hc' hcc hy
    obtain ⟨hw0, _, _, hp_near, hw_cont, hw'_cont, hpath⟩ :=
      passagePath_polygon_and_deriv_local T.geometry
        (three_le_additiveBChargeTheta0 Pc) hM_pos (margin_le_additiveBChargeSlope0 Pc)
        (additiveBChargeAngle0_pos Pc) (two_mul_additiveBChargeAngle0_le_tilt Pc)
        (two_mul_additiveBChargeAngle0_le_inv512 Pc) upper hqQ hQ_cut hδ_sm hδ_tilt
        (by linarith : ‖Q‖ ≤ 8 * R)
    have hθ3 := three_le_additiveBChargeTheta0 Pc
    have hq_re_3 : 3 < q.re := lt_of_le_of_lt hθ3 hqQ.1
    have hq3 : 3 < ‖q‖ := lt_of_lt_of_le hq_re_3 (Complex.re_le_norm q)
    have hqQ_ratio : 3 * ‖q‖ < ‖Q‖ := hqQ.2.1
    have hQ_pos : 0 < ‖Q‖ := by linarith
    have hqR : ‖q‖ < 4 * R := by linarith
    have hq_inner : q ∈ additiveInnerRoom θ₀ α₀ upper := ⟨hqQ.1, hqQ.2.2.2.1⟩
    have hq_th : T.geometry.threshold < ‖q‖ :=
      lt_of_lt_of_le (lt_trans (geom_threshold_lt_additiveBChargeTheta0 Pc) hqQ.1)
        (Complex.re_le_norm q)
    have h4qR : 4 * ‖q‖ < 16 * R := by linarith
    have hdom : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
        passageLateralPoint S q Q (additiveBPassagePath M q y.1 Q τ) y u ∈
          additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius T.stateRadius
            upper ‖q‖ (16 * R) := fun τ hτ u hu =>
      passageLateralPoint_mem_parameterDomain_local P hc' hcc Pc upper hq_inner hqR hQ_pos
        (by linarith : R ≤ 8 * ‖Q‖) hy (hpath τ hτ).1 hu
    let U := Metric.ball (0 : ℂ) (2 * dummyRadius T K_budget Q)
    let x₀ := (passageLateralPoint S q Q q y 0).1
    have hx₀_eq : ∀ u : ℂ, (x₀, u) = passageLateralPoint S q Q q y u := fun _ => rfl
    have hx₀_dom : ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
        (x₀, u) ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
          T.stateRadius upper ‖q‖ (16 * R) := by
      intro u hu
      have h0 := hdom 0 ⟨le_rfl, zero_le_one⟩ u hu
      rwa [hw0, ← hx₀_eq] at h0
    obtain ⟨han_in, _, _, _, hprof_ball⟩ :=
      dummyFastProfiles_bounds_local T K_budget hq3 hqQ_ratio
        (hpath 0 ⟨le_rfl, zero_le_one⟩).2.2.2.1
        (hpath 0 ⟨le_rfl, zero_le_one⟩).2.2.2.2.1 hp_near he hd hd_out
    have hH_an : AnalyticOnNhd ℂ (fun w => dummyInnerRightProfiles S q Q y.2.2.2.1 w) U :=
      han_in.mono (Set.subset_univ U)
    have hH_bd : ∀ w ∈ U, ‖dummyInnerRightProfiles S q Q y.2.2.2.1 w‖ < T.fastRadius := by
      intro w hw
      have h14 := (hprof_ball w hw).1
      linarith [T.fastRadius_positive]
    have hmix_in : ∀ w ∈ U, ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
        ‖mixedTransform T K_budget upper ‖q‖ (16 * R) (x₀, u) y.2.2.1
            (dummyInnerRightProfiles S q Q y.2.2.2.1 w)‖ ≤ T.stateRadius / 16 := by
      intro w hw u hu
      have hlip := (mixedTransform_lipschitz_at_zero_local T K_budget upper hq_th h4qR
        (hx₀_dom u hu)).1 he (hprof_ball w hw).1
      exact hlip.trans (hprof_ball w hw).2.1
    obtain ⟨u_init, hu₀_an, hu₀_bd, hu₀_eq⟩ :=
      exists_analytic_truncatedTransform_inverse T K_budget upper hq_th h4qR
        Metric.isOpen_ball hx₀_dom he hH_an hH_bd hz_in hmix_in
    obtain ⟨hK_cont, hK_an, hK_bd, hK_lip⟩ :=
      dummyTruncatedDrift_bound_and_lip_local T K_budget upper hq_th h4qR hq3 hqQ_ratio he hd
        hw_cont hw'_cont
        (fun τ hτ => (hpath τ hτ).2.1)
        (fun τ hτ => (hpath τ hτ).2.2.2.1)
        (fun τ hτ => (hpath τ hτ).2.2.2.2.1)
        (fun τ hτ => (hpath τ hτ).2.2.2.2.2.1)
        hdom
    let r₀ : ℝ := 3 / 8 * T.stateRadius
    let r₁ : ℝ := T.stateRadius / 8
    have hr_sum : r₀ + r₁ = T.stateRadius / 2 := by dsimp [r₀, r₁]; ring
    have hK_cont' : ContinuousOn
        (fun x : ℂ × ℝ × ℂ => additiveBPassagePathDeriv M q y.1 Q x.2.1 *
          dummyTruncatedDrift T K_budget upper ‖q‖ (16 * R) q Q
            (additiveBPassagePath M q y.1 Q x.2.1) y x.1 x.2.2)
        (U ×ˢ Icc (0 : ℝ) 1 ×ˢ Metric.closedBall (S.stateCenter : ℂ) (r₀ + r₁)) := by
      rw [hr_sum]; exact hK_cont
    have hK_bd' : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1,
        ∀ z ∈ Metric.closedBall (S.stateCenter : ℂ) (r₀ + r₁),
          ‖additiveBPassagePathDeriv M q y.1 Q τ *
            dummyTruncatedDrift T K_budget upper ‖q‖ (16 * R) q Q
              (additiveBPassagePath M q y.1 Q τ) y w z‖ ≤ r₁ := by
      intro w hw τ hτ z hz
      rw [hr_sum, Metric.mem_closedBall, dist_eq_norm] at hz
      exact hK_bd w hw τ hτ z (by linarith [T.stateRadius_positive])
    have hK_lip' : ∀ w ∈ U, ∀ τ ∈ Icc (0 : ℝ) 1,
        ∀ z₁ ∈ Metric.closedBall (S.stateCenter : ℂ) (r₀ + r₁),
        ∀ z₂ ∈ Metric.closedBall (S.stateCenter : ℂ) (r₀ + r₁),
          ‖additiveBPassagePathDeriv M q y.1 Q τ *
              dummyTruncatedDrift T K_budget upper ‖q‖ (16 * R) q Q
                (additiveBPassagePath M q y.1 Q τ) y w z₁ -
            additiveBPassagePathDeriv M q y.1 Q τ *
              dummyTruncatedDrift T K_budget upper ‖q‖ (16 * R) q Q
                (additiveBPassagePath M q y.1 Q τ) y w z₂‖ ≤
            (1 / 2) * ‖z₁ - z₂‖ := by
      intro w hw τ hτ z₁ hz₁ z₂ hz₂
      rw [hr_sum] at hz₁ hz₂
      exact hK_lip w hw τ hτ z₁ hz₁ z₂ hz₂
    obtain ⟨u, hu_cont, hu_an, hu_zero, hu_ode⟩ :=
      exists_analytic_volterra_local (E := ℂ) (U := U) Metric.isOpen_ball
        (c := (S.stateCenter : ℂ)) (r₀ := r₀) (r₁ := r₁) (r_an := 3 / 4 * T.stateRadius)
        (L := 1 / 2)
        (by dsimp [r₀]; positivity [T.stateRadius_positive])
        (by dsimp [r₁]; positivity [T.stateRadius_positive])
        (by dsimp [r₀, r₁]; linarith [T.stateRadius_positive])
        (by norm_num)
        hu₀_an hu₀_bd hK_cont' hK_an hK_bd' hK_lip'
    refine ⟨u, hu_cont, hu_an, fun w hw => ⟨?_, fun τ hτ => ?_⟩⟩
    · rw [hu_zero w hw]
      simpa [dummyInnerTruncatedTransform, hx₀_eq] using hu₀_eq w hw
    · obtain ⟨hbd_τ, hder_τ⟩ := hu_ode w hw τ hτ
      rw [hr_sum] at hbd_τ
      exact ⟨hbd_τ, hder_τ⟩
  refine ⟨T_cut, fun R q Q y =>
    if h : Valid R q Q y then Classical.choose (hex R q Q y h) else fun _ _ => 0, ?_⟩
  intro q Q hqQ hQ y hy R hR1 hR2
  have hV : Valid R q Q y := ⟨hqQ, hQ, hy, hR1, hR2⟩
  simp only [hV, ↓reduceDIte]
  exact Classical.choose_spec (hex R q Q y hV)

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc_local {f f' : ℝ → ℂ}
    (hf' : ContinuousOn f' (Icc (0 : ℝ) 1))
    (hf : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' s) (Icc (0 : ℝ) 1) s)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∫ s in (0 : ℝ)..τ, f' s = f τ - f 0 := by
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    fun s hs => (hf s hs).continuousWithinAt
  have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) 1 :=
    fun s hs => ⟨hs.1, hs.2.trans hτ.2⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1
    (hf_cont.mono hsub) (fun s hs => ?_)
    ((hf'.mono hsub).intervalIntegrable_of_Icc hτ.1)
  have hs1 : s < 1 := lt_of_lt_of_le hs.2 hτ.2
  exact (hf s ⟨hs.1.le, hs1.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs1)

private lemma volterra_gronwall_within_local {Ω : Set ℂ} {z₁ z₂ g : ℝ → ℂ}
    {G : ℝ → ℂ → ℂ} {L : ℝ → ℝ} {B : ℝ}
    (hz₀ : z₁ 0 = z₂ 0)
    (hΩ : ∀ τ ∈ Icc (0 : ℝ) 1, z₁ τ ∈ Ω ∧ z₂ τ ∈ Ω)
    (hGc : ContinuousOn (fun x : ℝ × ℂ => G x.1 x.2) (Icc (0 : ℝ) 1 ×ˢ Ω))
    (hgc : ContinuousOn g (Icc (0 : ℝ) 1))
    (hz₁ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z₁ (G τ (z₁ τ)) (Icc (0 : ℝ) 1) τ)
    (hz₂ : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z₂ (G τ (z₂ τ) + g τ) (Icc (0 : ℝ) 1) τ)
    (hL_nn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ L τ)
    (hL_int : IntervalIntegrable L MeasureTheory.volume 0 1)
    (hL_half : ∫ τ in (0 : ℝ)..1, L τ ≤ 1 / 2)
    (hLip : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ω, ∀ v ∈ Ω, ‖G τ u - G τ v‖ ≤ L τ * ‖u - v‖)
    (hB_nn : 0 ≤ B)
    (hg_bd : ∀ τ ∈ Icc (0 : ℝ) 1, ‖g τ‖ ≤ B) :
    ∀ τ ∈ Icc (0 : ℝ) 1, ‖z₁ τ - z₂ τ‖ ≤ 2 * B := by
  have hz₁_cont : ContinuousOn z₁ (Icc (0 : ℝ) 1) :=
    fun τ hτ => (hz₁ τ hτ).continuousWithinAt
  have hz₂_cont : ContinuousOn z₂ (Icc (0 : ℝ) 1) :=
    fun τ hτ => (hz₂ τ hτ).continuousWithinAt
  let d : ℝ → ℂ := fun τ => z₂ τ - z₁ τ
  let h : ℝ → ℂ := fun τ => G τ (z₂ τ) - G τ (z₁ τ) + g τ
  have hh_cont : ContinuousOn h (Icc (0 : ℝ) 1) := by
    have hc₂ : ContinuousOn (fun τ : ℝ => G τ (z₂ τ)) (Icc (0 : ℝ) 1) :=
      hGc.comp (continuousOn_id.prodMk hz₂_cont) fun τ hτ => ⟨hτ, (hΩ τ hτ).2⟩
    have hc₁ : ContinuousOn (fun τ : ℝ => G τ (z₁ τ)) (Icc (0 : ℝ) 1) :=
      hGc.comp (continuousOn_id.prodMk hz₁_cont) fun τ hτ => ⟨hτ, (hΩ τ hτ).1⟩
    exact (hc₂.sub hc₁).add hgc
  have hd_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt d (h τ) (Icc (0 : ℝ) 1) τ := by
    intro τ hτ
    exact ((hz₂ τ hτ).sub (hz₁ τ hτ)).congr_deriv (by dsimp [h]; ring)
  have hd0 : d 0 = 0 := by dsimp [d]; rw [hz₀, sub_self]
  have hd_int : ∀ τ ∈ Icc (0 : ℝ) 1, d τ = ∫ σ in (0 : ℝ)..τ, h σ := by
    intro τ hτ
    have heq := integral_eq_sub_of_hasDerivWithinAt_Icc_local hh_cont hd_deriv hτ
    rw [hd0, sub_zero] at heq
    exact heq.symm
  have hd_norm_cont : ContinuousOn (fun τ : ℝ => ‖d τ‖) (Icc (0 : ℝ) 1) :=
    continuous_norm.comp_continuousOn (hz₂_cont.sub hz₁_cont)
  obtain ⟨τ_max, hτ_max, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hd_norm_cont
  let S_sup : ℝ := ‖d τ_max‖
  have hS_nn : 0 ≤ S_sup := norm_nonneg _
  have hd_le_S : ∀ τ ∈ Icc (0 : ℝ) 1, ‖d τ‖ ≤ S_sup := fun τ hτ => hmax hτ
  have hS_step : S_sup ≤ (1 / 2) * S_sup + B := by
    have hsub_max : Icc (0 : ℝ) τ_max ⊆ Icc (0 : ℝ) 1 :=
      fun σ hσ => ⟨hσ.1, hσ.2.trans hτ_max.2⟩
    have hh_int : IntervalIntegrable h MeasureTheory.volume 0 τ_max :=
      (hh_cont.mono hsub_max).intervalIntegrable_of_Icc hτ_max.1
    have hLS_int_full : IntervalIntegrable (fun σ : ℝ => L σ * S_sup + B)
        MeasureTheory.volume 0 1 :=
      (hL_int.mul_const S_sup).add intervalIntegrable_const
    have hLS_int_part : IntervalIntegrable (fun σ : ℝ => L σ * S_sup + B)
        MeasureTheory.volume 0 τ_max :=
      hLS_int_full.mono_set (Set.uIcc_subset_uIcc_left
        (by rw [Set.uIcc_of_le zero_le_one]; exact hτ_max))
    have hpt_bd : ∀ σ ∈ Icc (0 : ℝ) τ_max, ‖h σ‖ ≤ L σ * S_sup + B := by
      intro σ hσ
      have hσ1 := hsub_max hσ
      calc ‖h σ‖
          ≤ ‖G σ (z₂ σ) - G σ (z₁ σ)‖ + ‖g σ‖ := norm_add_le _ _
        _ ≤ L σ * ‖z₂ σ - z₁ σ‖ + B :=
            add_le_add (hLip σ hσ1 (z₂ σ) (hΩ σ hσ1).2 (z₁ σ) (hΩ σ hσ1).1) (hg_bd σ hσ1)
        _ ≤ L σ * S_sup + B := by
            linarith [mul_le_mul_of_nonneg_left (hd_le_S σ hσ1) (hL_nn σ hσ1)]
    have hn1 : S_sup ≤ ∫ σ in (0 : ℝ)..τ_max, ‖h σ‖ := by
      dsimp [S_sup]
      rw [hd_int τ_max hτ_max]
      exact intervalIntegral.norm_integral_le_integral_norm hτ_max.1
    have hn2 : ∫ σ in (0 : ℝ)..τ_max, ‖h σ‖ ≤ ∫ σ in (0 : ℝ)..τ_max, (L σ * S_sup + B) :=
      intervalIntegral.integral_mono_on hτ_max.1 hh_int.norm hLS_int_part hpt_bd
    have hn3 : ∫ σ in (0 : ℝ)..τ_max, (L σ * S_sup + B) ≤
        ∫ σ in (0 : ℝ)..1, (L σ * S_sup + B) := by
      have hrem_int : IntervalIntegrable (fun σ : ℝ => L σ * S_sup + B)
          MeasureTheory.volume τ_max 1 :=
        hLS_int_full.mono_set (Set.uIcc_subset_uIcc_right
          (by rw [Set.uIcc_of_le zero_le_one]; exact hτ_max))
      have hadd := intervalIntegral.integral_add_adjacent_intervals hLS_int_part hrem_int
      have hrem_nn : 0 ≤ ∫ σ in τ_max..1, (L σ * S_sup + B) :=
        intervalIntegral.integral_nonneg hτ_max.2 fun σ hσ =>
          add_nonneg (mul_nonneg (hL_nn σ ⟨hτ_max.1.trans hσ.1, hσ.2⟩) hS_nn) hB_nn
      linarith
    have hn4 : ∫ σ in (0 : ℝ)..1, (L σ * S_sup + B) =
        (∫ σ in (0 : ℝ)..1, L σ) * S_sup + B := by
      rw [intervalIntegral.integral_add (hL_int.mul_const S_sup) intervalIntegrable_const,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_const]
      simp
    have hn5 : (∫ σ in (0 : ℝ)..1, L σ) * S_sup + B ≤ (1 / 2) * S_sup + B := by
      linarith [mul_le_mul_of_nonneg_right hL_half hS_nn]
    linarith
  intro τ hτ
  have hS_le : S_sup ≤ 2 * B := by linarith
  rw [norm_sub_rev]
  exact (hd_le_S τ hτ).trans hS_le

private lemma pow_le_factorial_mul_exp_local :
    ∀ (m : ℕ) {x : ℝ}, 0 ≤ x → x ^ m ≤ (m.factorial : ℝ) * Real.exp x
  | 0, x, hx => by
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul]
    exact Real.one_le_exp hx
  | m + 1, x, hx => by
    let f : ℝ → ℝ := fun s => ((m + 1).factorial : ℝ) * Real.exp s - s ^ (m + 1)
    let f' : ℝ → ℝ := fun s => ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * Real.exp s - s ^ m)
    have hf_cont : Continuous f := by dsimp [f]; fun_prop
    have hf'_cont : Continuous f' := by dsimp [f']; fun_prop
    have hf_deriv : ∀ s : ℝ, HasDerivAt f (f' s) s := by
      intro s
      have h1 := (Real.hasDerivAt_exp s).const_mul (((m + 1).factorial : ℝ))
      have h2 := hasDerivAt_pow (m + 1) s
      refine (h1.sub h2).congr_deriv ?_
      dsimp [f']
      rw [Nat.factorial_succ, Nat.cast_mul]
      ring
    have hint : ∫ s in (0 : ℝ)..x, f' s = f x - f 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx hf_cont.continuousOn
        (fun s _ => hf_deriv s) (hf'_cont.intervalIntegrable 0 x)
    have hnn : 0 ≤ ∫ s in (0 : ℝ)..x, f' s := by
      refine intervalIntegral.integral_nonneg hx fun s hs => ?_
      have ih := pow_le_factorial_mul_exp_local m hs.1
      exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have hf0 : 0 ≤ f 0 := by
      dsimp [f]
      rw [Real.exp_zero, zero_pow (Nat.succ_ne_zero m), mul_one, sub_zero]
      exact Nat.cast_nonneg _
    have hfx : 0 ≤ f x := by linarith
    dsimp [f] at hfx
    linarith

private lemma one_add_pow_mul_exp_neg_bounds_local (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ k * Real.exp (-u) ≤ 3 * ((k + 2).factorial : ℝ) ∧
    (1 + u) ^ k * Real.exp (-u) ≤ 3 * ((k + 2).factorial : ℝ) / (1 + u) ^ 2 := by
  have hexp_1 : Real.exp 1 ≤ 3 := by
    have h := Real.norm_exp_sub_one_sub_id_le (x := 1) (by simp)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
    simp only [abs_one, one_pow] at h
    linarith [(abs_le.mp h).2]
  have h1u_pos : 0 < 1 + u := by linarith
  have hexp_cancel : Real.exp (1 + u) * Real.exp (-u) = Real.exp 1 := by
    rw [← Real.exp_add]
    congr 1; ring
  have hk2 := pow_le_factorial_mul_exp_local (k + 2) h1u_pos.le
  have hprod : (1 + u) ^ (k + 2) * Real.exp (-u) ≤ 3 * ((k + 2).factorial : ℝ) := by
    calc (1 + u) ^ (k + 2) * Real.exp (-u)
        ≤ ((k + 2).factorial : ℝ) * Real.exp (1 + u) * Real.exp (-u) :=
          mul_le_mul_of_nonneg_right hk2 (Real.exp_pos _).le
      _ = ((k + 2).factorial : ℝ) * (Real.exp (1 + u) * Real.exp (-u)) := by ring
      _ = ((k + 2).factorial : ℝ) * Real.exp 1 := by rw [hexp_cancel]
      _ ≤ 3 * ((k + 2).factorial : ℝ) := by
          nlinarith [ (Nat.cast_nonneg (k + 2).factorial : (0 : ℝ) ≤ ((k + 2).factorial : ℝ)) ]
  have hdiv : (1 + u) ^ k * Real.exp (-u) ≤ 3 * ((k + 2).factorial : ℝ) / (1 + u) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h1u_pos)]
    calc (1 + u) ^ k * Real.exp (-u) * (1 + u) ^ 2
        = (1 + u) ^ (k + 2) * Real.exp (-u) := by rw [pow_add]; ring
      _ ≤ 3 * ((k + 2).factorial : ℝ) := hprod
  have h1u_sq : 1 ≤ (1 + u) ^ 2 := by nlinarith
  have hsup : (1 + u) ^ k * Real.exp (-u) ≤ 3 * ((k + 2).factorial : ℝ) := by
    refine hdiv.trans (div_le_self ?_ h1u_sq)
    positivity
  exact ⟨hsup, hdiv⟩

set_option maxHeartbeats 1600000 in
private lemma passageProfile_bounds_and_integral_local (S : AdditiveBSpec)
    (G : AdditiveLateralGeometry)
    {θ₀ s₀ α₀ : ℝ} (hθ3 : 3 ≤ θ₀)
    (hs₀ : 2 * passageMargin (additiveBRoomData S) + 1 ≤ s₀)
    (hα_pos : 0 < α₀) (hα_tilt : 2 * α₀ ≤ G.tilt / 64) (hα_sm : 2 * α₀ ≤ 1 / 512)
    (upper : Bool) {q Q δ : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper)
    (hQ_cut : passagePathThreshold_local (passageMargin (additiveBRoomData S)) α₀ < ‖Q‖)
    (hδ_sm : ‖δ‖ < 1 / 1024) (hδ_tilt : ‖δ‖ < G.tilt / 1000)
    (χ : ComplexSpace S.slow.count) (e : ComplexSpace S.left.count)
    (d : ComplexSpace S.right.count) :
    let D := additiveBRoomData S
    let M := passageMargin D
    let w := additiveBPassagePath M q δ Q
    let w' := additiveBPassagePathDeriv M q δ Q
    (∀ τ ∈ Icc (0 : ℝ) 1,
      ‖passageSlowProfiles S q Q (w τ) χ‖ ≤ roomSlowPathFactor D * ‖χ‖ ∧
      ‖passageLeftProfiles S q δ (w τ) e‖ ≤ roomFastPathFactor D * ‖e‖ ∧
      ‖passageRightProfiles S q Q δ (w τ) d‖ ≤ roomFastPathFactor D * ‖d‖) ∧
    IntervalIntegrable (fun τ : ℝ =>
      (‖passageLeftProfiles S q δ (w τ) e‖ + ‖passageRightProfiles S q Q δ (w τ) d‖) *
        ‖w' τ‖) MeasureTheory.volume 0 1 ∧
    (∫ τ in (0 : ℝ)..1,
      (‖passageLeftProfiles S q δ (w τ) e‖ + ‖passageRightProfiles S q Q δ (w τ) d‖) *
        ‖w' τ‖) ≤ roomFastPathFactor D * (‖e‖ + ‖d‖) := by
  intro D M w w'
  obtain ⟨hs0, hs1, _, _, hstep_Icc, _⟩ := smoothStep_Icc_and_deriv_local
  have hM_ge2 : 2 ≤ M := by
    dsimp [M, D]
    unfold passageMargin additiveBRoomData
    dsimp only
    have h1 : 0 ≤ ∑ j, |((S.leftPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ j, |((S.rightPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hM_pos : 0 < M := by linarith
  obtain ⟨hS_norm, hact⟩ :=
    actionPath_cone_and_room_local hθ3 hM_pos hs₀ hα_pos hα_sm upper hqQ hQ_cut hδ_sm
  have hq_re_3 : 3 < q.re := lt_of_le_of_lt hθ3 hqQ.1
  have hq3 : 3 < ‖q‖ := lt_of_lt_of_le hq_re_3 (Complex.re_le_norm q)
  have hq_pos : 0 < ‖q‖ := by linarith
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq_pos
  have hQ_gt1 : 128 * (M + 1) ^ 2 + 64 < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQ_cut
  have hQ_gt2 : Real.exp (16 * (M + 1) / α₀) < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hQ_cut
  have hQ_gt1000 : 1000 < ‖Q‖ := by nlinarith
  have hQ_pos : 0 < ‖Q‖ := by linarith
  have hQ_ne : Q ≠ 0 := norm_pos_iff.mp hQ_pos
  obtain ⟨_, _, _, _, hw_cont, hw'_cont, hw_reg⟩ :=
    passagePath_polygon_and_deriv_local G hθ3 hM_pos hs₀ hα_pos hα_tilt hα_sm upper
      hqQ hQ_cut hδ_sm hδ_tilt (R := ‖Q‖) (by linarith)
  let L := Real.log ‖Q‖
  have hL_gt4 : 4 < L := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hQ_gt2
    rw [Real.log_exp] at h1
    have h2 : 4 < 16 * (M + 1) / α₀ := by rw [lt_div_iff₀ hα_pos]; linarith
    linarith
  have hL_pos : 0 < L := by linarith
  have hlogQ_re : (Complex.log Q).re = L := Complex.log_re Q
  have hlogQ_norm : ‖Complex.log Q‖ ≤ 2 * L := by
    have h := norm_complex_log_le_local (z := Q)
    rw [abs_of_pos hL_pos] at h
    linarith [Real.pi_lt_four]
  have hQq_re : (2 * M + 1) * L < (Q - q).re := by
    have h1 : (2 * M + 1) * L ≤ s₀ * L := mul_le_mul_of_nonneg_right hs₀ hL_pos.le
    linarith [hqQ.2.2.1]
  have hsp_Q2 : 36 * (1 + ‖Q‖) / ‖Q‖ ^ 2 ≤ 1 := by
    rw [div_le_iff₀ (sq_pos_of_pos hQ_pos)]
    nlinarith
  -- Pointwise action equation and speed bound on w τ
  have hw_pt : ∀ τ ∈ Icc (0 : ℝ) 1,
      AdditiveA.complexAction q δ (w τ) = additiveBActionPath M q Q τ ∧
      ‖w τ - additiveBActionPath M q Q τ‖ ≤ ‖additiveBActionPath M q Q τ‖ / 64 ∧
      ‖w' τ‖ ≤ 2 * ‖additiveBActionPathDeriv M q Q τ‖ := by
    intro τ hτ
    obtain ⟨_, _, _, _, hroom, _⟩ := hact τ hτ
    let A_τ := additiveBActionPath M q Q τ
    obtain ⟨heq, hnear16, _⟩ := Hilbert16.AdditiveA.inverseAction_spec.2 (q, δ, A_τ) hroom
    have hnear : ‖w τ - A_τ‖ ≤ ‖A_τ‖ / 64 := by
      change ‖w τ - A_τ‖ ≤ 16 * ‖δ‖ * ‖A_τ‖ at hnear16
      have : 16 * ‖δ‖ * ‖A_τ‖ ≤ 16 * (1 / 1024) * ‖A_τ‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg A_τ)
      linarith
    have hw_lo := (hw_reg τ hτ).2.2.2.1
    have hw_pos : 0 < ‖w τ‖ := by linarith
    have hquot : ‖δ * q / w τ‖ ≤ 1 / 512 := by
      rw [norm_div, norm_mul, div_le_iff₀ hw_pos]
      calc ‖δ‖ * ‖q‖ ≤ (1 / 1024) * (2 * ‖w τ‖) :=
            mul_le_mul hδ_sm.le (by linarith) (norm_nonneg q) (by norm_num)
        _ = 1 / 512 * ‖w τ‖ := by ring
    have hden : 1 / 2 ≤ ‖1 + δ * q / w τ‖ := by
      have h1 : (1 : ℝ) = ‖(1 + δ * q / w τ) - δ * q / w τ‖ := by simp
      have h2 := norm_sub_le (1 + δ * q / w τ) (δ * q / w τ)
      linarith
    have hw'_le2 : ‖w' τ‖ ≤ 2 * ‖additiveBActionPathDeriv M q Q τ‖ := by
      dsimp [w']
      unfold additiveBPassagePathDeriv
      change ‖additiveBActionPathDeriv M q Q τ / (1 + δ * q / w τ)‖ ≤ _
      rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden)]
      nlinarith [norm_nonneg (additiveBActionPathDeriv M q Q τ)]
    exact ⟨heq, hnear, hw'_le2⟩
  -- Helper for tail decay when Re Δ ≥ M * L
  have hmargin_decay : ∀ {z₁ z₂ : ℂ} (hz₁ : z₁ ≠ 0) (hz₂ : z₂ ≠ 0)
      (h12 : ‖z₁‖ ≤ 4 * ‖Q‖ * ‖z₂‖) (h21 : ‖z₂‖ ≤ 4 * ‖Q‖ * ‖z₁‖)
      (r : ℚ) (hr_M : |(r : ℝ)| + 2 ≤ M) {a : ℕ} (ha : 1 ≤ a) {Δ : ℂ} (hΔ : M * L ≤ Δ.re),
      ‖Complex.exp (((r : ℚ) : ℂ) * (Complex.log z₁ - Complex.log z₂))‖ *
        ‖Complex.exp (-(a : ℂ) * Δ)‖ ≤ (4 : ℝ) ^ (Nat.ceil |(r : ℝ)|) / ‖Q‖ ^ 2 := by
    intro z₁ z₂ hz₁ hz₂ h12 h21 r hr_M a ha Δ hΔ
    have hz₁_pos : 0 < ‖z₁‖ := norm_pos_iff.mpr hz₁
    have hz₂_pos : 0 < ‖z₂‖ := norm_pos_iff.mpr hz₂
    have h4Q_pos : 0 < 4 * ‖Q‖ := by positivity
    rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    have hre1 : (((r : ℚ) : ℂ) * (Complex.log z₁ - Complex.log z₂)).re =
        (r : ℝ) * (Real.log ‖z₁‖ - Real.log ‖z₂‖) := by
      simp [Complex.mul_re, Complex.sub_re, Complex.log_re]
    have hre2 : (-(a : ℂ) * Δ).re = -(a : ℝ) * Δ.re := by simp [Complex.mul_re]
    rw [hre1, hre2]
    have hlog1 : Real.log ‖z₁‖ - Real.log ‖z₂‖ ≤ Real.log 4 + L := by
      have h := Real.log_le_log hz₁_pos h12
      rw [Real.log_mul h4Q_pos.ne' hz₂_pos.ne', Real.log_mul (by norm_num) hQ_pos.ne'] at h
      dsimp [L]; linarith
    have hlog2 : Real.log ‖z₂‖ - Real.log ‖z₁‖ ≤ Real.log 4 + L := by
      have h := Real.log_le_log hz₂_pos h21
      rw [Real.log_mul h4Q_pos.ne' hz₁_pos.ne', Real.log_mul (by norm_num) hQ_pos.ne'] at h
      dsimp [L]; linarith
    have habs : |Real.log ‖z₁‖ - Real.log ‖z₂‖| ≤ Real.log 4 + L :=
      abs_le.mpr ⟨by linarith, hlog1⟩
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have ha_Δ : M * L ≤ (a : ℝ) * Δ.re := by
      calc M * L ≤ 1 * Δ.re := by linarith
        _ ≤ (a : ℝ) * Δ.re := mul_le_mul_of_nonneg_right ha1 (by nlinarith)
    have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    let k := Nat.ceil |(r : ℝ)|
    have hexp_le : (r : ℝ) * (Real.log ‖z₁‖ - Real.log ‖z₂‖) + -(a : ℝ) * Δ.re ≤
        Real.log ((4 : ℝ) ^ k / ‖Q‖ ^ 2) := by
      have h1 : (r : ℝ) * (Real.log ‖z₁‖ - Real.log ‖z₂‖) ≤
          |(r : ℝ)| * (Real.log 4 + L) := by
        calc (r : ℝ) * (Real.log ‖z₁‖ - Real.log ‖z₂‖)
            ≤ |(r : ℝ) * (Real.log ‖z₁‖ - Real.log ‖z₂‖)| := le_abs_self _
          _ = |(r : ℝ)| * |Real.log ‖z₁‖ - Real.log ‖z₂‖| := abs_mul _ _
          _ ≤ |(r : ℝ)| * (Real.log 4 + L) := mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      have h2 : |(r : ℝ)| * Real.log 4 ≤ (k : ℝ) * Real.log 4 :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil _) hlog4_nn
      have h3 : Real.log ((4 : ℝ) ^ k / ‖Q‖ ^ 2) = (k : ℝ) * Real.log 4 - 2 * L := by
        rw [Real.log_div (pow_ne_zero _ (by norm_num)) (sq_pos_of_pos hQ_pos).ne',
          Real.log_pow, Real.log_pow]
        dsimp [L]
      rw [h3]
      have h1' : (r : ℝ) * (Real.log ‖z₁‖ - Real.log ‖z₂‖) ≤
          |(r : ℝ)| * Real.log 4 + |(r : ℝ)| * L := by
        linarith [h1, mul_add |(r : ℝ)| (Real.log 4) L]
      have h4 : |(r : ℝ)| * L + 2 * L ≤ M * L := by
        linarith [mul_le_mul_of_nonneg_right hr_M hL_pos.le, add_mul |(r : ℝ)| 2 L]
      linarith [h1', h2, h4, ha_Δ]
    exact (Real.exp_le_exp.mpr hexp_le).trans_eq
      (Real.exp_log (div_pos (pow_pos (by norm_num) _) (sq_pos_of_pos hQ_pos)))
  -- Coordinatewise bounds for Left and Right fast profiles
  let C_L : Fin S.left.count → ℝ := fun j =>
    36 * (4 : ℝ) ^ (Nat.ceil |((S.leftPower j : ℚ) : ℝ)|) *
      ((Nat.ceil |((S.leftPower j : ℚ) : ℝ)| + 2).factorial : ℝ)
  let C_R : Fin S.right.count → ℝ := fun j =>
    36 * (4 : ℝ) ^ (Nat.ceil |((S.rightPower j : ℚ) : ℝ)|) *
      ((Nat.ceil |((S.rightPower j : ℚ) : ℝ)| + 2).factorial : ℝ)
  have hCL_le_sum : ∀ j : Fin S.left.count, C_L j ≤ roomFastPathFactor D := by
    intro j
    have hM_nn : 0 ≤ passageMargin D := hM_pos.le
    have hsumL : C_L j ≤ ∑ i : Fin D.left.count,
        36 * (4 : ℝ) ^ (Nat.ceil |((D.leftPower i : ℚ) : ℝ)|) *
          ((Nat.ceil |((D.leftPower i : ℚ) : ℝ)| + 2).factorial : ℝ) :=
      Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j)
    have hsumR : 0 ≤ ∑ i : Fin D.right.count,
        36 * (4 : ℝ) ^ (Nat.ceil |((D.rightPower i : ℚ) : ℝ)|) *
          ((Nat.ceil |((D.rightPower i : ℚ) : ℝ)| + 2).factorial : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    dsimp [roomFastPathFactor]
    linarith
  have hCR_le_sum : ∀ j : Fin S.right.count, C_R j ≤ roomFastPathFactor D := by
    intro j
    have hM_nn : 0 ≤ passageMargin D := hM_pos.le
    have hsumL : 0 ≤ ∑ i : Fin D.left.count,
        36 * (4 : ℝ) ^ (Nat.ceil |((D.leftPower i : ℚ) : ℝ)|) *
          ((Nat.ceil |((D.leftPower i : ℚ) : ℝ)| + 2).factorial : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsumR : C_R j ≤ ∑ i : Fin D.right.count,
        36 * (4 : ℝ) ^ (Nat.ceil |((D.rightPower i : ℚ) : ℝ)|) *
          ((Nat.ceil |((D.rightPower i : ℚ) : ℝ)| + 2).factorial : ℝ) :=
      Finset.single_le_sum (fun _ _ => by positivity) (Finset.mem_univ j)
    dsimp [roomFastPathFactor]
    linarith
  have hsum_CL_CR : (∑ j, C_L j) + (∑ j, C_R j) ≤ roomFastPathFactor D := by
    have hM_nn : 0 ≤ passageMargin D := hM_pos.le
    have eqL : (∑ j, C_L j) = ∑ j : Fin D.left.count,
        36 * (4 : ℝ) ^ (Nat.ceil |((D.leftPower j : ℚ) : ℝ)|) *
          ((Nat.ceil |((D.leftPower j : ℚ) : ℝ)| + 2).factorial : ℝ) := rfl
    have eqR : (∑ j, C_R j) = ∑ j : Fin D.right.count,
        36 * (4 : ℝ) ^ (Nat.ceil |((D.rightPower j : ℚ) : ℝ)|) *
          ((Nat.ceil |((D.rightPower j : ℚ) : ℝ)| + 2).factorial : ℝ) := rfl
    rw [eqL, eqR]
    dsimp [roomFastPathFactor]
    linarith
  -- Left coordinate bounds on [0, 1/3] and [1/3, 1]
  have hleft_coord : ∀ (j : Fin S.left.count),
      (∀ τ ∈ Icc (0 : ℝ) 1, ‖passageLeftProfiles S q δ (w τ) e j‖ ≤ C_L j * ‖e‖) ∧
      (∀ τ ∈ Icc (0 : ℝ) (1 / 3),
        ‖passageLeftProfiles S q δ (w τ) e j‖ * ‖w' τ‖ ≤
          (12 * (4 : ℝ) ^ (Nat.ceil |((S.leftPower j : ℚ) : ℝ)|) *
            ((Nat.ceil |((S.leftPower j : ℚ) : ℝ)| + 2).factorial : ℝ) * ‖e‖) *
            ((3 * smoothStepDeriv (3 * τ) * M * L) /
              (1 + smoothStep (3 * τ) * M * L) ^ 2)) ∧
      (∀ τ ∈ Icc (1 / 3 : ℝ) 1,
        ‖passageLeftProfiles S q δ (w τ) e j‖ * ‖w' τ‖ ≤
          (4 : ℝ) ^ (Nat.ceil |((S.leftPower j : ℚ) : ℝ)|) * ‖e‖) := by
    intro j
    let k := Nat.ceil |((S.leftPower j : ℚ) : ℝ)|
    have hβ_M : |((S.leftPower j : ℚ) : ℝ)| + 2 ≤ M := by
      dsimp [M, D]; unfold passageMargin additiveBRoomData; dsimp only
      have h1 : |((S.leftPower j : ℚ) : ℝ)| ≤ ∑ i : Fin S.left.count, |((S.leftPower i : ℚ) : ℝ)| :=
        Finset.single_le_sum (f := fun i : Fin S.left.count => |((S.leftPower i : ℚ) : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have h2 : 0 ≤ ∑ i : Fin S.right.count, |((S.rightPower i : ℚ) : ℝ)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have h13 : ∀ τ ∈ Icc (0 : ℝ) (1 / 3),
        ‖passageLeftProfiles S q δ (w τ) e j‖ ≤
          3 * (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖e‖ ∧
        ‖passageLeftProfiles S q δ (w τ) e j‖ * ‖w' τ‖ ≤
          (12 * (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖e‖) *
            ((3 * smoothStepDeriv (3 * τ) * M * L) /
              (1 + smoothStep (3 * τ) * M * L) ^ 2) := by
      intro τ hτ
      have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
      obtain ⟨heq, hnear, hw'_le2⟩ := hw_pt τ hτ01
      have hw_lo : ‖q‖ / 2 ≤ ‖w τ‖ := (hw_reg τ hτ01).2.2.2.1
      have hw_pos : 0 < ‖w τ‖ := by linarith only [hq_pos, hw_lo]
      have hw_ne : w τ ≠ 0 := norm_pos_iff.mp hw_pos
      obtain ⟨hh_Icc, hhd_Icc⟩ := hstep_Icc (3 * τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      let u := smoothStep (3 * τ) * M * L
      have hu_nn : 0 ≤ u := by dsimp [u]; positivity [hh_Icc.1]
      have hA_eq : additiveBActionPath M q Q τ =
          q + (smoothStep (3 * τ) : ℂ) * ((M : ℂ) * Complex.log Q) := by
        unfold additiveBActionPath; exact ite_eq_left hτ.2
      have hA_re : (additiveBActionPath M q Q τ - q).re = u := by
        rw [hA_eq, add_sub_cancel_left]
        simp [Complex.mul_re, hlogQ_re, u, mul_assoc]
      have hA_norm : ‖additiveBActionPath M q Q τ‖ ≤ ‖q‖ + 2 * u := by
        rw [hA_eq]
        calc ‖q + (smoothStep (3 * τ) : ℂ) * ((M : ℂ) * Complex.log Q)‖
            ≤ ‖q‖ + ‖(smoothStep (3 * τ) : ℂ) * ((M : ℂ) * Complex.log Q)‖ := norm_add_le _ _
          _ = ‖q‖ + smoothStep (3 * τ) * M * ‖Complex.log Q‖ := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg hh_Icc.1, Real.norm_eq_abs, abs_of_pos hM_pos]
              ring
          _ ≤ ‖q‖ + 2 * u := by
              dsimp [u]
              have := mul_le_mul_of_nonneg_left hlogQ_norm (mul_nonneg hh_Icc.1 hM_pos.le)
              linarith
      have hw_B1 : ‖w τ‖ ≤ 4 * (1 + u) * ‖q‖ := by
        have h1 := norm_sub_norm_le (w τ) (additiveBActionPath M q Q τ)
        have h2 : ‖w τ‖ ≤ 2 * (‖q‖ + 2 * u) := by linarith [norm_nonneg (additiveBActionPath M q Q τ)]
        nlinarith
      have hw_B2 : ‖q‖ ≤ 4 * (1 + u) * ‖w τ‖ := by nlinarith
      have hpow_bd : ‖Complex.exp (((S.leftPower j : ℚ) : ℂ) * (Complex.log (w τ) - Complex.log q))‖ ≤
          (4 : ℝ) ^ k * (1 + u) ^ k := by
        have h := norm_exp_rat_mul_log_sub_le_local hw_ne hq_ne
          (B := 4 * (1 + u)) (by linarith) hw_B1 hw_B2 (S.leftPower j)
        rwa [mul_pow] at h
      have hexp_bd : ‖Complex.exp (-(S.left.weight j : ℂ) * (AdditiveA.complexAction q δ (w τ) - q))‖ ≤
          Real.exp (-u) := by
        rw [heq, Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : (-(S.left.weight j : ℂ) * (additiveBActionPath M q Q τ - q)).re =
            -(S.left.weight j : ℝ) * u := by simp [Complex.mul_re, hA_re]
        rw [hre]
        have hw1 : (1 : ℝ) ≤ (S.left.weight j : ℝ) := by exact_mod_cast S.left.positive j
        nlinarith
      have hEj_u : ‖passageLeftProfiles S q δ (w τ) e j‖ ≤
          ‖e‖ * (4 : ℝ) ^ k * ((1 + u) ^ k * Real.exp (-u)) := by
        unfold passageLeftProfiles
        rw [norm_mul, norm_mul]
        calc ‖e j‖ * ‖Complex.exp (((S.leftPower j : ℚ) : ℂ) * (Complex.log (w τ) - Complex.log q))‖ *
              ‖Complex.exp (-(S.left.weight j : ℂ) * (AdditiveA.complexAction q δ (w τ) - q))‖
            ≤ (‖e‖ * ((4 : ℝ) ^ k * (1 + u) ^ k)) * Real.exp (-u) :=
              mul_le_mul (mul_le_mul (norm_le_pi_norm e j) hpow_bd (norm_nonneg _) (norm_nonneg e))
                hexp_bd (norm_nonneg _) (by positivity)
          _ = ‖e‖ * (4 : ℝ) ^ k * ((1 + u) ^ k * Real.exp (-u)) := by ring
      obtain ⟨hu_sup, hu_div⟩ := one_add_pow_mul_exp_neg_bounds_local k hu_nn
      have hsup_j : ‖passageLeftProfiles S q δ (w τ) e j‖ ≤
          3 * (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖e‖ := by
        calc ‖passageLeftProfiles S q δ (w τ) e j‖
            ≤ ‖e‖ * (4 : ℝ) ^ k * (3 * ((k + 2).factorial : ℝ)) :=
              hEj_u.trans (mul_le_mul_of_nonneg_left hu_sup (by positivity))
          _ = 3 * (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖e‖ := by ring
      have hsd_nn : 0 ≤ smoothStepDeriv (3 * τ) := by
        unfold smoothStepDeriv
        nlinarith [hτ.1, hτ.2]
      have hA'_norm : ‖additiveBActionPathDeriv M q Q τ‖ ≤
          2 * (3 * smoothStepDeriv (3 * τ) * M * L) := by
        unfold additiveBActionPathDeriv
        rw [ite_eq_left hτ.2]
        rw [norm_mul, norm_mul, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg hsd_nn, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hM_pos]
        have := mul_le_mul_of_nonneg_left hlogQ_norm
          (by positivity : 0 ≤ 3 * smoothStepDeriv (3 * τ) * M)
        linarith
      have hw'_u : ‖w' τ‖ ≤ 4 * (3 * smoothStepDeriv (3 * τ) * M * L) := by linarith
      have hint_j : ‖passageLeftProfiles S q δ (w τ) e j‖ * ‖w' τ‖ ≤
          (12 * (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖e‖) *
            ((3 * smoothStepDeriv (3 * τ) * M * L) / (1 + u) ^ 2) := by
        calc ‖passageLeftProfiles S q δ (w τ) e j‖ * ‖w' τ‖
            ≤ (‖e‖ * (4 : ℝ) ^ k * (3 * ((k + 2).factorial : ℝ) / (1 + u) ^ 2)) *
                (4 * (3 * smoothStepDeriv (3 * τ) * M * L)) :=
              mul_le_mul (hEj_u.trans (mul_le_mul_of_nonneg_left hu_div (by positivity)))
                hw'_u (norm_nonneg _) (by positivity)
          _ = (12 * (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖e‖) *
                ((3 * smoothStepDeriv (3 * τ) * M * L) / (1 + u) ^ 2) := by ring
      exact ⟨hsup_j, hint_j⟩
    have h31 : ∀ τ ∈ Icc (1 / 3 : ℝ) 1,
        ‖passageLeftProfiles S q δ (w τ) e j‖ ≤ (4 : ℝ) ^ k * ‖e‖ / ‖Q‖ ^ 2 := by
      intro τ hτ
      have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
      obtain ⟨heq, _, _⟩ := hw_pt τ hτ01
      have hw_lo : ‖q‖ / 2 ≤ ‖w τ‖ := (hw_reg τ hτ01).2.2.2.1
      have hw_hi : ‖w τ‖ ≤ 2 * ‖Q‖ := (hw_reg τ hτ01).2.2.2.2.1
      have hw_ne : w τ ≠ 0 := norm_pos_iff.mp (by linarith only [hq_pos, hw_lo])
      have hQq_sub : Q.re - q.re = (Q - q).re := (Complex.sub_re Q q).symm
      have hΔ_re : M * L ≤ (additiveBActionPath M q Q τ - q).re := by
        unfold additiveBActionPath
        split_ifs with hc1 hc2
        · have hτ_eq : τ = 1 / 3 := le_antisymm hc1 hτ.1
          rw [hτ_eq]
          have h3 : (3 : ℝ) * (1 / 3) = 1 := by ring
          rw [h3, hs1]
          simp [Complex.mul_re, hlogQ_re]
        · obtain ⟨hh_Icc, _⟩ := hstep_Icc (3 * τ - 1) ⟨by linarith, by linarith⟩
          have hre_mid : 0 ≤ (Q - q - 2 * ((M : ℂ) * Complex.log Q)).re := by
            have hrew0 : (Q - q - 2 * ((M : ℂ) * Complex.log Q)).re =
                (Q - q).re - 2 * (M * L) := by
              simp [Complex.sub_re, Complex.mul_re, hlogQ_re]
            rw [hrew0]
            linarith [hQq_re, mul_pos hM_pos hL_pos]
          have hrew1 : (q + (M : ℂ) * Complex.log Q +
              (smoothStep (3 * τ - 1) : ℂ) * (Q - q - 2 * ((M : ℂ) * Complex.log Q)) - q).re =
              M * L + smoothStep (3 * τ - 1) * (Q - q - 2 * ((M : ℂ) * Complex.log Q)).re := by
            simp [Complex.add_re, Complex.sub_re, Complex.mul_re, hlogQ_re]
            ring
          rw [hrew1]
          linarith [mul_nonneg hh_Icc.1 hre_mid]
        · obtain ⟨hh_Icc, _⟩ := hstep_Icc (3 * τ - 2) ⟨by linarith, by linarith [hτ.2]⟩
          have hstep_ge : -(1 : ℝ) ≤ smoothStep (3 * τ - 2) - 1 := by linarith [hh_Icc.1]
          have hmul_ge : -(1 : ℝ) * (M * L) ≤ (smoothStep (3 * τ - 2) - 1) * (M * L) :=
            mul_le_mul_of_nonneg_right hstep_ge (mul_nonneg hM_pos.le hL_pos.le)
          have hrew : (Q - (M : ℂ) * Complex.log Q +
              (smoothStep (3 * τ - 2) : ℂ) * ((M : ℂ) * Complex.log Q) - q).re =
              (Q - q).re + (smoothStep (3 * τ - 2) - 1) * (M * L) := by
            simp [Complex.add_re, Complex.sub_re, Complex.mul_re, hlogQ_re]
            ring
          rw [hrew]
          linarith [hQq_re, hmul_ge, mul_pos hM_pos hL_pos]
      have hdec := hmargin_decay hw_ne hq_ne
        (by nlinarith only [hw_hi, hq_pos, hq3, hQ_gt1000])
        (by nlinarith only [hw_lo, hq_pos, hQ_gt1000])
        (S.leftPower j) hβ_M (S.left.positive j) (Δ := additiveBActionPath M q Q τ - q) hΔ_re
      unfold passageLeftProfiles
      rw [heq, norm_mul, norm_mul, mul_assoc]
      calc ‖e j‖ * (‖Complex.exp (((S.leftPower j : ℚ) : ℂ) * (Complex.log (w τ) - Complex.log q))‖ *
            ‖Complex.exp (-(S.left.weight j : ℂ) * (additiveBActionPath M q Q τ - q))‖)
          ≤ ‖e‖ * ((4 : ℝ) ^ k / ‖Q‖ ^ 2) :=
            mul_le_mul (norm_le_pi_norm e j) hdec (by positivity) (norm_nonneg e)
        _ = (4 : ℝ) ^ k * ‖e‖ / ‖Q‖ ^ 2 := by ring
    refine ⟨fun τ hτ => ?_, fun τ hτ => (h13 τ hτ).2, fun τ hτ => ?_⟩
    · by_cases hle : τ ≤ 1 / 3
      · have h := (h13 τ ⟨hτ.1, hle⟩).1
        have hnn : 0 ≤ (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖e‖ := by positivity
        dsimp [C_L]
        linarith
      · have h := h31 τ ⟨by linarith, hτ.2⟩
        have hQ2_ge1 : 1 ≤ ‖Q‖ ^ 2 := by nlinarith
        have hfac_ge1 : (1 : ℝ) ≤ ((k + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
        have hle1 : (4 : ℝ) ^ k * ‖e‖ / ‖Q‖ ^ 2 ≤ (4 : ℝ) ^ k * ‖e‖ :=
          div_le_self (by positivity) hQ2_ge1
        have hle2 : (4 : ℝ) ^ k * 1 * ‖e‖ ≤ (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖e‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_ge1 (by positivity)) (norm_nonneg e)
        have hnn : 0 ≤ (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖e‖ := by positivity
        dsimp [C_L]
        linarith
    · have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
      have hsp := (hw_reg τ hτ01).2.2.2.2.2.1
      calc ‖passageLeftProfiles S q δ (w τ) e j‖ * ‖w' τ‖
          ≤ ((4 : ℝ) ^ k * ‖e‖ / ‖Q‖ ^ 2) * (36 * (1 + ‖Q‖)) :=
            mul_le_mul (h31 τ hτ) hsp (norm_nonneg _) (by positivity)
        _ = ((4 : ℝ) ^ k * ‖e‖) * (36 * (1 + ‖Q‖) / ‖Q‖ ^ 2) := by ring
        _ ≤ ((4 : ℝ) ^ k * ‖e‖) * 1 := mul_le_mul_of_nonneg_left hsp_Q2 (by positivity)
        _ = (4 : ℝ) ^ k * ‖e‖ := mul_one _
  -- Right coordinate bounds on [0, 2/3] and [2/3, 1]
  have hright_coord : ∀ (j : Fin S.right.count),
      (∀ τ ∈ Icc (0 : ℝ) 1, ‖passageRightProfiles S q Q δ (w τ) d j‖ ≤ C_R j * ‖d‖) ∧
      (∀ τ ∈ Icc (0 : ℝ) (2 / 3),
        ‖passageRightProfiles S q Q δ (w τ) d j‖ * ‖w' τ‖ ≤
          (4 : ℝ) ^ (Nat.ceil |((S.rightPower j : ℚ) : ℝ)|) * ‖d‖) ∧
      (∀ τ ∈ Icc (2 / 3 : ℝ) 1,
        ‖passageRightProfiles S q Q δ (w τ) d j‖ * ‖w' τ‖ ≤
          (4 * (4 : ℝ) ^ (Nat.ceil |((S.rightPower j : ℚ) : ℝ)|) * ‖d‖) *
            (Real.exp (-((1 - smoothStep (3 * τ - 2)) * M * L)) *
              (3 * smoothStepDeriv (3 * τ - 2) * M * L))) := by
    intro j
    let k := Nat.ceil |((S.rightPower j : ℚ) : ℝ)|
    have hν_M : |((S.rightPower j : ℚ) : ℝ)| + 2 ≤ M := by
      dsimp [M, D]; unfold passageMargin additiveBRoomData; dsimp only
      have h1 : 0 ≤ ∑ i : Fin S.left.count, |((S.leftPower i : ℚ) : ℝ)| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h2 : |((S.rightPower j : ℚ) : ℝ)| ≤ ∑ i : Fin S.right.count, |((S.rightPower i : ℚ) : ℝ)| :=
        Finset.single_le_sum (f := fun i : Fin S.right.count => |((S.rightPower i : ℚ) : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      linarith
    have h02 : ∀ τ ∈ Icc (0 : ℝ) (2 / 3),
        ‖passageRightProfiles S q Q δ (w τ) d j‖ ≤ (4 : ℝ) ^ k * ‖d‖ / ‖Q‖ ^ 2 := by
      intro τ hτ
      have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
      obtain ⟨heq, _, _⟩ := hw_pt τ hτ01
      have hw_lo : ‖q‖ / 2 ≤ ‖w τ‖ := (hw_reg τ hτ01).2.2.2.1
      have hw_hi : ‖w τ‖ ≤ 2 * ‖Q‖ := (hw_reg τ hτ01).2.2.2.2.1
      have hw_ne : w τ ≠ 0 := norm_pos_iff.mp (by linarith only [hq_pos, hw_lo])
      have hΔ_re : M * L ≤ (Q - additiveBActionPath M q Q τ).re := by
        unfold additiveBActionPath
        split_ifs with hc1 hc2
        · obtain ⟨hh_Icc, _⟩ := hstep_Icc (3 * τ) ⟨by linarith [hτ.1], by linarith⟩
          have hmul_le : smoothStep (3 * τ) * (M * L) ≤ 1 * (M * L) :=
            mul_le_mul_of_nonneg_right hh_Icc.2 (mul_nonneg hM_pos.le hL_pos.le)
          have hrew : (Q - (q + (smoothStep (3 * τ) : ℂ) * ((M : ℂ) * Complex.log Q))).re =
              (Q - q).re - smoothStep (3 * τ) * (M * L) := by
            simp [Complex.sub_re, Complex.add_re, Complex.mul_re, hlogQ_re]
            ring
          rw [hrew]
          linarith [hQq_re, hmul_le, mul_pos hM_pos hL_pos]
        · obtain ⟨hh_Icc, _⟩ := hstep_Icc (3 * τ - 1) ⟨by linarith, by linarith [hτ.2]⟩
          have h1h : 0 ≤ 1 - smoothStep (3 * τ - 1) := by linarith [hh_Icc.2]
          have hre_mid : 0 ≤ (Q - q - 2 * ((M : ℂ) * Complex.log Q)).re := by
            have hrew0 : (Q - q - 2 * ((M : ℂ) * Complex.log Q)).re =
                (Q - q).re - 2 * (M * L) := by
              simp [Complex.sub_re, Complex.mul_re, hlogQ_re]
            rw [hrew0]
            linarith [hQq_re, mul_pos hM_pos hL_pos]
          have hrew : (Q - (q + (M : ℂ) * Complex.log Q +
              (smoothStep (3 * τ - 1) : ℂ) * (Q - q - 2 * ((M : ℂ) * Complex.log Q)))).re =
              M * L + (1 - smoothStep (3 * τ - 1)) * (Q - q - 2 * ((M : ℂ) * Complex.log Q)).re := by
            simp [Complex.sub_re, Complex.add_re, Complex.mul_re, hlogQ_re]
            ring
          rw [hrew]
          linarith [mul_nonneg h1h hre_mid]
        · exfalso; exact hc2 hτ.2
      have hdec := hmargin_decay hw_ne hQ_ne
        (by nlinarith only [hw_hi, hQ_pos, hQ_gt1000])
        (by nlinarith only [hw_lo, hq3, hQ_pos, hQ_gt1000])
        (S.rightPower j) hν_M (S.right.positive j) (Δ := Q - additiveBActionPath M q Q τ) hΔ_re
      unfold passageRightProfiles
      rw [heq, norm_mul, norm_mul, mul_assoc]
      calc ‖d j‖ * (‖Complex.exp (((S.rightPower j : ℚ) : ℂ) * (Complex.log (w τ) - Complex.log Q))‖ *
            ‖Complex.exp (-(S.right.weight j : ℂ) * (Q - additiveBActionPath M q Q τ))‖)
          ≤ ‖d‖ * ((4 : ℝ) ^ k / ‖Q‖ ^ 2) :=
            mul_le_mul (norm_le_pi_norm d j) hdec (by positivity) (norm_nonneg d)
        _ = (4 : ℝ) ^ k * ‖d‖ / ‖Q‖ ^ 2 := by ring
    have h23 : ∀ τ ∈ Icc (2 / 3 : ℝ) 1,
        ‖passageRightProfiles S q Q δ (w τ) d j‖ ≤ (4 : ℝ) ^ k * ‖d‖ ∧
        ‖passageRightProfiles S q Q δ (w τ) d j‖ * ‖w' τ‖ ≤
          (4 * (4 : ℝ) ^ k * ‖d‖) *
            (Real.exp (-((1 - smoothStep (3 * τ - 2)) * M * L)) *
              (3 * smoothStepDeriv (3 * τ - 2) * M * L)) := by
      intro τ hτ
      have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hτ.1], hτ.2⟩
      obtain ⟨heq, hnear, hw'_le2⟩ := hw_pt τ hτ01
      have hw_hi := (hw_reg τ hτ01).2.2.2.2.1
      obtain ⟨hh_Icc, _⟩ := hstep_Icc (3 * τ - 2) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
      let v := (1 - smoothStep (3 * τ - 2)) * M * L
      have hv_nn : 0 ≤ v := mul_nonneg (mul_nonneg (by linarith [hh_Icc.2]) hM_pos.le) hL_pos.le
      have hA_eq : additiveBActionPath M q Q τ =
          Q - ((1 - smoothStep (3 * τ - 2)) : ℝ) * ((M : ℂ) * Complex.log Q) := by
        unfold additiveBActionPath
        split_ifs with hc1 hc2
        · exfalso; linarith [hτ.1]
        · have hτ_eq : τ = 2 / 3 := le_antisymm hc2 hτ.1
          rw [hτ_eq]
          have c1 : (3 : ℝ) * (2 / 3) - 1 = 1 := by ring
          have c2 : (3 : ℝ) * (2 / 3) - 2 = 0 := by ring
          rw [c1, c2, hs1, hs0]
          push_cast; ring
        · push_cast; ring
      have hQA_re : (Q - additiveBActionPath M q Q τ).re = v := by
        rw [hA_eq, sub_sub_cancel]
        simp [Complex.mul_re, hlogQ_re, v, mul_assoc]
      have hA_lo : 3 / 4 * ‖Q‖ ≤ ‖additiveBActionPath M q Q τ‖ := by
        rw [hA_eq]
        have hsub := norm_sub_norm_le Q
          (((1 - smoothStep (3 * τ - 2)) : ℝ) * ((M : ℂ) * Complex.log Q))
        have hstep_le : ‖((1 - smoothStep (3 * τ - 2)) : ℝ) * ((M : ℂ) * Complex.log Q)‖ ≤ ‖Q‖ / 4 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hh_Icc.2])]
          calc (1 - smoothStep (3 * τ - 2)) * ‖(M : ℂ) * Complex.log Q‖
              ≤ 1 * (‖Q‖ / 4) := mul_le_mul (by linarith [hh_Icc.1]) hS_norm (norm_nonneg _) zero_le_one
            _ = ‖Q‖ / 4 := one_mul _
        linarith
      have hw_Q_lo : 1 / 2 * ‖Q‖ ≤ ‖w τ‖ := by
        have h := norm_sub_norm_le (additiveBActionPath M q Q τ) (w τ)
        rw [norm_sub_rev] at h
        linarith
      have hw_ne : w τ ≠ 0 := norm_pos_iff.mp (by linarith)
      have hpow_bd : ‖Complex.exp (((S.rightPower j : ℚ) : ℂ) * (Complex.log (w τ) - Complex.log Q))‖ ≤
          (4 : ℝ) ^ k :=
        norm_exp_rat_mul_log_sub_le_local hw_ne hQ_ne (B := 4) (by norm_num)
          (by linarith) (by linarith) (S.rightPower j)
      have hexp_bd : ‖Complex.exp (-(S.right.weight j : ℂ) * (Q - AdditiveA.complexAction q δ (w τ)))‖ ≤
          Real.exp (-v) := by
        rw [heq, Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        have hre : (-(S.right.weight j : ℂ) * (Q - additiveBActionPath M q Q τ)).re =
            -(S.right.weight j : ℝ) * v := by simp [Complex.mul_re, hQA_re]
        rw [hre]
        have hw1 : (1 : ℝ) ≤ (S.right.weight j : ℝ) := by exact_mod_cast S.right.positive j
        nlinarith
      have hHj_v : ‖passageRightProfiles S q Q δ (w τ) d j‖ ≤ (4 : ℝ) ^ k * ‖d‖ * Real.exp (-v) := by
        unfold passageRightProfiles
        rw [norm_mul, norm_mul]
        calc ‖d j‖ * ‖Complex.exp (((S.rightPower j : ℚ) : ℂ) * (Complex.log (w τ) - Complex.log Q))‖ *
              ‖Complex.exp (-(S.right.weight j : ℂ) * (Q - AdditiveA.complexAction q δ (w τ)))‖
            ≤ (‖d‖ * (4 : ℝ) ^ k) * Real.exp (-v) :=
              mul_le_mul (mul_le_mul (norm_le_pi_norm d j) hpow_bd (norm_nonneg _) (norm_nonneg d))
                hexp_bd (norm_nonneg _) (by positivity)
          _ = (4 : ℝ) ^ k * ‖d‖ * Real.exp (-v) := by ring
      have hsup_j : ‖passageRightProfiles S q Q δ (w τ) d j‖ ≤ (4 : ℝ) ^ k * ‖d‖ := by
        have hv1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        exact hHj_v.trans (mul_le_of_le_one_right (by positivity) hv1)
      have hsd_nn : 0 ≤ smoothStepDeriv (3 * τ - 2) := by
        unfold smoothStepDeriv
        nlinarith [hτ.1, hτ.2]
      have hA'_norm : ‖additiveBActionPathDeriv M q Q τ‖ ≤
          2 * (3 * smoothStepDeriv (3 * τ - 2) * M * L) := by
        unfold additiveBActionPathDeriv
        split_ifs with hc1 hc2
        · exfalso; linarith [hτ.1]
        · have hτ_eq : τ = 2 / 3 := le_antisymm hc2 hτ.1
          rw [hτ_eq]
          have c1 : (3 : ℝ) * (2 / 3) - 1 = 1 := by ring
          have c2 : (3 : ℝ) * (2 / 3) - 2 = 0 := by ring
          rw [c1, c2]
          unfold smoothStepDeriv
          norm_num
        · rw [norm_mul, norm_mul, Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg hsd_nn, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hM_pos]
          have := mul_le_mul_of_nonneg_left hlogQ_norm
            (by positivity : 0 ≤ 3 * smoothStepDeriv (3 * τ - 2) * M)
          linarith
      have hw'_v : ‖w' τ‖ ≤ 4 * (3 * smoothStepDeriv (3 * τ - 2) * M * L) := by linarith
      have hint_j : ‖passageRightProfiles S q Q δ (w τ) d j‖ * ‖w' τ‖ ≤
          (4 * (4 : ℝ) ^ k * ‖d‖) * (Real.exp (-v) * (3 * smoothStepDeriv (3 * τ - 2) * M * L)) := by
        calc ‖passageRightProfiles S q Q δ (w τ) d j‖ * ‖w' τ‖
            ≤ ((4 : ℝ) ^ k * ‖d‖ * Real.exp (-v)) * (4 * (3 * smoothStepDeriv (3 * τ - 2) * M * L)) :=
              mul_le_mul hHj_v hw'_v (norm_nonneg _) (by positivity)
          _ = (4 * (4 : ℝ) ^ k * ‖d‖) *
                (Real.exp (-v) * (3 * smoothStepDeriv (3 * τ - 2) * M * L)) := by ring
      exact ⟨hsup_j, hint_j⟩
    refine ⟨fun τ hτ => ?_, fun τ hτ => ?_, fun τ hτ => (h23 τ hτ).2⟩
    · have hfac_ge1 : (1 : ℝ) ≤ ((k + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
      have hle2 : (4 : ℝ) ^ k * 1 * ‖d‖ ≤ (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖d‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_ge1 (by positivity)) (norm_nonneg d)
      have hnn : 0 ≤ (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖d‖ := by positivity
      by_cases hle : τ ≤ 2 / 3
      · have h := (h02 τ ⟨hτ.1, hle⟩).trans (div_le_self (by positivity) (by nlinarith : 1 ≤ ‖Q‖ ^ 2))
        dsimp [C_R]
        linarith
      · have h := (h23 τ ⟨by linarith, hτ.2⟩).1
        dsimp [C_R]
        linarith
    · have hτ01 : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1, by linarith [hτ.2]⟩
      have hsp := (hw_reg τ hτ01).2.2.2.2.2.1
      calc ‖passageRightProfiles S q Q δ (w τ) d j‖ * ‖w' τ‖
          ≤ ((4 : ℝ) ^ k * ‖d‖ / ‖Q‖ ^ 2) * (36 * (1 + ‖Q‖)) :=
            mul_le_mul (h02 τ hτ) hsp (norm_nonneg _) (by positivity)
        _ = ((4 : ℝ) ^ k * ‖d‖) * (36 * (1 + ‖Q‖) / ‖Q‖ ^ 2) := by ring
        _ ≤ ((4 : ℝ) ^ k * ‖d‖) * 1 := mul_le_mul_of_nonneg_left hsp_Q2 (by positivity)
        _ = (4 : ℝ) ^ k * ‖d‖ := mul_one _
  -- Assemble pointwise sup bounds
  have hsup_all : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖passageSlowProfiles S q Q (w τ) χ‖ ≤ roomSlowPathFactor D * ‖χ‖ ∧
      ‖passageLeftProfiles S q δ (w τ) e‖ ≤ roomFastPathFactor D * ‖e‖ ∧
      ‖passageRightProfiles S q Q δ (w τ) d‖ ≤ roomFastPathFactor D * ‖d‖ := by
    intro τ hτ
    obtain ⟨h1, _, _, h4⟩ := roomFactors_pos D
    refine ⟨?_, ?_, ?_⟩
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg χ))).mpr fun j => ?_
      unfold passageSlowProfiles
      rw [norm_mul]
      have hw_lo := (hw_reg τ hτ).2.2.2.1
      have hw_hi := (hw_reg τ hτ).2.2.2.2.1
      have hw_pos : 0 < ‖w τ‖ := by linarith
      let rj : ℝ := ((S.slow.exponent j : ℚ) : ℝ)
      have hexp_rj : ‖Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
          (Complex.log (w τ) - Complex.log (if S.slow.exponent j < 0 then q else Q)))‖ ≤
          Real.rpow 3 |rj| := by
        rw [Complex.norm_exp]
        have hre : (((S.slow.exponent j : ℚ) : ℂ) *
            (Complex.log (w τ) - Complex.log (if S.slow.exponent j < 0 then q else Q))).re =
            rj * (Real.log ‖w τ‖ - Real.log ‖if S.slow.exponent j < 0 then q else Q‖) := by
          simp [Complex.mul_re, Complex.sub_re, Complex.log_re, rj]
        rw [hre]
        have hrpow_log : Real.log (Real.rpow 3 |rj|) = |rj| * Real.log 3 :=
          Real.log_rpow (by norm_num) |rj|
        have hbound_log : rj * (Real.log ‖w τ‖ - Real.log ‖if S.slow.exponent j < 0 then q else Q‖) ≤
            |rj| * Real.log 3 := by
          split_ifs with hneg
          · have hrj_neg : rj < 0 := Rat.cast_lt_zero.mpr hneg
            have hlog_ge : -Real.log 3 ≤ Real.log ‖w τ‖ - Real.log ‖q‖ := by
              have hle : ‖q‖ ≤ 3 * ‖w τ‖ := by linarith only [hw_lo, hq_pos]
              have hl := Real.log_le_log hq_pos hle
              rw [Real.log_mul (by norm_num) hw_pos.ne'] at hl
              linarith
            rw [abs_of_neg hrj_neg]
            nlinarith
          · have hrj_nn : 0 ≤ rj := Rat.cast_nonneg.mpr (not_lt.mp hneg)
            have hlog_le : Real.log ‖w τ‖ - Real.log ‖Q‖ ≤ Real.log 3 := by
              have hle : ‖w τ‖ ≤ 3 * ‖Q‖ := by linarith only [hw_hi, hQ_pos]
              have hl := Real.log_le_log hw_pos hle
              rw [Real.log_mul (by norm_num) hQ_pos.ne'] at hl
              linarith
            rw [abs_of_nonneg hrj_nn]
            exact mul_le_mul_of_nonneg_left hlog_le hrj_nn
        exact (Real.exp_le_exp.mpr (hbound_log.trans_eq hrpow_log.symm)).trans_eq
          (Real.exp_log (Real.rpow_pos_of_pos (by norm_num) _))
      have hterm_le : Real.rpow 3 |rj| ≤ roomSlowPathFactor D := by
        change (3 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤ roomSlowPathFactor D
        dsimp [roomSlowPathFactor, D, additiveBRoomData]
        have hs : (3 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤
            ∑ i : Fin S.slow.count, (3 : ℝ) ^ |((S.slow.exponent i : ℚ) : ℝ)| :=
          Finset.single_le_sum
            (f := fun i : Fin S.slow.count => (3 : ℝ) ^ |((S.slow.exponent i : ℚ) : ℝ)|)
            (fun _ _ => Real.rpow_nonneg (by norm_num) _) (Finset.mem_univ j)
        linarith only [hs]
      calc ‖χ j‖ * ‖Complex.exp _‖ ≤ ‖χ‖ * Real.rpow 3 |rj| :=
            mul_le_mul (norm_le_pi_norm χ j) hexp_rj (norm_nonneg _) (norm_nonneg χ)
        _ ≤ ‖χ‖ * roomSlowPathFactor D := mul_le_mul_of_nonneg_left hterm_le (norm_nonneg χ)
        _ = roomSlowPathFactor D * ‖χ‖ := mul_comm _ _
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg e))).mpr fun j => ?_
      exact ((hleft_coord j).1 τ hτ).trans
        (mul_le_mul_of_nonneg_right (hCL_le_sum j) (norm_nonneg e))
    · refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg d))).mpr fun j => ?_
      exact ((hright_coord j).1 τ hτ).trans
        (mul_le_mul_of_nonneg_right (hCR_le_sum j) (norm_nonneg d))
  -- Continuity and integrability of the speed-weighted profile norms
  have hlog_cont : ContinuousOn (fun τ : ℝ => Complex.log (w τ)) (Icc (0 : ℝ) 1) := fun τ hτ =>
    (Complex.hasDerivAt_log (hw_reg τ hτ).2.1).continuousAt.comp_continuousWithinAt (hw_cont τ hτ)
  have hA_cont : ContinuousOn (additiveBActionPath M q Q) (Icc (0 : ℝ) 1) := by
    have hc_step : Continuous smoothStep := by unfold smoothStep; fun_prop
    have hc1 : ContinuousOn (additiveBActionPath M q Q) (Icc 0 (1 / 3)) := by
      have hm : Continuous (fun τ : ℝ => q + (smoothStep (3 * τ) : ℂ) * ((M : ℂ) * Complex.log Q)) :=
        continuous_const.add ((Complex.continuous_ofReal.comp (hc_step.comp (by fun_prop))).mul
          continuous_const)
      exact hm.continuousOn.congr fun τ hτ => by
        dsimp only; unfold additiveBActionPath
        split_ifs with h1 h2
        · rfl
        · exfalso; exact h1 hτ.2
        · exfalso; exact h1 hτ.2
    have hc2 : ContinuousOn (additiveBActionPath M q Q) (Icc (1 / 3) (2 / 3)) := by
      have hm : Continuous (fun τ : ℝ => (q + (M : ℂ) * Complex.log Q) +
          (smoothStep (3 * τ - 1) : ℂ) * (Q - q - 2 * ((M : ℂ) * Complex.log Q))) :=
        continuous_const.add ((Complex.continuous_ofReal.comp (hc_step.comp (by fun_prop))).mul
          continuous_const)
      refine hm.continuousOn.congr fun τ hτ => ?_
      dsimp only
      unfold additiveBActionPath
      split_ifs with h1 h2
      · have hτ_eq : τ = 1 / 3 := le_antisymm h1 hτ.1
        rw [hτ_eq]
        have c1 : (3 : ℝ) * (1 / 3) = 1 := by ring
        have c2 : (3 : ℝ) * (1 / 3) - 1 = 0 := by ring
        rw [c2, c1, hs1, hs0]; push_cast; ring
      · rfl
      · exfalso; exact h2 hτ.2
    have hc3 : ContinuousOn (additiveBActionPath M q Q) (Icc (2 / 3) 1) := by
      have hm : Continuous (fun τ : ℝ => (Q - (M : ℂ) * Complex.log Q) +
          (smoothStep (3 * τ - 2) : ℂ) * ((M : ℂ) * Complex.log Q)) :=
        continuous_const.add ((Complex.continuous_ofReal.comp (hc_step.comp (by fun_prop))).mul
          continuous_const)
      refine hm.continuousOn.congr fun τ hτ => ?_
      dsimp only
      unfold additiveBActionPath
      split_ifs with h1 h2
      · exfalso; linarith [hτ.1]
      · have hτ_eq : τ = 2 / 3 := le_antisymm h2 hτ.1
        rw [hτ_eq]
        have c1 : (3 : ℝ) * (2 / 3) - 1 = 1 := by ring
        have c2 : (3 : ℝ) * (2 / 3) - 2 = 0 := by ring
        rw [c1, c2, hs1, hs0]; push_cast; ring
      · rfl
    exact continuousOn_Icc_glue_local (by norm_num) (by norm_num)
      (continuousOn_Icc_glue_local (by norm_num) (by norm_num) hc1 hc2) hc3
  have hact_cont : ContinuousOn (fun τ : ℝ => AdditiveA.complexAction q δ (w τ)) (Icc (0 : ℝ) 1) :=
    hA_cont.congr fun τ hτ => (hw_pt τ hτ).1
  have hE_cont : ContinuousOn (fun τ : ℝ => passageLeftProfiles S q δ (w τ) e) (Icc (0 : ℝ) 1) := by
    rw [continuousOn_pi]
    intro j
    unfold passageLeftProfiles
    exact (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hlog_cont.sub continuousOn_const)))).mul
      (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hact_cont.sub continuousOn_const)))
  have hH_cont : ContinuousOn (fun τ : ℝ => passageRightProfiles S q Q δ (w τ) d) (Icc (0 : ℝ) 1) := by
    rw [continuousOn_pi]
    intro j
    unfold passageRightProfiles
    exact (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (hlog_cont.sub continuousOn_const)))).mul
      (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (continuousOn_const.sub hact_cont)))
  let integrand : ℝ → ℝ := fun τ =>
    (‖passageLeftProfiles S q δ (w τ) e‖ + ‖passageRightProfiles S q Q δ (w τ) d‖) * ‖w' τ‖
  have hint_cont : ContinuousOn integrand (Icc (0 : ℝ) 1) :=
    ((continuous_norm.comp_continuousOn hE_cont).add
      (continuous_norm.comp_continuousOn hH_cont)).mul
      (continuous_norm.comp_continuousOn hw'_cont)
  have hint_int : IntervalIntegrable integrand MeasureTheory.volume 0 1 :=
    hint_cont.intervalIntegrable_of_Icc zero_le_one
  -- Integral of each Left coordinate
  have hint_left_j : ∀ j : Fin S.left.count,
      ∫ τ in (0 : ℝ)..1, ‖passageLeftProfiles S q δ (w τ) e j‖ * ‖w' τ‖ ≤ C_L j * ‖e‖ := by
    intro j
    let k := Nat.ceil |((S.leftPower j : ℚ) : ℝ)|
    let gL : ℝ → ℝ := fun τ => ‖passageLeftProfiles S q δ (w τ) e j‖ * ‖w' τ‖
    have hgL_cont : ContinuousOn gL (Icc (0 : ℝ) 1) :=
      (continuous_norm.comp_continuousOn ((continuousOn_pi.mp hE_cont) j)).mul
        (continuous_norm.comp_continuousOn hw'_cont)
    have hgL_int : IntervalIntegrable gL MeasureTheory.volume 0 1 :=
      hgL_cont.intervalIntegrable_of_Icc zero_le_one
    have hgL_13 : IntervalIntegrable gL MeasureTheory.volume 0 (1 / 3) :=
      (hgL_cont.mono (fun τ hτ => ⟨hτ.1, by linarith [hτ.2]⟩)).intervalIntegrable_of_Icc (by norm_num)
    have hgL_31 : IntervalIntegrable gL MeasureTheory.volume (1 / 3) 1 :=
      (hgL_cont.mono (fun τ hτ => ⟨by linarith [hτ.1], hτ.2⟩)).intervalIntegrable_of_Icc (by norm_num)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hgL_13 hgL_31).symm
    -- Bound on [0, 1/3] via antiderivative -1 / (1 + smoothStep (3 * τ) * M * L)
    let K_c : ℝ := 12 * (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖e‖
    let u_fn : ℝ → ℝ := fun τ => smoothStep (3 * τ) * (M * L)
    let du_fn : ℝ → ℝ := fun τ => (3 * smoothStepDeriv (3 * τ) * M * L) / (1 + u_fn τ) ^ 2
    have hu_pos_13 : ∀ τ ∈ Icc (0 : ℝ) (1 / 3), 0 < 1 + u_fn τ := by
      intro τ hτ
      have hh := (hstep_Icc (3 * τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).1
      have : 0 ≤ u_fn τ := mul_nonneg hh.1 (mul_nonneg hM_pos.le hL_pos.le)
      linarith
    have hprim_cont : ContinuousOn (fun τ : ℝ => -(1 + u_fn τ)⁻¹) (Icc (0 : ℝ) (1 / 3)) := by
      have hc : Continuous (fun τ : ℝ => 1 + u_fn τ) := by
        dsimp [u_fn]; unfold smoothStep; fun_prop
      exact ContinuousOn.neg (hc.continuousOn.inv₀ fun τ hτ => (hu_pos_13 τ hτ).ne')
    have hdu_cont : ContinuousOn du_fn (Icc (0 : ℝ) (1 / 3)) := by
      have hc_num : Continuous (fun τ : ℝ => 3 * smoothStepDeriv (3 * τ) * M * L) := by
        unfold smoothStepDeriv; fun_prop
      have hc_den : Continuous (fun τ : ℝ => (1 + u_fn τ) ^ 2) := by
        dsimp [u_fn]; unfold smoothStep; fun_prop
      exact hc_num.continuousOn.div hc_den.continuousOn
        fun τ hτ => (sq_pos_of_pos (hu_pos_13 τ hτ)).ne'
    have hprim_deriv : ∀ τ ∈ Ioo (0 : ℝ) (1 / 3),
        HasDerivAt (fun s : ℝ => -(1 + u_fn s)⁻¹) (du_fn τ) τ := by
      intro τ hτ
      have h1u_ne : 1 + u_fn τ ≠ 0 := (hu_pos_13 τ ⟨hτ.1.le, hτ.2.le⟩).ne'
      have hst : HasDerivAt (fun s : ℝ => smoothStep (3 * s)) (smoothStepDeriv (3 * τ) * 3) τ := by
        have hlin : HasDerivAt (fun s : ℝ => 3 * s) 3 τ := by
          simpa using (hasDerivAt_id τ).const_mul (3 : ℝ)
        exact (smoothStep_Icc_and_deriv_local.2.2.2.2.2 (3 * τ)).comp τ hlin
      have hu_d : HasDerivAt (fun s : ℝ => 1 + u_fn s)
          (smoothStepDeriv (3 * τ) * 3 * (M * L)) τ := by
        simpa [u_fn] using (hst.mul_const (M * L)).const_add 1
      have hinv : HasDerivAt (fun s : ℝ => -(1 + u_fn s)⁻¹) _ τ := (hu_d.inv h1u_ne).neg
      refine hinv.congr_deriv ?_
      dsimp only [du_fn]
      ring
    have hint_du : ∫ τ in (0 : ℝ)..(1 / 3), du_fn τ ≤ 1 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1 / 3)
        hprim_cont hprim_deriv (hdu_cont.intervalIntegrable_of_Icc (by norm_num))
      rw [hftc]
      have h0 : u_fn 0 = 0 := by dsimp [u_fn]; rw [mul_zero, hs0, zero_mul]
      have h13_pos : 0 < 1 + u_fn (1 / 3) := hu_pos_13 (1 / 3) ⟨by norm_num, le_rfl⟩
      have hpos_inv : 0 ≤ (1 + u_fn (1 / 3))⁻¹ := inv_nonneg.mpr h13_pos.le
      rw [h0, add_zero, inv_one]
      linarith only [hpos_inv]
    have hint_part1 : ∫ τ in (0 : ℝ)..(1 / 3), gL τ ≤ K_c := by
      have hmaj_int : IntervalIntegrable (fun τ : ℝ => K_c * du_fn τ) MeasureTheory.volume 0 (1 / 3) :=
        (hdu_cont.intervalIntegrable_of_Icc (by norm_num)).const_mul K_c
      have hmono := intervalIntegral.integral_mono_on (by norm_num) hgL_13 hmaj_int fun τ hτ => by
        simpa [gL, K_c, du_fn, u_fn, mul_assoc] using (hleft_coord j).2.1 τ hτ
      rw [intervalIntegral.integral_const_mul] at hmono
      calc ∫ τ in (0 : ℝ)..(1 / 3), gL τ ≤ K_c * ∫ τ in (0 : ℝ)..(1 / 3), du_fn τ := hmono
        _ ≤ K_c * 1 := mul_le_mul_of_nonneg_left hint_du (by dsimp [K_c]; positivity)
        _ = K_c := mul_one _
    have hint_part2 : ∫ τ in (1 / 3 : ℝ)..1, gL τ ≤ (4 : ℝ) ^ k * ‖e‖ := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num) hgL_31 intervalIntegrable_const
        fun τ hτ => (hleft_coord j).2.2 τ hτ
      rw [intervalIntegral.integral_const] at hmono
      simp only [smul_eq_mul] at hmono
      have hnn : 0 ≤ (4 : ℝ) ^ k * ‖e‖ := by positivity
      linarith
    have hfac_ge1 : (1 : ℝ) ≤ ((k + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hle2 : (4 : ℝ) ^ k * 1 * ‖e‖ ≤ (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖e‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_ge1 (by positivity)) (norm_nonneg e)
    have hnn_fac : 0 ≤ (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖e‖ := by positivity
    dsimp [gL, K_c, C_L] at hsplit hint_part1 hint_part2 ⊢
    linarith
  -- Integral of each Right coordinate
  have hint_right_j : ∀ j : Fin S.right.count,
      ∫ τ in (0 : ℝ)..1, ‖passageRightProfiles S q Q δ (w τ) d j‖ * ‖w' τ‖ ≤ C_R j * ‖d‖ := by
    intro j
    let k := Nat.ceil |((S.rightPower j : ℚ) : ℝ)|
    let gR : ℝ → ℝ := fun τ => ‖passageRightProfiles S q Q δ (w τ) d j‖ * ‖w' τ‖
    have hgR_cont : ContinuousOn gR (Icc (0 : ℝ) 1) :=
      (continuous_norm.comp_continuousOn ((continuousOn_pi.mp hH_cont) j)).mul
        (continuous_norm.comp_continuousOn hw'_cont)
    have hgR_02 : IntervalIntegrable gR MeasureTheory.volume 0 (2 / 3) :=
      (hgR_cont.mono (fun τ hτ => ⟨hτ.1, by linarith [hτ.2]⟩)).intervalIntegrable_of_Icc (by norm_num)
    have hgR_23 : IntervalIntegrable gR MeasureTheory.volume (2 / 3) 1 :=
      (hgR_cont.mono (fun τ hτ => ⟨by linarith [hτ.1], hτ.2⟩)).intervalIntegrable_of_Icc (by norm_num)
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hgR_02 hgR_23).symm
    have hint_part1 : ∫ τ in (0 : ℝ)..(2 / 3), gR τ ≤ (4 : ℝ) ^ k * ‖d‖ := by
      have hmono := intervalIntegral.integral_mono_on (by norm_num) hgR_02 intervalIntegrable_const
        fun τ hτ => (hright_coord j).2.1 τ hτ
      rw [intervalIntegral.integral_const] at hmono
      simp only [smul_eq_mul] at hmono
      have hnn : 0 ≤ (4 : ℝ) ^ k * ‖d‖ := by positivity
      linarith
    let K_d : ℝ := 4 * (4 : ℝ) ^ k * ‖d‖
    let v_fn : ℝ → ℝ := fun τ => (1 - smoothStep (3 * τ - 2)) * (M * L)
    let dv_fn : ℝ → ℝ := fun τ => Real.exp (-v_fn τ) * (3 * smoothStepDeriv (3 * τ - 2) * M * L)
    have hprim_cont : Continuous (fun τ : ℝ => Real.exp (-v_fn τ)) := by
      dsimp [v_fn]; unfold smoothStep; fun_prop
    have hdv_cont : Continuous dv_fn := by
      dsimp [dv_fn, v_fn]; unfold smoothStep smoothStepDeriv; fun_prop
    have hprim_deriv : ∀ τ ∈ Ioo (2 / 3 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Real.exp (-v_fn s)) (dv_fn τ) τ := by
      intro τ _
      have hst : HasDerivAt (fun s : ℝ => smoothStep (3 * s - 2))
          (smoothStepDeriv (3 * τ - 2) * 3) τ := by
        have hlin : HasDerivAt (fun s : ℝ => 3 * s - 2) 3 τ := by
          simpa using ((hasDerivAt_id τ).const_mul (3 : ℝ)).sub_const 2
        exact (smoothStep_Icc_and_deriv_local.2.2.2.2.2 (3 * τ - 2)).comp τ hlin
      have hv_d : HasDerivAt (fun s : ℝ => -v_fn s)
          (smoothStepDeriv (3 * τ - 2) * 3 * (M * L)) τ := by
        have h1 := ((hasDerivAt_const τ (1 : ℝ)).sub hst).mul_const (M * L)
        refine h1.neg.congr_deriv ?_
        ring
      refine (Real.hasDerivAt_exp (-v_fn τ) |>.comp τ hv_d).congr_deriv ?_
      dsimp [dv_fn]; ring
    have hint_dv : ∫ τ in (2 / 3 : ℝ)..1, dv_fn τ ≤ 1 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (2 / 3 : ℝ) ≤ 1)
        hprim_cont.continuousOn hprim_deriv (hdv_cont.intervalIntegrable _ _)
      rw [hftc]
      have h1 : v_fn 1 = 0 := by
        dsimp [v_fn]
        have : (3 : ℝ) * 1 - 2 = 1 := by ring
        rw [this, hs1, sub_self, zero_mul]
      rw [h1, neg_zero, Real.exp_zero]
      linarith [Real.exp_pos (-v_fn (2 / 3))]
    have hint_part2 : ∫ τ in (2 / 3 : ℝ)..1, gR τ ≤ K_d := by
      have hmaj_int : IntervalIntegrable (fun τ : ℝ => K_d * dv_fn τ) MeasureTheory.volume (2 / 3) 1 :=
        (hdv_cont.intervalIntegrable _ _).const_mul K_d
      have hmono := intervalIntegral.integral_mono_on (by norm_num) hgR_23 hmaj_int fun τ hτ => by
        simpa [gR, K_d, dv_fn, v_fn, mul_assoc] using (hright_coord j).2.2 τ hτ
      rw [intervalIntegral.integral_const_mul] at hmono
      calc ∫ τ in (2 / 3 : ℝ)..1, gR τ ≤ K_d * ∫ τ in (2 / 3 : ℝ)..1, dv_fn τ := hmono
        _ ≤ K_d * 1 := mul_le_mul_of_nonneg_left hint_dv (by dsimp [K_d]; positivity)
        _ = K_d := mul_one _
    have hfac_ge1 : (1 : ℝ) ≤ ((k + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
    have hle2 : (4 : ℝ) ^ k * 1 * ‖d‖ ≤ (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖d‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_ge1 (by positivity)) (norm_nonneg d)
    have hnn_fac : 0 ≤ (4 : ℝ) ^ k * ((k + 2).factorial : ℝ) * ‖d‖ := by positivity
    dsimp [gR, K_d, C_R] at hsplit hint_part1 hint_part2 ⊢
    linarith
  -- Sum over coordinates to bound the full speed integral
  have hint_total : ∫ τ in (0 : ℝ)..1, integrand τ ≤ roomFastPathFactor D * (‖e‖ + ‖d‖) := by
    let sum_maj : ℝ → ℝ := fun τ =>
      (∑ j : Fin S.left.count, ‖passageLeftProfiles S q δ (w τ) e j‖ * ‖w' τ‖) +
      (∑ j : Fin S.right.count, ‖passageRightProfiles S q Q δ (w τ) d j‖ * ‖w' τ‖)
    have hL_sum_int : ∀ j : Fin S.left.count, IntervalIntegrable
        (fun τ : ℝ => ‖passageLeftProfiles S q δ (w τ) e j‖ * ‖w' τ‖) MeasureTheory.volume 0 1 :=
      fun j => ((continuous_norm.comp_continuousOn ((continuousOn_pi.mp hE_cont) j)).mul
        (continuous_norm.comp_continuousOn hw'_cont)).intervalIntegrable_of_Icc zero_le_one
    have hR_sum_int : ∀ j : Fin S.right.count, IntervalIntegrable
        (fun τ : ℝ => ‖passageRightProfiles S q Q δ (w τ) d j‖ * ‖w' τ‖) MeasureTheory.volume 0 1 :=
      fun j => ((continuous_norm.comp_continuousOn ((continuousOn_pi.mp hH_cont) j)).mul
        (continuous_norm.comp_continuousOn hw'_cont)).intervalIntegrable_of_Icc zero_le_one
    have hL_tot_int : IntervalIntegrable
        (fun τ : ℝ => ∑ j : Fin S.left.count, ‖passageLeftProfiles S q δ (w τ) e j‖ * ‖w' τ‖)
        MeasureTheory.volume 0 1 :=
      (continuousOn_finsetSum Finset.univ fun j _ =>
        (continuous_norm.comp_continuousOn ((continuousOn_pi.mp hE_cont) j)).mul
          (continuous_norm.comp_continuousOn hw'_cont)).intervalIntegrable_of_Icc zero_le_one
    have hR_tot_int : IntervalIntegrable
        (fun τ : ℝ => ∑ j : Fin S.right.count, ‖passageRightProfiles S q Q δ (w τ) d j‖ * ‖w' τ‖)
        MeasureTheory.volume 0 1 :=
      (continuousOn_finsetSum Finset.univ fun j _ =>
        (continuous_norm.comp_continuousOn ((continuousOn_pi.mp hH_cont) j)).mul
          (continuous_norm.comp_continuousOn hw'_cont)).intervalIntegrable_of_Icc zero_le_one
    have hmaj_int : IntervalIntegrable sum_maj MeasureTheory.volume 0 1 :=
      hL_tot_int.add hR_tot_int
    have hpt_le : ∀ τ ∈ Icc (0 : ℝ) 1, integrand τ ≤ sum_maj τ := by
      intro τ _
      have hE_sum : ‖passageLeftProfiles S q δ (w τ) e‖ ≤
          ∑ j : Fin S.left.count, ‖passageLeftProfiles S q δ (w τ) e j‖ :=
        (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun j =>
          Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      have hH_sum : ‖passageRightProfiles S q Q δ (w τ) d‖ ≤
          ∑ j : Fin S.right.count, ‖passageRightProfiles S q Q δ (w τ) d j‖ :=
        (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun j =>
          Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
      dsimp [integrand, sum_maj]
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add hE_sum hH_sum) (norm_nonneg _)
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_int hmaj_int hpt_le
    have hmaj_eq : ∫ τ in (0 : ℝ)..1, sum_maj τ =
        (∑ j : Fin S.left.count, ∫ τ in (0 : ℝ)..1, ‖passageLeftProfiles S q δ (w τ) e j‖ * ‖w' τ‖) +
        (∑ j : Fin S.right.count, ∫ τ in (0 : ℝ)..1, ‖passageRightProfiles S q Q δ (w τ) d j‖ * ‖w' τ‖) := by
      dsimp [sum_maj]
      rw [intervalIntegral.integral_add hL_tot_int hR_tot_int,
        intervalIntegral.integral_finsetSum (fun j _ => hL_sum_int j),
        intervalIntegral.integral_finsetSum (fun j _ => hR_sum_int j)]
    have hsum_le :
        (∑ j : Fin S.left.count, ∫ τ in (0 : ℝ)..1, ‖passageLeftProfiles S q δ (w τ) e j‖ * ‖w' τ‖) +
        (∑ j : Fin S.right.count, ∫ τ in (0 : ℝ)..1, ‖passageRightProfiles S q Q δ (w τ) d j‖ * ‖w' τ‖) ≤
        (∑ j, C_L j) * ‖e‖ + (∑ j, C_R j) * ‖d‖ := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact add_le_add (Finset.sum_le_sum fun j _ => hint_left_j j)
        (Finset.sum_le_sum fun j _ => hint_right_j j)
    have hCL_le_F : ∑ j, C_L j ≤ roomFastPathFactor D := by
      have : 0 ≤ ∑ j, C_R j := Finset.sum_nonneg fun _ _ => by dsimp [C_R]; positivity
      linarith
    have hCR_le_F : ∑ j, C_R j ≤ roomFastPathFactor D := by
      have : 0 ≤ ∑ j, C_L j := Finset.sum_nonneg fun _ _ => by dsimp [C_L]; positivity
      linarith
    calc ∫ τ in (0 : ℝ)..1, integrand τ
        ≤ (∑ j, C_L j) * ‖e‖ + (∑ j, C_R j) * ‖d‖ := by linarith
      _ ≤ roomFastPathFactor D * ‖e‖ + roomFastPathFactor D * ‖d‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hCL_le_F (norm_nonneg e))
            (mul_le_mul_of_nonneg_right hCR_le_F (norm_nonneg d))
      _ = roomFastPathFactor D * (‖e‖ + ‖d‖) := by ring
  exact ⟨hsup_all, hint_int, hint_total⟩

private lemma exists_convex_primitive_1d_local {W : Set ℂ} (hW : IsOpen W)
    {s : ℂ} (_hs : s ∈ W)
    (hstar : ∀ w ∈ W, ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ W)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f W) :
    let F : ℂ → ℂ := fun w => ∫ τ in (0 : ℝ)..1, f (s + (τ : ℂ) * (w - s)) * (w - s)
    AnalyticOnNhd ℂ F W ∧
    (∀ w ∈ W, HasDerivAt F (f w) w) ∧
    F s = 0 := by
  intro F
  let e : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let U : Set (Fin 1 → ℂ) := e ⁻¹' W
  have hUopen : IsOpen U := hW.preimage e.continuous
  let G : ℝ → (Fin 1 → ℂ) → ℂ := fun τ z =>
    f (s + (τ : ℂ) * (e z - s)) * (e z - s)
  let A : (Fin 1 → ℂ) → ℂ := fun z => ∫ τ in (0 : ℝ)..1, G τ z
  have hG : Hilbert16.AdditivePrimitives.ParamAnalytic U G 0 1 := by
    refine ⟨fun τ hτ => ?_, ?_⟩
    · have hΦ : AnalyticOnNhd ℂ (fun w : ℂ => s + (τ : ℂ) * (w - s)) W :=
        analyticOnNhd_const.add (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))
      have hwhole : AnalyticOnNhd ℂ (fun w : ℂ => f (s + (τ : ℂ) * (w - s)) * (w - s)) W :=
        (hf.comp hΦ (fun w hw => hstar w hw τ hτ)).mul (analyticOnNhd_id.sub analyticOnNhd_const)
      have hcoord := hwhole.compContinuousLinearMap (u := e.toContinuousLinearMap)
      simpa [G, U, Function.comp_def] using hcoord
    · have he_c : Continuous (fun q : ℝ × (Fin 1 → ℂ) => e q.2) :=
        e.continuous.comp continuous_snd
      have hτ_c : Continuous (fun q : ℝ × (Fin 1 → ℂ) => (q.1 : ℂ)) :=
        Complex.continuous_ofReal.comp continuous_fst
      have harg_c : Continuous (fun q : ℝ × (Fin 1 → ℂ) => s + (q.1 : ℂ) * (e q.2 - s)) :=
        continuous_const.add (hτ_c.mul (he_c.sub continuous_const))
      have hmaps : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ U, s + (q.1 : ℂ) * (e q.2 - s) ∈ W :=
        fun q ⟨hτ, hz⟩ => hstar (e q.2) hz q.1 hτ
      exact (hf.continuousOn.comp harg_c.continuousOn hmaps).mul
        (he_c.sub continuous_const).continuousOn
  have hA_an : AnalyticOnNhd ℂ A U := hG.analyticOnNhd_integral hUopen zero_le_one
  have hF_eq : F = fun w => A (e.symm w) := by
    funext w; simp [F, A, G]
  have hF_an : AnalyticOnNhd ℂ F W := by
    rw [hF_eq]
    intro w hw
    have hwU : e.symm w ∈ U := by change e (e.symm w) ∈ W; simpa using hw
    exact (hA_an (e.symm w) hwU).comp (e.symm.toContinuousLinearMap.analyticOnNhd W w hw)
  refine ⟨hF_an, fun w hw => ?_, by simp [F]⟩
  let z : Fin 1 → ℂ := e.symm w
  have hzU : z ∈ U := by change e (e.symm w) ∈ W; simpa [z] using hw
  obtain ⟨hD0, hintD0⟩ := hG.hasFDerivAt_integral_jet hUopen zero_le_one (word := []) hzU
  have hD : HasFDerivAt A (∫ τ in (0 : ℝ)..1, fderiv ℂ (G τ) z) z := by
    simpa [A, Hilbert16.Blueprint.Elimination.complexProfileJet] using hD0
  have hintD : IntervalIntegrable (fun τ => fderiv ℂ (G τ) z) MeasureTheory.volume 0 1 := by
    simpa [Hilbert16.Blueprint.Elimination.complexProfileJet] using hintD0
  have hline : HasDerivAt (fun v : ℂ => e.symm v) (e.symm 1) w := by
    simpa [Function.comp_def] using
      e.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_id w)
  have htotal := hD.comp_hasDerivAt w hline
  let D_fn : ℝ → ℂ := fun τ =>
    f (s + (τ : ℂ) * (w - s)) +
      (τ : ℂ) * deriv f (s + (τ : ℂ) * (w - s)) * (w - s)
  have hpathCont : ContinuousOn (fun τ : ℝ => s + (τ : ℂ) * (w - s)) (Icc (0 : ℝ) 1) :=
    continuous_const.continuousOn.add
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
  have hpathMem : ∀ τ ∈ Icc (0 : ℝ) 1, s + (τ : ℂ) * (w - s) ∈ W :=
    fun τ hτ => hstar w hw τ hτ
  have hf_deriv_cont : ContinuousOn (deriv f) W := by
    have hfd : ContinuousOn (fderiv ℂ f) W := hf.fderiv.continuousOn
    change ContinuousOn (fun u : ℂ => fderiv ℂ f u (1 : ℂ)) W
    exact hfd.clm_apply continuousOn_const
  have hD_cont : ContinuousOn D_fn (Icc (0 : ℝ) 1) :=
    (hf.continuousOn.comp hpathCont hpathMem).add
      ((Complex.continuous_ofReal.continuousOn.mul
        (hf_deriv_cont.comp hpathCont hpathMem)).mul continuousOn_const)
  have hHderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t : ℂ) * f (s + (t : ℂ) * (w - s))) (D_fn τ) τ := by
    intro τ hτ
    have hτ' : τ ∈ Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hτ
    let xτ : ℂ := s + (τ : ℂ) * (w - s)
    have hfp : HasDerivAt f (deriv f xτ) xτ := (hf xτ (hpathMem τ hτ')).differentiableAt.hasDerivAt
    have hlineC : HasDerivAt (fun u : ℂ => s + u * (w - s)) (w - s) (τ : ℂ) := by
      simpa using ((hasDerivAt_id (τ : ℂ)).mul_const (w - s)).const_add s
    have hreal := ((hasDerivAt_id (τ : ℂ)).mul (hfp.comp (τ : ℂ) hlineC)).comp_ofReal
    simpa [D_fn, xτ, Function.comp_def, mul_assoc, mul_comm, mul_left_comm, add_comm] using hreal
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hHderiv
    (hD_cont.intervalIntegrable_of_Icc zero_le_one)
  have hcoord : ∀ τ ∈ Icc (0 : ℝ) 1, (fderiv ℂ (G τ) z) (e.symm 1) = D_fn τ := by
    intro τ hτ
    have hcomplex : HasDerivAt (fun v : ℂ => G τ (e.symm v)) ((fderiv ℂ (G τ) z) (e.symm 1)) w := by
      simpa [z, Function.comp_def] using
        (hG.analytic τ hτ z hzU).differentiableAt.hasFDerivAt.comp_hasDerivAt w hline
    let xτ : ℂ := s + (τ : ℂ) * (w - s)
    have hfp : HasDerivAt f (deriv f xτ) xτ := (hf xτ (hpathMem τ hτ)).differentiableAt.hasDerivAt
    have harg : HasDerivAt (fun v : ℂ => s + (τ : ℂ) * (v - s)) (τ : ℂ) w := by
      simpa [mul_comm] using (((hasDerivAt_id w).sub_const s).const_mul (τ : ℂ)).const_add s
    have hmul := (hfp.comp w harg).mul ((hasDerivAt_id w).sub_const s)
    have hscalar : HasDerivAt
        ((fun v : ℂ => v - s) * (fun v : ℂ => f (s + (τ : ℂ) * (v - s)))) (D_fn τ) w := by
      simpa [D_fn, xτ, Function.comp_def, mul_assoc, mul_comm, mul_left_comm, add_comm] using hmul
    have hGform : (fun v : ℂ => G τ (e.symm v)) =
        ((fun v : ℂ => v - s) * (fun v : ℂ => f (s + (τ : ℂ) * (v - s)))) := by
      funext v; simp [G]; ring
    exact (hcomplex.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => (congrFun hGform v).symm)).unique hscalar
  have hintegrand : (∫ τ in (0 : ℝ)..1, (fderiv ℂ (G τ) z) (e.symm 1)) =
      ∫ τ in (0 : ℝ)..1, D_fn τ := by
    refine intervalIntegral.integral_congr fun τ hτ => hcoord τ ?_
    simpa [Set.uIcc_of_le zero_le_one] using hτ
  have hfinal : (∫ τ in (0 : ℝ)..1, fderiv ℂ (G τ) z) (e.symm 1) = f w := by
    rw [ContinuousLinearMap.intervalIntegral_apply hintD (e.symm 1), hintegrand, hFTC]
    simp
  rw [hfinal] at htotal
  rw [hF_eq]
  simpa [Function.comp_def] using htotal

private lemma passagePath_log_div_eq_sub_local (G : AdditiveLateralGeometry)
    {θ₀ s₀ α₀ M_path : ℝ}
    (hθ3 : 3 ≤ θ₀) (hM_pos : 0 < M_path) (hs₀ : 2 * M_path + 1 ≤ s₀)
    (hα_pos : 0 < α₀) (hα_tilt : 2 * α₀ ≤ G.tilt / 64) (hα_sm : 2 * α₀ ≤ 1 / 512)
    (upper : Bool) {q Q δ : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper)
    (hQ_cut : passagePathThreshold_local M_path α₀ < ‖Q‖)
    (hδ_sm : ‖δ‖ < 1 / 1024) (hδ_tilt : ‖δ‖ < G.tilt / 1000) :
    ∀ τ ∈ Icc (0 : ℝ) 1,
      AdditiveA.complexAction q δ (additiveBPassagePath M_path q δ Q τ) =
        additiveBActionPath M_path q Q τ ∧
      Complex.log (additiveBPassagePath M_path q δ Q τ / q) =
        Complex.log (additiveBPassagePath M_path q δ Q τ) - Complex.log q := by
  obtain ⟨_, hact⟩ :=
    actionPath_cone_and_room_local hθ3 hM_pos hs₀ hα_pos hα_sm upper hqQ hQ_cut hδ_sm
  have hq_re_pos : 0 < q.re := lt_trans (by linarith) hqQ.1
  have hq_cone2 : -(2 * α₀ * q.re) < Hilbert16.AdditiveA.sideIm upper q := by
    have : -(2 * α₀ * q.re) < -(α₀ * q.re) := by linarith [mul_pos hα_pos hq_re_pos]
    exact this.trans hqQ.2.2.2.1
  have hq_diag : -q.re < (if upper then q.im else -q.im) := by
    change -q.re < Hilbert16.AdditiveA.sideIm upper q
    have : -q.re < -(α₀ * q.re) := by nlinarith [hq_re_pos, hα_sm]
    exact this.trans hqQ.2.2.2.1
  have hδ_im : |δ.im| < G.tilt / 1000 := lt_of_le_of_lt (Complex.abs_im_le_norm δ) hδ_tilt
  intro τ hτ
  obtain ⟨hA_re, hA_cone, hA_lo, _, hroom, _⟩ := hact τ hτ
  let A := additiveBActionPath M_path q Q τ
  let w := additiveBPassagePath M_path q δ Q τ
  obtain ⟨heq, hnear16, _⟩ := Hilbert16.AdditiveA.inverseAction_spec.2 (q, δ, A) hroom
  have hnear : ‖w - A‖ ≤ ‖A‖ / 64 := by
    change ‖w - A‖ ≤ 16 * ‖δ‖ * ‖A‖ at hnear16
    have : 16 * ‖δ‖ * ‖A‖ ≤ 16 * (1 / 1024) * ‖A‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg A)
    linarith
  obtain ⟨_, hsec_side⟩ :=
    Hilbert16.AdditiveA.passage_sector G.tilt_positive G.tilt_small
      (by positivity : 0 < 2 * α₀) hα_tilt le_rfl upper hq_re_pos hq_cone2 hA_re hA_cone hA_lo
      hδ_sm hδ_im hδ_tilt.le heq hnear
  exact ⟨heq, Hilbert16.AdditiveA.log_div_eq_sub_of_sector hq_re_pos hq_diag hsec_side⟩

private abbrev scaleFastPoint_local (S : AdditiveBSpec) (y : AdditiveBBoundedPoint S) (lam : ℂ) :
    AdditiveBBoundedPoint S :=
  (y.1, y.2.1, lam • y.2.2.1, lam • y.2.2.2.1, y.2.2.2.2.1, y.2.2.2.2.2)

private def logSlowProfiles_local (S : AdditiveBSpec) (q Q ζ : ℂ) (χ : ComplexSpace S.slow.count) :
    ComplexSpace S.slow.count :=
  fun j => χ j * Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
    (ζ - Complex.log (if S.slow.exponent j < 0 then q else Q)))

private def logLeftProfiles_local (S : AdditiveBSpec) (q δ ζ : ℂ) (e : ComplexSpace S.left.count) :
    ComplexSpace S.left.count :=
  fun j => e j * Complex.exp (((S.leftPower j : ℚ) : ℂ) * (ζ - Complex.log q)) *
    Complex.exp (-(S.left.weight j : ℂ) *
      (Complex.exp ζ + δ * q * (ζ - Complex.log q) - q))

private def logRightProfiles_local (S : AdditiveBSpec) (q Q δ ζ : ℂ)
    (d : ComplexSpace S.right.count) : ComplexSpace S.right.count :=
  fun j => d j * Complex.exp (((S.rightPower j : ℚ) : ℂ) * (ζ - Complex.log Q)) *
    Complex.exp (-(S.right.weight j : ℂ) *
      (Q - (Complex.exp ζ + δ * q * (ζ - Complex.log q))))

private def logPassageKernel_local (S : AdditiveBSpec) (q Q : ℂ) (y : AdditiveBBoundedPoint S)
    (ζ z : ℂ) : ℂ :=
  Complex.exp ζ * S.field.value
    (Fin.append (Fin.append (Fin.append (Fin.append
      (logSlowProfiles_local S q Q ζ y.2.1)
      (logLeftProfiles_local S q y.1 ζ y.2.2.1))
      (logRightProfiles_local S q Q y.1 ζ y.2.2.2.1))
      (fun _ : Fin 1 => z)) y.2.2.2.2.2)

set_option maxHeartbeats 1600000 in
/-- Margin path-independence of the complex residual passage: on the wide clock room and bounded
box of fraction `7/4`, `Pc.output q Q y` coincides with the endpoint `z_M 1` of the solution of
the residual passage equation along the margin path `passageMargin (additiveBRoomData S)`.
Source: `06-additive.tex:129–163, 1120–1145`. -/
private lemma passageOutput_eq_marginVolterra_local
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool)
    {q Q : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom
      (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper)
    (hQ_M : passagePathThreshold_local (passageMargin (additiveBRoomData S))
      (additiveBChargeAngle0 Pc) < ‖Q‖)
    (hQ_Pc : passagePathThreshold_local Pc.margin (additiveBChargeAngle0 Pc) < ‖Q‖)
    {y : AdditiveBBoundedPoint S}
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))) :
    let M := passageMargin (additiveBRoomData S)
    ∃ z_M : ℝ → ℂ,
      z_M 0 = y.2.2.2.2.1 ∧
      z_M 1 = Pc.output q Q y ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ‖z_M τ - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 4) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z_M
        (additiveBPassagePathDeriv M q y.1 Q τ *
          passageEquation S q Q y (additiveBPassagePath M q y.1 Q τ) (z_M τ))
        (Icc (0 : ℝ) 1) τ) := by
  intro M
  let D := additiveBRoomData S
  let θ₀ := additiveBChargeTheta0 Pc
  let s₀ := additiveBChargeSlope0 S Pc
  let α₀ := additiveBChargeAngle0 Pc
  have hθ3 : 3 ≤ θ₀ := three_le_additiveBChargeTheta0 Pc
  have hs₀_M : 2 * M + 1 ≤ s₀ := margin_le_additiveBChargeSlope0 Pc
  have hs₀_Pc : 2 * Pc.margin + 1 ≤ s₀ := Pc.slope_large.trans (slope_le_additiveBChargeSlope0 Pc)
  have hα_pos : 0 < α₀ := additiveBChargeAngle0_pos Pc
  have hα_tilt : 2 * α₀ ≤ T.geometry.tilt / 64 := two_mul_additiveBChargeAngle0_le_tilt Pc
  have hα_sm : 2 * α₀ ≤ 1 / 512 := two_mul_additiveBChargeAngle0_le_inv512 Pc
  obtain ⟨hδ_sm, hδ_tilt, _, _, _, hz_in_T⟩ := boundedBox_radii_bounds_local P hc' hcc hy
  obtain ⟨hprof64, hpar64, hstate64, _⟩ := commonRadii_inside_transformation_local P
  have hT_prof : T.profileRadius < S.profileRadius :=
    T.profileRadius_small.trans_le (min_le_left _ _)
  have hT_par : T.parameterRadius < S.parameterRadius := T.parameterRadius_small
  have hT_state : T.stateRadius < S.stateRadius / 8 := T.stateRadius_small
  have hz_in_S : ‖y.2.2.2.2.1 - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 16 := by
    linarith [S.stateRadius_positive]
  rcases hy with ⟨hy_δ, hy_χ, hy_e, hy_d, hy_z, hy_η⟩
  have hη_S : ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ ≤ S.parameterRadius / 2 := by
    have hc'_sm : c' ≤ 1 / 4096 := hcc.trans (additiveBChargeRoomFraction_le_inv4096 D)
    have h1 : 7 / 4 * (c' * P.ordinaryRadius) ≤ 7 / 4 * ((1 / 4096) * P.ordinaryRadius) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc'_sm P.ordinaryRadius_positive.le)
        (by norm_num)
    linarith [P.ordinaryRadius_positive]
  have hq_re_3 : 3 < q.re := lt_of_le_of_lt hθ3 hqQ.1
  have hq3 : 3 < ‖q‖ := lt_of_lt_of_le hq_re_3 (Complex.re_le_norm q)
  have hq_pos : 0 < ‖q‖ := by linarith
  have hq_ne : q ≠ 0 := norm_pos_iff.mp hq_pos
  have hQ3 : 9 < ‖Q‖ := by linarith [hqQ.2.1, hq3]
  have hQ_pos : 0 < ‖Q‖ := by linarith [hQ3]
  have hQ_ne : Q ≠ 0 := norm_pos_iff.mp hQ_pos
  have hM_ge2 : 2 ≤ M := by
    dsimp [M, D]; unfold passageMargin additiveBRoomData; dsimp only
    have h1 : 0 ≤ ∑ j, |((S.leftPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ j, |((S.rightPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hM_pos : 0 < M := by linarith
  -- Room fraction inequalities
  have hc'_factors :
      c' * roomSlowPathFactor D ≤ 1 / 2048 ∧
      c' * roomFastPathFactor D ≤ 1 / 2048 ∧
      c' * roomFastPathFactor D * (S.field.bound / S.stateRadius) ≤ 1 / 2048 := by
    obtain ⟨rf1, rf2, rf3, rf4⟩ := roomFactors_pos D
    have hbr_nn : 0 ≤ max 0 D.boundRatio := le_max_left _ _
    have hbr1 : 1 ≤ 1 + max 0 D.boundRatio := by linarith
    have hsum_pos : 0 < roomSlowPathFactor D + roomSlowAnchorFactor D +
        roomOuterRightFactor D + roomFastPathFactor D := by linarith
    have hden_pos : 0 < 2048 * (roomSlowPathFactor D + roomSlowAnchorFactor D +
        roomOuterRightFactor D + roomFastPathFactor D) * (1 + max 0 D.boundRatio) :=
      mul_pos (mul_pos (by norm_num) hsum_pos) (by linarith)
    have hle := (le_div_iff₀ hden_pos).mp (hcc.trans (min_le_right _ _))
    have hs1 : roomSlowPathFactor D ≤ (roomSlowPathFactor D + roomSlowAnchorFactor D +
        roomOuterRightFactor D + roomFastPathFactor D) * (1 + max 0 D.boundRatio) := by
      calc roomSlowPathFactor D = roomSlowPathFactor D * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul (by linarith) hbr1 zero_le_one (by linarith)
    have hs2 : roomFastPathFactor D ≤ (roomSlowPathFactor D + roomSlowAnchorFactor D +
        roomOuterRightFactor D + roomFastPathFactor D) * (1 + max 0 D.boundRatio) := by
      calc roomFastPathFactor D = roomFastPathFactor D * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul (by linarith) hbr1 zero_le_one (by linarith)
    have hs3 : roomFastPathFactor D * (S.field.bound / S.stateRadius) ≤
        (roomSlowPathFactor D + roomSlowAnchorFactor D +
          roomOuterRightFactor D + roomFastPathFactor D) * (1 + max 0 D.boundRatio) := by
      have hbr_le : S.field.bound / S.stateRadius ≤ 1 + max 0 D.boundRatio := by
        have : S.field.bound / S.stateRadius ≤ max 0 D.boundRatio := le_max_right 0 _
        linarith
      calc roomFastPathFactor D * (S.field.bound / S.stateRadius)
          ≤ roomFastPathFactor D * (1 + max 0 D.boundRatio) :=
            mul_le_mul_of_nonneg_left hbr_le (by linarith)
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hstep : ∀ {X : ℝ},
        X ≤ (roomSlowPathFactor D + roomSlowAnchorFactor D +
          roomOuterRightFactor D + roomFastPathFactor D) * (1 + max 0 D.boundRatio) →
        c' * X ≤ 1 / 2048 := by
      intro X hX
      have hmul := mul_le_mul_of_nonneg_left hX (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2048) hc'.le)
      have heq1 : (2048 * c') * X = 2048 * (c' * X) := by ring
      have heq2 : (2048 * c') * ((roomSlowPathFactor D + roomSlowAnchorFactor D +
          roomOuterRightFactor D + roomFastPathFactor D) * (1 + max 0 D.boundRatio)) =
          c' * (2048 * (roomSlowPathFactor D + roomSlowAnchorFactor D +
            roomOuterRightFactor D + roomFastPathFactor D) * (1 + max 0 D.boundRatio)) := by ring
      linarith
    exact ⟨hstep hs1, hstep hs2, by simpa only [mul_assoc] using hstep hs3⟩
  -- Both endpoint paths w_0 (Pc.margin) and w_1 (M)
  obtain ⟨hw0_start, hw0_end, _, _, hw0_cont, hw0'_cont, hw0_reg⟩ :=
    passagePath_polygon_and_deriv_local T.geometry hθ3 Pc.margin_positive hs₀_Pc
      hα_pos hα_tilt hα_sm upper hqQ hQ_Pc hδ_sm hδ_tilt (R := ‖Q‖) (by linarith)
  obtain ⟨hw1_start, hw1_end, _, _, hw1_cont, hw1'_cont, hw1_reg⟩ :=
    passagePath_polygon_and_deriv_local T.geometry hθ3 hM_pos hs₀_M
      hα_pos hα_tilt hα_sm upper hqQ hQ_M hδ_sm hδ_tilt (R := ‖Q‖) (by linarith)
  have hw0_logdiv := passagePath_log_div_eq_sub_local T.geometry hθ3 Pc.margin_positive hs₀_Pc
    hα_pos hα_tilt hα_sm upper hqQ hQ_Pc hδ_sm hδ_tilt
  have hw1_logdiv := passagePath_log_div_eq_sub_local T.geometry hθ3 hM_pos hs₀_M
    hα_pos hα_tilt hα_sm upper hqQ hQ_M hδ_sm hδ_tilt
  obtain ⟨hprof_sup, hprof_int, hprof_int_bd⟩ :=
    passageProfile_bounds_and_integral_local S T.geometry hθ3 hs₀_M hα_pos hα_tilt hα_sm
      upper hqQ hQ_M hδ_sm hδ_tilt y.2.1 y.2.2.1 y.2.2.2.1
  -- Parameter ball U_lam = ball 0 (8 / 7)
  let U_lam : Set ℂ := Metric.ball (0 : ℂ) (8 / 7)
  let Ω : Set ℂ := Metric.ball (S.stateCenter : ℂ) (S.stateRadius / 2)
  let ρ : ℝ := S.stateRadius / 8
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity [S.stateRadius_positive]
  have hball_Ω : ∀ lam ∈ U_lam, Metric.closedBall y.2.2.2.2.1 ρ ⊆ Ω := by
    intro _ _ z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    rw [Metric.mem_ball, dist_eq_norm]
    have htri := norm_add_le (z - y.2.2.2.2.1) (y.2.2.2.2.1 - (S.stateCenter : ℂ))
    rw [sub_add_sub_cancel] at htri
    dsimp [ρ] at hz
    linarith [S.stateRadius_positive]
  -- Membership of (q, Q, scaleFastPoint_local S y lam) in Pc's passage domain for lam ∈ U_lam
  have hPc_dom : ∀ lam ∈ U_lam,
      (q, Q, scaleFastPoint_local S y lam) ∈
        additiveBPassageDomain S Pc.threshold Pc.slope Pc.angle
          (2 * c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt)
          (2 * c' * P.ordinaryRadius) (2 * c' * P.ordinaryRadius) := by
    intro lam hlam
    have hlam_norm : ‖lam‖ < 8 / 7 := by simpa [U_lam, Metric.mem_ball] using hlam
    have hclock : (q, Q) ∈ additiveWideClockRoom Pc.threshold Pc.slope Pc.angle upper := by
      rcases hqQ with ⟨hthresholdSrc, hratio, hslopeSrc, hangleQSrc, hangleQOuterSrc⟩
      have hQnorm : 1 < ‖Q‖ := by linarith [hratio, hq3]
      have hlog : 0 ≤ Real.log ‖Q‖ := Real.log_nonneg hQnorm.le
      have hs₀pos : 0 < s₀ := by linarith [hs₀_M, hM_pos]
      have hrealGap : 0 < (Q - q).re := lt_of_le_of_lt (mul_nonneg hs₀pos.le hlog) hslopeSrc
      have hQre : 0 < Q.re := by
        have heq : Q.re = (Q - q).re + q.re := by simp
        linarith
      refine ⟨lt_of_le_of_lt (threshold_le_additiveBChargeTheta0 Pc) hthresholdSrc, hratio,
        lt_of_le_of_lt (mul_le_mul_of_nonneg_right (slope_le_additiveBChargeSlope0 Pc) hlog) hslopeSrc,
        ?_, ?_⟩
      · have hmul := mul_le_mul_of_nonneg_right (additiveBChargeAngle0_le_angle Pc)
          (by linarith : 0 ≤ q.re)
        exact lt_of_le_of_lt (by linarith) hangleQSrc
      · have hmul := mul_le_mul_of_nonneg_right (additiveBChargeAngle0_le_angle Pc) hQre.le
        exact lt_of_le_of_lt (by linarith) hangleQOuterSrc
    let r_min := min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt
    have hr_min_pos : 0 < r_min :=
      lt_min (lt_min P.profileRadius_positive A.formal.fastRadius_positive) T.geometry.tilt_positive
    have hcr_pos : 0 < c' * r_min := mul_pos hc' hr_min_pos
    have hco_pos : 0 < c' * P.ordinaryRadius := mul_pos hc' P.ordinaryRadius_positive
    have hbox_lam : scaleFastPoint_local S y lam ∈ additiveBBoundedBox S
        (2 * c' * r_min) (2 * c' * P.ordinaryRadius) (2 * c' * P.ordinaryRadius) := by
      refine ⟨by linarith, by linarith, ?_, ?_, by linarith, by linarith⟩
      · change ‖lam • y.2.2.1‖ < 2 * c' * r_min
        rw [norm_smul]
        calc ‖lam‖ * ‖y.2.2.1‖
            ≤ (8 / 7) * ‖y.2.2.1‖ := mul_le_mul_of_nonneg_right hlam_norm.le (norm_nonneg _)
          _ < (8 / 7) * (7 / 4 * (c' * r_min)) := by linarith
          _ = 2 * c' * r_min := by ring
      · change ‖lam • y.2.2.2.1‖ < 2 * c' * r_min
        rw [norm_smul]
        calc ‖lam‖ * ‖y.2.2.2.1‖
            ≤ (8 / 7) * ‖y.2.2.2.1‖ := mul_le_mul_of_nonneg_right hlam_norm.le (norm_nonneg _)
          _ < (8 / 7) * (7 / 4 * (c' * r_min)) := by linarith
          _ = 2 * c' * r_min := by ring
    cases upper
    · exact Or.inr ⟨hclock, hbox_lam⟩
    · exact Or.inl ⟨hclock, hbox_lam⟩
  -- Construct z_M : ℂ → ℝ → ℂ on U_lam via exists_analytic_volterra
  let w_M := additiveBPassagePath M q y.1 Q
  let w_M' := additiveBPassagePathDeriv M q y.1 Q
  let G_vol : ℂ → ℝ → ℂ → ℂ := fun lam σ z =>
    w_M' σ * passageEquation S q Q (scaleFastPoint_local S y lam) (w_M σ) z
  have hleft_smul : ∀ (lam : ℂ) (w_pt : ℂ),
      passageLeftProfiles S q y.1 w_pt (lam • y.2.2.1) =
        lam • passageLeftProfiles S q y.1 w_pt y.2.2.1 := by
    intro lam w_pt; ext j; simp [passageLeftProfiles]; ring
  have hright_smul : ∀ (lam : ℂ) (w_pt : ℂ),
      passageRightProfiles S q Q y.1 w_pt (lam • y.2.2.2.1) =
        lam • passageRightProfiles S q Q y.1 w_pt y.2.2.2.1 := by
    intro lam w_pt; ext j; simp [passageRightProfiles]; ring
  have hX_sup_S : ∀ σ ∈ Icc (0 : ℝ) 1,
      ‖passageSlowProfiles S q Q (w_M σ) y.2.1‖ ≤ S.profileRadius / 2 := by
    intro σ hσ
    have h1 := (hprof_sup σ hσ).1
    have h2 : ‖y.2.1‖ < 7 / 4 * c' * P.profileRadius := by
      have hm : min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt ≤ P.profileRadius :=
        (min_le_left _ _).trans (min_le_left _ _)
      have h74 : (0 : ℝ) ≤ 7 / 4 * c' := by positivity
      exact lt_of_lt_of_le (by simpa [mul_assoc] using hy_χ) (mul_le_mul_of_nonneg_left hm h74)
    have hfac_pos : 0 < roomSlowPathFactor D := by linarith [(roomFactors_pos D).1]
    have h3 : roomSlowPathFactor D * ‖y.2.1‖ ≤
        (7 / 4 * P.profileRadius) * (c' * roomSlowPathFactor D) := by nlinarith
    have h4 : (7 / 4 * P.profileRadius) * (c' * roomSlowPathFactor D) ≤
        (7 / 4 * P.profileRadius) * (1 / 2048) :=
      mul_le_mul_of_nonneg_left hc'_factors.1 (mul_nonneg (by norm_num) P.profileRadius_positive.le)
    linarith [P.profileRadius_positive]
  have hEH_sup_S : ∀ lam ∈ U_lam, ∀ σ ∈ Icc (0 : ℝ) 1,
      ‖passageLeftProfiles S q y.1 (w_M σ) (lam • y.2.2.1)‖ ≤ S.profileRadius / 4 ∧
      ‖passageRightProfiles S q Q y.1 (w_M σ) (lam • y.2.2.2.1)‖ ≤ S.profileRadius / 4 := by
    intro lam hlam σ hσ
    have hlam_le : ‖lam‖ ≤ 8 / 7 := (by simpa [U_lam, Metric.mem_ball] using hlam : ‖lam‖ < 8 / 7).le
    have hm : min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt ≤ P.profileRadius :=
      (min_le_left _ _).trans (min_le_left _ _)
    have h74 : (0 : ℝ) ≤ 7 / 4 * c' := by positivity
    have he_P : ‖y.2.2.1‖ ≤ 7 / 4 * c' * P.profileRadius :=
      le_trans (by linarith [hy_e]) (mul_le_mul_of_nonneg_left hm h74)
    have hd_P : ‖y.2.2.2.1‖ ≤ 7 / 4 * c' * P.profileRadius :=
      le_trans (by linarith [hy_d]) (mul_le_mul_of_nonneg_left hm h74)
    have hfac_pos : 0 < roomFastPathFactor D := by linarith [(roomFactors_pos D).2.2.2]
    refine ⟨?_, ?_⟩
    · rw [hleft_smul, norm_smul]
      calc ‖lam‖ * ‖passageLeftProfiles S q y.1 (w_M σ) y.2.2.1‖
          ≤ (8 / 7) * (roomFastPathFactor D * ‖y.2.2.1‖) :=
            mul_le_mul hlam_le (hprof_sup σ hσ).2.1 (norm_nonneg _) (by norm_num)
        _ ≤ (8 / 7) * (roomFastPathFactor D * (7 / 4 * c' * P.profileRadius)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he_P hfac_pos.le) (by norm_num)
        _ = (2 * P.profileRadius) * (c' * roomFastPathFactor D) := by ring
        _ ≤ (2 * P.profileRadius) * (1 / 2048) :=
            mul_le_mul_of_nonneg_left hc'_factors.2.1 (by positivity [P.profileRadius_positive])
        _ ≤ S.profileRadius / 4 := by linarith [P.profileRadius_positive]
    · rw [hright_smul, norm_smul]
      calc ‖lam‖ * ‖passageRightProfiles S q Q y.1 (w_M σ) y.2.2.2.1‖
          ≤ (8 / 7) * (roomFastPathFactor D * ‖y.2.2.2.1‖) :=
            mul_le_mul hlam_le (hprof_sup σ hσ).2.2 (norm_nonneg _) (by norm_num)
        _ ≤ (8 / 7) * (roomFastPathFactor D * (7 / 4 * c' * P.profileRadius)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_P hfac_pos.le) (by norm_num)
        _ = (2 * P.profileRadius) * (c' * roomFastPathFactor D) := by ring
        _ ≤ (2 * P.profileRadius) * (1 / 2048) :=
            mul_le_mul_of_nonneg_left hc'_factors.2.1 (by positivity [P.profileRadius_positive])
        _ ≤ S.profileRadius / 4 := by linarith [P.profileRadius_positive]
  have hGa : ∀ σ ∈ Icc (0 : ℝ) 1,
      AnalyticOnNhd ℂ (fun x : ℂ × ℂ => G_vol x.1 σ x.2) (U_lam ×ˢ Ω) := by
    intro σ hσ x ⟨hlam, hz⟩
    have hz_S : ‖x.2 - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      have hz' : ‖x.2 - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
        simpa [Ω, Metric.mem_ball, dist_eq_norm] using hz
      linarith [S.stateRadius_positive]
    obtain ⟨hE_s, hH_s⟩ := hEH_sup_S x.1 hlam σ hσ
    have hX_s := hX_sup_S σ hσ
    have hdom_S : passageArguments S q Q (scaleFastPoint_local S y x.1) (w_M σ) x.2 ∈ S.field.domain :=
      S.larger_room _ _ _ _ _
        (lt_of_le_of_lt hX_s (half_lt_self S.profileRadius_positive))
        (lt_of_le_of_lt hE_s (by linarith [S.profileRadius_positive]))
        (lt_of_le_of_lt hH_s (by linarith [S.profileRadius_positive]))
        hz_S
        (lt_of_le_of_lt hη_S (half_lt_self S.parameterRadius_positive))
    have harg_an : AnalyticAt ℂ
        (fun lz : ℂ × ℂ => passageArguments S q Q (scaleFastPoint_local S y lz.1) (w_M σ) lz.2) x := by
      unfold passageArguments
      have hfst : AnalyticAt ℂ (fun lz : ℂ × ℂ => lz.1) x :=
        (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt x
      have hsnd : AnalyticAt ℂ (fun lz : ℂ × ℂ => lz.2) x :=
        (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt x
      refine passage_analyticAt_finAppend_local
        (passage_analyticAt_finAppend_local
          (passage_analyticAt_finAppend_local
            (passage_analyticAt_finAppend_local
              (by dsimp only [scaleFastPoint_local]; exact analyticAt_const) ?_) ?_)
          (analyticAt_pi_iff.mpr fun _ => hsnd))
        (by dsimp only [scaleFastPoint_local]; exact analyticAt_const)
      · rw [analyticAt_pi_iff]; intro j
        change AnalyticAt ℂ (fun lz : ℂ × ℂ =>
          passageLeftProfiles S q y.1 (w_M σ) (lz.1 • y.2.2.1) j) x
        have heq_j : (fun lz : ℂ × ℂ => passageLeftProfiles S q y.1 (w_M σ) (lz.1 • y.2.2.1) j) =
            fun lz : ℂ × ℂ => lz.1 * passageLeftProfiles S q y.1 (w_M σ) y.2.2.1 j := by
          funext lz; simp [passageLeftProfiles]; ring
        rw [heq_j]; exact hfst.mul analyticAt_const
      · rw [analyticAt_pi_iff]; intro j
        change AnalyticAt ℂ (fun lz : ℂ × ℂ =>
          passageRightProfiles S q Q y.1 (w_M σ) (lz.1 • y.2.2.2.1) j) x
        have heq_j : (fun lz : ℂ × ℂ => passageRightProfiles S q Q y.1 (w_M σ) (lz.1 • y.2.2.2.1) j) =
            fun lz : ℂ × ℂ => lz.1 * passageRightProfiles S q Q y.1 (w_M σ) y.2.2.2.1 j := by
          funext lz; simp [passageRightProfiles]; ring
        rw [heq_j]; exact hfst.mul analyticAt_const
    exact analyticAt_const.mul ((S.field.analytic _ hdom_S).comp_of_eq harg_an rfl)
  have hGc : ContinuousOn (fun x : ℂ × ℝ × ℂ => G_vol x.1 x.2.1 x.2.2)
      (U_lam ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ω)) := by
    have hlogM_cont : ContinuousOn (fun σ : ℝ => Complex.log (w_M σ)) (Icc (0 : ℝ) 1) := fun σ hσ =>
      (Complex.hasDerivAt_log (hw1_reg σ hσ).2.1).continuousAt.comp_continuousWithinAt (hw1_cont σ hσ)
    have hactM_cont : ContinuousOn (fun σ : ℝ => AdditiveA.complexAction q y.1 (w_M σ))
        (Icc (0 : ℝ) 1) := by
      unfold AdditiveA.complexAction
      refine hw1_cont.add (continuousOn_const.mul ?_)
      exact (hlogM_cont.sub continuousOn_const).congr fun σ hσ => (hw1_logdiv σ hσ).2
    let S_prod := U_lam ×ˢ (Icc (0 : ℝ) 1 ×ˢ Ω)
    have hσ_pr : ContinuousOn (fun x : ℂ × ℝ × ℂ => x.2.1) S_prod :=
      continuousOn_fst.comp continuousOn_snd fun _ hx => hx.2
    have hlam_pr : ContinuousOn (fun x : ℂ × ℝ × ℂ => x.1) S_prod := continuousOn_fst
    have hz_pr : ContinuousOn (fun x : ℂ × ℝ × ℂ => x.2.2) S_prod :=
      continuousOn_snd.comp continuousOn_snd fun _ hx => hx.2
    have hX_c : ContinuousOn
        (fun x : ℂ × ℝ × ℂ => passageSlowProfiles S q Q (w_M x.2.1) y.2.1) S_prod := by
      rw [continuousOn_pi]; intro j; unfold passageSlowProfiles
      exact continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul ((hlogM_cont.comp hσ_pr fun _ hx => hx.2.1).sub continuousOn_const)))
    have hE_c : ContinuousOn
        (fun x : ℂ × ℝ × ℂ => passageLeftProfiles S q y.1 (w_M x.2.1) (x.1 • y.2.2.1)) S_prod := by
      rw [continuousOn_pi]; intro j; unfold passageLeftProfiles
      exact ((hlam_pr.mul continuousOn_const).mul
        (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul ((hlogM_cont.comp hσ_pr fun _ hx => hx.2.1).sub continuousOn_const)))).mul
        (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul ((hactM_cont.comp hσ_pr fun _ hx => hx.2.1).sub continuousOn_const)))
    have hH_c : ContinuousOn
        (fun x : ℂ × ℝ × ℂ => passageRightProfiles S q Q y.1 (w_M x.2.1) (x.1 • y.2.2.2.1)) S_prod := by
      rw [continuousOn_pi]; intro j; unfold passageRightProfiles
      exact ((hlam_pr.mul continuousOn_const).mul
        (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul ((hlogM_cont.comp hσ_pr fun _ hx => hx.2.1).sub continuousOn_const)))).mul
        (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (continuousOn_const.sub (hactM_cont.comp hσ_pr fun _ hx => hx.2.1))))
    have hZ_c : ContinuousOn (fun x : ℂ × ℝ × ℂ => (fun _ : Fin 1 => x.2.2)) S_prod :=
      continuousOn_pi.mpr fun _ => hz_pr
    have hfin_append_c : ∀ {m n : ℕ} {f1 : ℂ × ℝ × ℂ → ComplexSpace m}
        {f2 : ℂ × ℝ × ℂ → ComplexSpace n},
        ContinuousOn f1 S_prod → ContinuousOn f2 S_prod →
        ContinuousOn (fun x => Fin.append (f1 x) (f2 x)) S_prod := by
      intro m n f1 f2 hf1 hf2
      rw [continuousOn_pi]; intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [Fin.append_left] using (continuousOn_pi.mp hf1) j
      · simpa only [Fin.append_right] using (continuousOn_pi.mp hf2) j
    have harg_c : ContinuousOn
        (fun x : ℂ × ℝ × ℂ => passageArguments S q Q (scaleFastPoint_local S y x.1) (w_M x.2.1) x.2.2)
        S_prod :=
      hfin_append_c (hfin_append_c (hfin_append_c (hfin_append_c hX_c hE_c) hH_c) hZ_c)
        continuousOn_const
    have hmaps_dom : ∀ x ∈ S_prod,
        passageArguments S q Q (scaleFastPoint_local S y x.1) (w_M x.2.1) x.2.2 ∈ S.field.domain := by
      intro x ⟨hlam, hσ, hz⟩
      have hz_S : ‖x.2.2 - (S.stateCenter : ℂ)‖ < S.stateRadius := by
        have hz' : ‖x.2.2 - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
          simpa [Ω, Metric.mem_ball, dist_eq_norm] using hz
        linarith [S.stateRadius_positive]
      obtain ⟨hE_s, hH_s⟩ := hEH_sup_S x.1 hlam x.2.1 hσ
      exact S.larger_room _ _ _ _ _
        (lt_of_le_of_lt (hX_sup_S x.2.1 hσ) (half_lt_self S.profileRadius_positive))
        (lt_of_le_of_lt hE_s (by linarith [S.profileRadius_positive]))
        (lt_of_le_of_lt hH_s (by linarith [S.profileRadius_positive]))
        hz_S
        (lt_of_le_of_lt hη_S (half_lt_self S.parameterRadius_positive))
    exact (hw1'_cont.comp hσ_pr fun _ hx => hx.2.1).mul
      (S.field.analytic.continuousOn.comp harg_c hmaps_dom)
  let I_fast : ℝ → ℝ := fun σ =>
    (‖passageLeftProfiles S q y.1 (w_M σ) y.2.2.1‖ +
      ‖passageRightProfiles S q Q y.1 (w_M σ) y.2.2.2.1‖) * ‖w_M' σ‖
  let M_fn : ℂ → ℝ → ℝ := fun _ σ =>
    (8 * S.field.bound / S.profileRadius * (8 / 7)) * I_fast σ
  let L_fn : ℂ → ℝ → ℝ := fun _ σ =>
    (32 * S.field.bound / (S.profileRadius * S.stateRadius) * (8 / 7)) * I_fast σ
  have hM_bd : ∀ lam ∈ U_lam, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ z ∈ Ω, ‖G_vol lam σ z‖ ≤ M_fn lam σ := by
    intro lam hlam σ hσ z hz
    have hlam_le : ‖lam‖ ≤ 8 / 7 := (by simpa [U_lam, Metric.mem_ball] using hlam : ‖lam‖ < 8 / 7).le
    have hz_S : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius := by
      have hz' : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
        simpa [Ω, Metric.mem_ball, dist_eq_norm] using hz
      linarith [S.stateRadius_positive]
    obtain ⟨hE_s, hH_s⟩ := hEH_sup_S lam hlam σ hσ
    have hf_bd := passage_field_value_bound_local S (hX_sup_S σ hσ) hE_s hH_s hη_S hz_S
    have hEH_lam : ‖passageLeftProfiles S q y.1 (w_M σ) (lam • y.2.2.1)‖ +
        ‖passageRightProfiles S q Q y.1 (w_M σ) (lam • y.2.2.2.1)‖ ≤
        (8 / 7) * (‖passageLeftProfiles S q y.1 (w_M σ) y.2.2.1‖ +
          ‖passageRightProfiles S q Q y.1 (w_M σ) y.2.2.2.1‖) := by
      rw [hleft_smul, hright_smul, norm_smul, norm_smul, ← mul_add]
      exact mul_le_mul_of_nonneg_right hlam_le (by positivity)
    dsimp [G_vol, M_fn, I_fast]
    rw [norm_mul, mul_comm ‖w_M' σ‖]
    calc ‖passageEquation S q Q (scaleFastPoint_local S y lam) (w_M σ) z‖ * ‖w_M' σ‖
        ≤ (8 * S.field.bound / S.profileRadius *
            ((8 / 7) * (‖passageLeftProfiles S q y.1 (w_M σ) y.2.2.1‖ +
              ‖passageRightProfiles S q Q y.1 (w_M σ) y.2.2.2.1‖))) * ‖w_M' σ‖ :=
          mul_le_mul_of_nonneg_right
            (hf_bd.trans (mul_le_mul_of_nonneg_left hEH_lam
              (by positivity [S.field.bound_positive, S.profileRadius_positive])))
            (norm_nonneg _)
      _ = _ := by ring
  have hL_bd : ∀ lam ∈ U_lam, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ z ∈ Ω, ∀ z' ∈ Ω,
      ‖G_vol lam σ z - G_vol lam σ z'‖ ≤ L_fn lam σ * ‖z - z'‖ := by
    intro lam hlam σ hσ z hz z' hz'
    have hlam_le : ‖lam‖ ≤ 8 / 7 := (by simpa [U_lam, Metric.mem_ball] using hlam : ‖lam‖ < 8 / 7).le
    have hz_le : ‖z - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 2 :=
      (by simpa [Ω, Metric.mem_ball, dist_eq_norm] using hz : _ < _).le
    have hz'_le : ‖z' - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 2 :=
      (by simpa [Ω, Metric.mem_ball, dist_eq_norm] using hz' : _ < _).le
    obtain ⟨hE_s, hH_s⟩ := hEH_sup_S lam hlam σ hσ
    have hf_lip := passage_field_state_lipschitz_local S (hX_sup_S σ hσ) hE_s hH_s hη_S hz_le hz'_le
    have hEH_lam : ‖passageLeftProfiles S q y.1 (w_M σ) (lam • y.2.2.1)‖ +
        ‖passageRightProfiles S q Q y.1 (w_M σ) (lam • y.2.2.2.1)‖ ≤
        (8 / 7) * (‖passageLeftProfiles S q y.1 (w_M σ) y.2.2.1‖ +
          ‖passageRightProfiles S q Q y.1 (w_M σ) y.2.2.2.1‖) := by
      rw [hleft_smul, hright_smul, norm_smul, norm_smul, ← mul_add]
      exact mul_le_mul_of_nonneg_right hlam_le (by positivity)
    dsimp [G_vol, L_fn, I_fast]
    rw [← mul_sub, norm_mul, mul_comm ‖w_M' σ‖]
    calc ‖passageEquation S q Q (scaleFastPoint_local S y lam) (w_M σ) z -
            passageEquation S q Q (scaleFastPoint_local S y lam) (w_M σ) z'‖ * ‖w_M' σ‖
        ≤ (32 * S.field.bound / (S.profileRadius * S.stateRadius) *
            ((8 / 7) * (‖passageLeftProfiles S q y.1 (w_M σ) y.2.2.1‖ +
              ‖passageRightProfiles S q Q y.1 (w_M σ) y.2.2.2.1‖)) * ‖z - z'‖) * ‖w_M' σ‖ :=
          mul_le_mul_of_nonneg_right
            (hf_lip.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hEH_lam
                (by positivity [S.field.bound_positive, S.profileRadius_positive, S.stateRadius_positive]))
              (norm_nonneg _)))
            (norm_nonneg _)
      _ = _ := by ring
  have hI_int_le : ∫ σ in (0 : ℝ)..1, I_fast σ ≤
      (7 / 2) * c' * roomFastPathFactor D * P.profileRadius := by
    have hm : min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt ≤ P.profileRadius :=
      (min_le_left _ _).trans (min_le_left _ _)
    have h74 : (0 : ℝ) ≤ 7 / 4 * c' := by positivity
    have he_P : ‖y.2.2.1‖ ≤ 7 / 4 * c' * P.profileRadius :=
      le_trans (by linarith [hy_e]) (mul_le_mul_of_nonneg_left hm h74)
    have hd_P : ‖y.2.2.2.1‖ ≤ 7 / 4 * c' * P.profileRadius :=
      le_trans (by linarith [hy_d]) (mul_le_mul_of_nonneg_left hm h74)
    have hfac_pos : 0 < roomFastPathFactor D := by linarith [(roomFactors_pos D).2.2.2]
    calc ∫ σ in (0 : ℝ)..1, I_fast σ
        ≤ roomFastPathFactor D * (‖y.2.2.1‖ + ‖y.2.2.2.1‖) := hprof_int_bd
      _ ≤ roomFastPathFactor D * (7 / 4 * c' * P.profileRadius + 7 / 4 * c' * P.profileRadius) :=
          mul_le_mul_of_nonneg_left (add_le_add he_P hd_P) hfac_pos.le
      _ = (7 / 2) * c' * roomFastPathFactor D * P.profileRadius := by ring
  have hP_div_S : P.profileRadius / S.profileRadius ≤ 1 / 64 := by
    rw [div_le_iff₀ S.profileRadius_positive]
    linarith [P.profileRadius_positive]
  have hMi : ∀ lam ∈ U_lam, IntervalIntegrable (M_fn lam) MeasureTheory.volume 0 1 ∧
      ∫ σ in (0 : ℝ)..1, M_fn lam σ ≤ ρ := by
    intro lam _
    refine ⟨hprof_int.const_mul _, ?_⟩
    dsimp [M_fn, ρ]
    rw [intervalIntegral.integral_const_mul]
    have hc_pos : 0 ≤ 8 * S.field.bound / S.profileRadius * (8 / 7) := by
      positivity [S.field.bound_positive, S.profileRadius_positive]
    have h1 := mul_le_mul_of_nonneg_left hI_int_le hc_pos
    have h2 : (8 * S.field.bound / S.profileRadius * (8 / 7)) *
        ((7 / 2) * c' * roomFastPathFactor D * P.profileRadius) =
        32 * S.stateRadius * (c' * roomFastPathFactor D * (S.field.bound / S.stateRadius)) *
          (P.profileRadius / S.profileRadius) := by
      have hp_ne := S.profileRadius_positive.ne'
      have hs_ne := S.stateRadius_positive.ne'
      field_simp [hp_ne, hs_ne]; ring
    have h3 : 32 * S.stateRadius * (c' * roomFastPathFactor D * (S.field.bound / S.stateRadius)) *
        (P.profileRadius / S.profileRadius) ≤
        32 * S.stateRadius * (1 / 2048) * (1 / 64) := by
      have hst_nn := S.stateRadius_positive.le
      have ha : c' * roomFastPathFactor D * (S.field.bound / S.stateRadius) *
          (P.profileRadius / S.profileRadius) ≤ (1 / 2048) * (1 / 64) :=
        mul_le_mul hc'_factors.2.2 hP_div_S (by positivity [P.profileRadius_positive, S.profileRadius_positive])
          (by norm_num)
      calc 32 * S.stateRadius * (c' * roomFastPathFactor D * (S.field.bound / S.stateRadius)) *
              (P.profileRadius / S.profileRadius)
          = 32 * S.stateRadius * ((c' * roomFastPathFactor D * (S.field.bound / S.stateRadius)) *
              (P.profileRadius / S.profileRadius)) := by ring
        _ ≤ 32 * S.stateRadius * ((1 / 2048) * (1 / 64)) :=
            mul_le_mul_of_nonneg_left ha (by positivity)
        _ = 32 * S.stateRadius * (1 / 2048) * (1 / 64) := by ring
    linarith [S.stateRadius_positive]
  have hLi : ∀ lam ∈ U_lam, IntervalIntegrable (L_fn lam) MeasureTheory.volume 0 1 ∧
      ∫ σ in (0 : ℝ)..1, L_fn lam σ ≤ 1 / 2 := by
    intro lam _
    refine ⟨hprof_int.const_mul _, ?_⟩
    dsimp [L_fn]
    rw [intervalIntegral.integral_const_mul]
    have hc_pos : 0 ≤ 32 * S.field.bound / (S.profileRadius * S.stateRadius) * (8 / 7) := by
      positivity [S.field.bound_positive, S.profileRadius_positive, S.stateRadius_positive]
    have h1 := mul_le_mul_of_nonneg_left hI_int_le hc_pos
    have h2 : (32 * S.field.bound / (S.profileRadius * S.stateRadius) * (8 / 7)) *
        ((7 / 2) * c' * roomFastPathFactor D * P.profileRadius) =
        128 * (c' * roomFastPathFactor D * (S.field.bound / S.stateRadius)) *
          (P.profileRadius / S.profileRadius) := by
      have hp_ne := S.profileRadius_positive.ne'
      have hs_ne := S.stateRadius_positive.ne'
      field_simp [hp_ne, hs_ne]; ring
    have ha : c' * roomFastPathFactor D * (S.field.bound / S.stateRadius) *
        (P.profileRadius / S.profileRadius) ≤ (1 / 2048) * (1 / 64) :=
      mul_le_mul hc'_factors.2.2 hP_div_S (by positivity [P.profileRadius_positive, S.profileRadius_positive])
        (by norm_num)
    nlinarith
  obtain ⟨z_vol, hz_vol_an, hz_vol_cont, hz_vol_int, _⟩ :=
    Hilbert16.OneRateLayers.exists_analytic_volterra Metric.isOpen_ball Metric.isOpen_ball
      analyticOnNhd_const hGa hGc hρ_pos hball_Ω hM_bd hL_bd hMi hLi
  -- Derivative and state bound of z_vol lam along Icc 0 1
  have hz_vol_ode : ∀ lam ∈ U_lam,
      z_vol lam 0 = y.2.2.2.2.1 ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ‖z_vol lam τ - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 4) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (z_vol lam) (G_vol lam τ (z_vol lam τ))
        (Icc (0 : ℝ) 1) τ) := by
    intro lam hlam
    refine ⟨?_, fun τ hτ => ?_, fun τ hτ => ?_⟩
    · have h0 := (hz_vol_int lam hlam 0 ⟨le_rfl, zero_le_one⟩).2
      simpa using h0
    · have hbd := (hz_vol_int lam hlam τ hτ).1
      have htri := norm_add_le (z_vol lam τ - y.2.2.2.2.1) (y.2.2.2.2.1 - (S.stateCenter : ℂ))
      rw [sub_add_sub_cancel] at htri
      dsimp [ρ] at hbd
      linarith [S.stateRadius_positive]
    · have hz_c : ContinuousOn (z_vol lam) (Icc (0 : ℝ) 1) := by
        show ContinuousOn ((fun p : ℂ × ℝ => z_vol p.1 p.2) ∘ (fun s : ℝ => (lam, s))) (Icc (0 : ℝ) 1)
        exact hz_vol_cont.comp (continuousOn_const.prodMk continuousOn_id) fun s hs => ⟨hlam, hs⟩
      have hg_c : ContinuousOn (fun σ : ℝ => G_vol lam σ (z_vol lam σ)) (Icc (0 : ℝ) 1) := by
        show ContinuousOn ((fun x : ℂ × ℝ × ℂ => G_vol x.1 x.2.1 x.2.2) ∘
          (fun σ : ℝ => (lam, σ, z_vol lam σ))) (Icc (0 : ℝ) 1)
        exact hGc.comp (continuousOn_const.prodMk (continuousOn_id.prodMk hz_c)) fun s hs =>
          ⟨hlam, hs, hball_Ω lam hlam (by
            rw [Metric.mem_closedBall, dist_eq_norm]
            exact (hz_vol_int lam hlam s hs).1)⟩
      have hint_d := hasDerivWithinAt_integral_of_continuousOn_Icc_local hg_c hτ
      have hd_add := hint_d.const_add y.2.2.2.2.1
      exact hd_add.congr (fun s hs => (hz_vol_int lam hlam s hs).2)
        (hz_vol_int lam hlam τ hτ).2
  -- Prove Pc.output q Q (scaleFastPoint_local S y lam) = z_vol lam 1 for tiny lam via R_log
  let R_log : Set ℂ :=
    {ζ : ℂ | Real.log (‖q‖ / 3) < ζ.re ∧ ζ.re < Real.log (3 * ‖Q‖) ∧ -4 < ζ.im ∧ ζ.im < 4}
  have hR_open : IsOpen R_log :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter
        ((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)))
  let ζ₀ : ℂ := Complex.log q
  have hζ₀_mem : ζ₀ ∈ R_log := by
    have hre : ζ₀.re = Real.log ‖q‖ := Complex.log_re q
    have him : |ζ₀.im| ≤ Real.pi := by rw [Complex.log_im]; exact Complex.abs_arg_le_pi q
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hre]; exact Real.log_lt_log (by linarith) (by linarith)
    · rw [hre]; exact Real.log_lt_log hq_pos (by linarith [hqQ.2.1])
    · linarith [(abs_le.mp him).1, Real.pi_lt_four]
    · linarith [(abs_le.mp him).2, Real.pi_lt_four]
  have hR_star : ∀ ζ ∈ R_log, ∀ τ ∈ Icc (0 : ℝ) 1, ζ₀ + (τ : ℂ) * (ζ - ζ₀) ∈ R_log := by
    intro ζ hζ τ hτ
    have hre : (ζ₀ + (τ : ℂ) * (ζ - ζ₀)).re = (1 - τ) * ζ₀.re + τ * ζ.re := by
      simp [Complex.add_re, Complex.mul_re, Complex.sub_re]; ring
    have him : (ζ₀ + (τ : ℂ) * (ζ - ζ₀)).im = (1 - τ) * ζ₀.im + τ * ζ.im := by
      simp [Complex.add_im, Complex.mul_im, Complex.sub_im]; ring
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ0
    · simpa using hζ₀_mem
    · rcases eq_or_lt_of_le hτ.2 with rfl | hτ1
      · simpa using hζ
      · have h1τ : 0 < 1 - τ := sub_pos.mpr hτ1
        have hconv_lt : ∀ {a b c : ℝ}, c < a → c < b → c < (1 - τ) * a + τ * b := by
          intro a b c ha hb
          calc c = (1 - τ) * c + τ * c := by ring
            _ < (1 - τ) * a + τ * b :=
                add_lt_add (mul_lt_mul_of_pos_left ha h1τ) (mul_lt_mul_of_pos_left hb hτ0)
        have hconv_gt : ∀ {a b c : ℝ}, a < c → b < c → (1 - τ) * a + τ * b < c := by
          intro a b c ha hb
          calc (1 - τ) * a + τ * b < (1 - τ) * c + τ * c :=
                add_lt_add (mul_lt_mul_of_pos_left ha h1τ) (mul_lt_mul_of_pos_left hb hτ0)
            _ = c := by ring
        rcases hζ₀_mem with ⟨h0_1, h0_2, h0_3, h0_4⟩
        rcases hζ with ⟨h1_1, h1_2, h1_3, h1_4⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [hre]; exact hconv_lt h0_1 h1_1
        · rw [hre]; exact hconv_gt h0_2 h1_2
        · rw [him]; exact hconv_lt h0_3 h1_3
        · rw [him]; exact hconv_gt h0_4 h1_4
  -- Bounds on R_log via compactness of closedBall 0 (Real.log (3 * ‖Q‖) + 8)
  let R_rad : ℝ := Real.log (3 * ‖Q‖) + 8
  have hlog_3Q_pos : 0 < Real.log (3 * ‖Q‖) := Real.log_pos (by linarith [hQ3])
  have hR_sub_ball : R_log ⊆ Metric.closedBall (0 : ℂ) R_rad := by
    intro ζ hζ
    rw [Metric.mem_closedBall, dist_zero_right]
    have hlog_q3_pos : 0 < Real.log (‖q‖ / 3) := Real.log_pos (by linarith [hq3])
    have hre_abs : |ζ.re| ≤ Real.log (3 * ‖Q‖) :=
      abs_le.mpr ⟨by linarith [hζ.1, hlog_q3_pos, hlog_3Q_pos], hζ.2.1.le⟩
    have him_abs : |ζ.im| ≤ 4 := abs_le.mpr ⟨hζ.2.2.1.le, hζ.2.2.2.le⟩
    have htri := Complex.norm_le_abs_re_add_abs_im ζ
    dsimp [R_rad]; linarith
  let D_log : ℝ := 2 * R_rad + 1
  have hD_log_pos : 0 < D_log := by
    dsimp [D_log, R_rad]; linarith [hlog_3Q_pos]
  have hζ_diff_le : ∀ ζ ∈ R_log, ‖ζ - ζ₀‖ ≤ D_log := by
    intro ζ hζ
    have h1 : ‖ζ‖ ≤ R_rad := by simpa [Metric.mem_closedBall] using hR_sub_ball hζ
    have h2 : ‖ζ₀‖ ≤ R_rad := by simpa [Metric.mem_closedBall] using hR_sub_ball hζ₀_mem
    dsimp [D_log]; linarith [norm_sub_le ζ ζ₀]
  have hlogSlow_bd : ∀ ζ ∈ R_log, ‖logSlowProfiles_local S q Q ζ y.2.1‖ ≤ S.profileRadius / 2 := by
    intro ζ hζ
    have hexp_lo : ‖q‖ / 3 < Real.exp ζ.re :=
      (Real.exp_log (by linarith : 0 < ‖q‖ / 3)).symm.trans_lt (Real.exp_lt_exp.mpr hζ.1)
    have hexp_hi : Real.exp ζ.re < 3 * ‖Q‖ :=
      (Real.exp_lt_exp.mpr hζ.2.1).trans_eq (Real.exp_log (by linarith : 0 < 3 * ‖Q‖))
    have hle_fac : ‖logSlowProfiles_local S q Q ζ y.2.1‖ ≤ roomSlowPathFactor D * ‖y.2.1‖ := by
      obtain ⟨h1, _, _, _⟩ := roomFactors_pos D
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg y.2.1))).mpr fun j => ?_
      unfold logSlowProfiles_local
      rw [norm_mul]
      let rj : ℝ := ((S.slow.exponent j : ℚ) : ℝ)
      have hexp_rj : ‖Complex.exp (((S.slow.exponent j : ℚ) : ℂ) *
          (ζ - Complex.log (if S.slow.exponent j < 0 then q else Q)))‖ ≤ Real.rpow 3 |rj| := by
        rw [Complex.norm_exp]
        have hre : (((S.slow.exponent j : ℚ) : ℂ) *
            (ζ - Complex.log (if S.slow.exponent j < 0 then q else Q))).re =
            rj * (ζ.re - Real.log ‖if S.slow.exponent j < 0 then q else Q‖) := by
          simp [Complex.mul_re, Complex.sub_re, Complex.log_re, rj]
        rw [hre]
        have hrpow_log : Real.log (Real.rpow 3 |rj|) = |rj| * Real.log 3 :=
          Real.log_rpow (by norm_num) |rj|
        have hbound_log : rj * (ζ.re - Real.log ‖if S.slow.exponent j < 0 then q else Q‖) ≤
            |rj| * Real.log 3 := by
          split_ifs with hneg
          · have hrj_neg : rj < 0 := Rat.cast_lt_zero.mpr hneg
            have hlog_ge : -Real.log 3 ≤ ζ.re - Real.log ‖q‖ := by
              have h1 := hζ.1.le
              rw [Real.log_div hq_pos.ne' (by norm_num)] at h1
              linarith
            rw [abs_of_neg hrj_neg]; nlinarith
          · have hrj_nn : 0 ≤ rj := Rat.cast_nonneg.mpr (not_lt.mp hneg)
            have hlog_le : ζ.re - Real.log ‖Q‖ ≤ Real.log 3 := by
              have h1 := hζ.2.1.le
              rw [Real.log_mul (by norm_num) hQ_pos.ne'] at h1
              linarith
            rw [abs_of_nonneg hrj_nn]
            exact mul_le_mul_of_nonneg_left hlog_le hrj_nn
        exact (Real.exp_le_exp.mpr (hbound_log.trans_eq hrpow_log.symm)).trans_eq
          (Real.exp_log (Real.rpow_pos_of_pos (by norm_num) _))
      have hterm_le : Real.rpow 3 |rj| ≤ roomSlowPathFactor D := by
        change (3 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤ roomSlowPathFactor D
        dsimp [roomSlowPathFactor, D, additiveBRoomData]
        have hs : (3 : ℝ) ^ |((S.slow.exponent j : ℚ) : ℝ)| ≤
            ∑ i : Fin S.slow.count, (3 : ℝ) ^ |((S.slow.exponent i : ℚ) : ℝ)| :=
          Finset.single_le_sum
            (f := fun i : Fin S.slow.count => (3 : ℝ) ^ |((S.slow.exponent i : ℚ) : ℝ)|)
            (fun _ _ => Real.rpow_nonneg (by norm_num) _) (Finset.mem_univ j)
        linarith only [hs]
      calc ‖y.2.1 j‖ * ‖Complex.exp _‖ ≤ ‖y.2.1‖ * Real.rpow 3 |rj| :=
            mul_le_mul (norm_le_pi_norm y.2.1 j) hexp_rj (norm_nonneg _) (norm_nonneg y.2.1)
        _ ≤ ‖y.2.1‖ * roomSlowPathFactor D := mul_le_mul_of_nonneg_left hterm_le (norm_nonneg y.2.1)
        _ = roomSlowPathFactor D * ‖y.2.1‖ := mul_comm _ _
    have hm : min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt ≤ P.profileRadius :=
      (min_le_left _ _).trans (min_le_left _ _)
    have h74 : (0 : ℝ) ≤ 7 / 4 * c' := by positivity
    have hχ_P : ‖y.2.1‖ ≤ 7 / 4 * c' * P.profileRadius :=
      le_trans (by linarith [hy_χ]) (mul_le_mul_of_nonneg_left hm h74)
    have hfac_pos : 0 < roomSlowPathFactor D := by linarith [(roomFactors_pos D).1]
    have h3 : roomSlowPathFactor D * ‖y.2.1‖ ≤
        (7 / 4 * P.profileRadius) * (c' * roomSlowPathFactor D) := by nlinarith
    have h4 : (7 / 4 * P.profileRadius) * (c' * roomSlowPathFactor D) ≤
        (7 / 4 * P.profileRadius) * (1 / 2048) :=
      mul_le_mul_of_nonneg_left hc'_factors.1 (mul_nonneg (by norm_num) P.profileRadius_positive.le)
    linarith [P.profileRadius_positive]
  have hlogFast_cont : Continuous (fun ζ : ℂ =>
      ‖logLeftProfiles_local S q y.1 ζ y.2.2.1‖ +
      ‖logRightProfiles_local S q Q y.1 ζ y.2.2.2.1‖) := by
    have hcL : Continuous (fun ζ : ℂ => logLeftProfiles_local S q y.1 ζ y.2.2.1) := by
      rw [continuous_pi_iff]; intro j; unfold logLeftProfiles_local; fun_prop
    have hcR : Continuous (fun ζ : ℂ => logRightProfiles_local S q Q y.1 ζ y.2.2.2.1) := by
      rw [continuous_pi_iff]; intro j; unfold logRightProfiles_local; fun_prop
    exact (continuous_norm.comp hcL).add (continuous_norm.comp hcR)
  obtain ⟨B_fast, hB_fast⟩ := (isCompact_closedBall (0 : ℂ) R_rad).exists_bound_of_continuousOn
    hlogFast_cont.continuousOn
  let K_fast : ℝ := max 1 B_fast
  have hK_fast_pos : 0 < K_fast := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlogFast_bd : ∀ (lam : ℂ), ∀ ζ ∈ R_log,
      ‖logLeftProfiles_local S q y.1 ζ (lam • y.2.2.1)‖ +
        ‖logRightProfiles_local S q Q y.1 ζ (lam • y.2.2.2.1)‖ ≤ ‖lam‖ * K_fast := by
    intro lam ζ hζ
    have hsmL : logLeftProfiles_local S q y.1 ζ (lam • y.2.2.1) =
        lam • logLeftProfiles_local S q y.1 ζ y.2.2.1 := by
      ext j; simp [logLeftProfiles_local]; ring
    have hsmR : logRightProfiles_local S q Q y.1 ζ (lam • y.2.2.2.1) =
        lam • logRightProfiles_local S q Q y.1 ζ y.2.2.2.1 := by
      ext j; simp [logRightProfiles_local]; ring
    rw [hsmL, hsmR, norm_smul, norm_smul, ← mul_add]
    have h1 := hB_fast ζ (hR_sub_ball hζ)
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖logLeftProfiles_local S q y.1 ζ y.2.2.1‖ +
        ‖logRightProfiles_local S q Q y.1 ζ y.2.2.2.1‖ ≤ K_fast :=
      (le_abs_self _).trans (h1.trans (le_max_right 1 B_fast))
    exact mul_le_mul_of_nonneg_left h2 (norm_nonneg lam)
  let C_val_R : ℝ := (3 * ‖Q‖) * (8 * S.field.bound / S.profileRadius) * K_fast * D_log
  let C_lip_R : ℝ := (36 * (1 + ‖Q‖)) * (32 * S.field.bound / (S.profileRadius * S.stateRadius)) * K_fast
  have hC_val_pos : 0 < C_val_R := by
    dsimp [C_val_R]
    positivity [hQ_pos, S.field.bound_positive, S.profileRadius_positive, hK_fast_pos, hD_log_pos]
  have hC_lip_pos : 0 < C_lip_R := by
    dsimp [C_lip_R]
    positivity [hQ_pos, S.field.bound_positive, S.profileRadius_positive, S.stateRadius_positive, hK_fast_pos]
  let r_tiny : ℝ := min (1 / 2)
    (min (S.profileRadius / (4 * K_fast))
      (min (S.stateRadius / (8 * C_val_R)) (1 / (2 * C_lip_R))))
  have hr_tiny_pos : 0 < r_tiny :=
    lt_min (by norm_num) (lt_min (div_pos S.profileRadius_positive (mul_pos (by norm_num) hK_fast_pos))
      (lt_min (div_pos S.stateRadius_positive (mul_pos (by norm_num) hC_val_pos))
        (div_pos one_pos (mul_pos (by norm_num) hC_lip_pos))))
  -- Pointwise equality on Metric.ball 0 r_tiny via holomorphic Picard iterates on R_log
  have htiny_eq : ∀ lam ∈ Metric.ball (0 : ℂ) r_tiny,
      Pc.output q Q (scaleFastPoint_local S y lam) = z_vol lam 1 := by
    intro lam hlam
    have hlam_lt : ‖lam‖ < r_tiny := by simpa [Metric.mem_ball] using hlam
    have hlam_U : lam ∈ U_lam := by
      rw [Metric.mem_ball, dist_zero_right]
      have : r_tiny ≤ 1 / 2 := min_le_left _ _
      linarith
    have hlam_prof : ‖lam‖ * K_fast ≤ S.profileRadius / 4 := by
      have h1 : ‖lam‖ ≤ S.profileRadius / (4 * K_fast) :=
        hlam_lt.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h2 := (le_div_iff₀ (mul_pos (by norm_num) hK_fast_pos)).mp h1
      linarith
    have hlam_val : ‖lam‖ * C_val_R ≤ S.stateRadius / 8 := by
      have h1 : ‖lam‖ ≤ S.stateRadius / (8 * C_val_R) :=
        hlam_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 := (le_div_iff₀ (mul_pos (by norm_num) hC_val_pos)).mp h1
      linarith
    have hlam_lip : ‖lam‖ * C_lip_R ≤ 1 / 2 := by
      have h1 : ‖lam‖ ≤ 1 / (2 * C_lip_R) :=
        hlam_lt.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h2 := (le_div_iff₀ (mul_pos (by norm_num) hC_lip_pos)).mp h1
      linarith
    let y_lam := scaleFastPoint_local S y lam
    have hlogK_an : AnalyticOnNhd ℂ (fun ζz : ℂ × ℂ => logPassageKernel_local S q Q y_lam ζz.1 ζz.2)
        (R_log ×ˢ Ω) := by
      intro ζz ⟨hζ, hz⟩
      have hz_S : ‖ζz.2 - (S.stateCenter : ℂ)‖ < S.stateRadius := by
        have hz' : ‖ζz.2 - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
          simpa [Ω, Metric.mem_ball, dist_eq_norm] using hz
        linarith [S.stateRadius_positive]
      have hfast_sum := (hlogFast_bd lam ζz.1 hζ).trans hlam_prof
      have hdom_S : Fin.append (Fin.append (Fin.append (Fin.append
          (logSlowProfiles_local S q Q ζz.1 y.2.1)
          (logLeftProfiles_local S q y.1 ζz.1 (lam • y.2.2.1)))
          (logRightProfiles_local S q Q y.1 ζz.1 (lam • y.2.2.2.1)))
          (fun _ : Fin 1 => ζz.2)) y.2.2.2.2.2 ∈ S.field.domain := by
        apply S.larger_room
        · exact lt_of_le_of_lt (hlogSlow_bd ζz.1 hζ) (half_lt_self S.profileRadius_positive)
        · have hnn := norm_nonneg (logRightProfiles_local S q Q y.1 ζz.1 (lam • y.2.2.2.1))
          have hrp := S.profileRadius_positive
          linarith only [hfast_sum, hnn, hrp]
        · have hnn := norm_nonneg (logLeftProfiles_local S q y.1 ζz.1 (lam • y.2.2.1))
          have hrp := S.profileRadius_positive
          linarith only [hfast_sum, hnn, hrp]
        · exact hz_S
        · exact lt_of_le_of_lt hη_S (half_lt_self S.parameterRadius_positive)
      have hfst : AnalyticAt ℂ (fun p : ℂ × ℂ => p.1) ζz :=
        (ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt ζz
      have hsnd : AnalyticAt ℂ (fun p : ℂ × ℂ => p.2) ζz :=
        (ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt ζz
      have harg_an : AnalyticAt ℂ (fun p : ℂ × ℂ =>
          Fin.append (Fin.append (Fin.append (Fin.append
            (logSlowProfiles_local S q Q p.1 y.2.1)
            (logLeftProfiles_local S q y.1 p.1 (lam • y.2.2.1)))
            (logRightProfiles_local S q Q y.1 p.1 (lam • y.2.2.2.1)))
            (fun _ : Fin 1 => p.2)) y.2.2.2.2.2) ζz := by
        refine passage_analyticAt_finAppend_local
          (passage_analyticAt_finAppend_local
            (passage_analyticAt_finAppend_local
              (passage_analyticAt_finAppend_local ?_ ?_) ?_)
            (analyticAt_pi_iff.mpr fun _ => hsnd))
          analyticAt_const
        · rw [analyticAt_pi_iff]; intro j; unfold logSlowProfiles_local
          exact analyticAt_const.mul ((analyticAt_const.mul (hfst.sub analyticAt_const)).cexp)
        · rw [analyticAt_pi_iff]; intro j; unfold logLeftProfiles_local
          exact (analyticAt_const.mul ((analyticAt_const.mul (hfst.sub analyticAt_const)).cexp)).mul
            ((analyticAt_const.mul ((hfst.cexp.add
              (analyticAt_const.mul (hfst.sub analyticAt_const))).sub analyticAt_const)).cexp)
        · rw [analyticAt_pi_iff]; intro j; unfold logRightProfiles_local
          exact (analyticAt_const.mul ((analyticAt_const.mul (hfst.sub analyticAt_const)).cexp)).mul
            ((analyticAt_const.mul (analyticAt_const.sub (hfst.cexp.add
              (analyticAt_const.mul (hfst.sub analyticAt_const))))).cexp)
      exact hfst.cexp.mul ((S.field.analytic _ hdom_S).comp_of_eq harg_an rfl)
    have hlogK_bd : ∀ ζ₁ ∈ R_log, ∀ ζ₂ ∈ R_log, ∀ z ∈ Ω,
        ‖logPassageKernel_local S q Q y_lam ζ₁ z * (ζ₂ - ζ₀)‖ ≤ S.stateRadius / 8 := by
      intro ζ₁ hζ₁ ζ₂ hζ₂ z hz
      have hz_S : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius := by
        have hz' : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
          simpa [Ω, Metric.mem_ball, dist_eq_norm] using hz
        linarith [S.stateRadius_positive]
      have hfast_sum := (hlogFast_bd lam ζ₁ hζ₁).trans hlam_prof
      have hf_bd := passage_field_value_bound_local S
        (E := logLeftProfiles_local S q y.1 ζ₁ (lam • y.2.2.1))
        (H := logRightProfiles_local S q Q y.1 ζ₁ (lam • y.2.2.2.1))
        (hlogSlow_bd ζ₁ hζ₁)
        (by
          have hnn := norm_nonneg (logRightProfiles_local S q Q y.1 ζ₁ (lam • y.2.2.2.1))
          linarith only [hfast_sum, hnn])
        (by
          have hnn := norm_nonneg (logLeftProfiles_local S q y.1 ζ₁ (lam • y.2.2.1))
          linarith only [hfast_sum, hnn])
        hη_S hz_S
      have hexp_norm : ‖Complex.exp ζ₁‖ ≤ 3 * ‖Q‖ := by
        rw [Complex.norm_exp]
        exact ((Real.exp_lt_exp.mpr hζ₁.2.1).trans_eq (Real.exp_log (by linarith : 0 < 3 * ‖Q‖))).le
      unfold logPassageKernel_local
      rw [norm_mul, norm_mul]
      have hfac_nn : 0 ≤ (8 * S.field.bound / S.profileRadius) * (‖lam‖ * K_fast) :=
        mul_nonneg (div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
          S.profileRadius_positive.le) (mul_nonneg (norm_nonneg lam) hK_fast_pos.le)
      calc ‖Complex.exp ζ₁‖ * ‖S.field.value _‖ * ‖ζ₂ - ζ₀‖
          ≤ (3 * ‖Q‖) * ((8 * S.field.bound / S.profileRadius) * (‖lam‖ * K_fast)) * D_log :=
            mul_le_mul
              (mul_le_mul hexp_norm
                (hf_bd.trans (mul_le_mul_of_nonneg_left (hlogFast_bd lam ζ₁ hζ₁)
                  (div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
                    S.profileRadius_positive.le)))
                (norm_nonneg _) (by positivity))
              (hζ_diff_le ζ₂ hζ₂) (norm_nonneg _) (mul_nonneg (by positivity) hfac_nn)
        _ = ‖lam‖ * C_val_R := by dsimp [C_val_R]; ring
        _ ≤ S.stateRadius / 8 := hlam_val
    -- Holomorphic Picard iterates H : ℕ → ℂ → ℂ on R_log
    let H_iter : ℕ → ℂ → ℂ := Nat.rec (fun _ => y.2.2.2.2.1) fun _ prev ζ =>
      y.2.2.2.2.1 + ∫ s in (0 : ℝ)..1,
        logPassageKernel_local S q Q y_lam (ζ₀ + (s : ℂ) * (ζ - ζ₀))
          (prev (ζ₀ + (s : ℂ) * (ζ - ζ₀))) * (ζ - ζ₀)
    have hH_props : ∀ k : ℕ,
        AnalyticOnNhd ℂ (H_iter k) R_log ∧
        H_iter k ζ₀ = y.2.2.2.2.1 ∧
        (∀ ζ ∈ R_log, H_iter k ζ ∈ Ω) ∧
        (∀ ζ ∈ R_log, HasDerivAt (H_iter (k + 1))
          (logPassageKernel_local S q Q y_lam ζ (H_iter k ζ)) ζ) := by
      -- Prove first 3 by induction, then get HasDerivAt for k + 1
      have hcore : ∀ k : ℕ,
          AnalyticOnNhd ℂ (H_iter k) R_log ∧
          H_iter k ζ₀ = y.2.2.2.2.1 ∧
          (∀ ζ ∈ R_log, H_iter k ζ ∈ Ω) := by
        intro k
        induction k with
        | zero =>
          refine ⟨analyticOnNhd_const, rfl, fun _ _ => ?_⟩
          exact hball_Ω lam hlam_U (Metric.mem_closedBall_self hρ_pos.le)
        | succ k ih =>
          obtain ⟨hk_an, _, hk_mem⟩ := ih
          let fk : ℂ → ℂ := fun ζ => logPassageKernel_local S q Q y_lam ζ (H_iter k ζ)
          have hfk_an : AnalyticOnNhd ℂ fk R_log := fun ζ hζ =>
            (hlogK_an (ζ, H_iter k ζ) ⟨hζ, hk_mem ζ hζ⟩).comp_of_eq
              (analyticAt_id.prod (hk_an ζ hζ)) rfl
          obtain ⟨hprim_an, _, hprim_zero⟩ :=
            exists_convex_primitive_1d_local hR_open hζ₀_mem hR_star hfk_an
          refine ⟨analyticOnNhd_const.add hprim_an, ?_, fun ζ hζ => ?_⟩
          · dsimp only at hprim_zero
            change y.2.2.2.2.1 + (∫ s in (0 : ℝ)..1, fk (ζ₀ + (s : ℂ) * (ζ₀ - ζ₀)) * (ζ₀ - ζ₀)) = _
            rw [hprim_zero, add_zero]
          · apply hball_Ω lam hlam_U
            rw [Metric.mem_closedBall, dist_eq_norm]
            change ‖(y.2.2.2.2.1 + ∫ s in (0 : ℝ)..1, fk (ζ₀ + (s : ℂ) * (ζ - ζ₀)) * (ζ - ζ₀)) -
              y.2.2.2.2.1‖ ≤ ρ
            rw [add_sub_cancel_left]
            have hseg_c : ContinuousOn (fun s : ℝ => fk (ζ₀ + (s : ℂ) * (ζ - ζ₀)) * (ζ - ζ₀))
                (Icc (0 : ℝ) 1) :=
              (hfk_an.continuousOn.comp
                (continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const))
                (fun s hs => hR_star ζ hζ s hs)).mul continuousOn_const
            have h1 : ‖∫ s in (0 : ℝ)..1, fk (ζ₀ + (s : ℂ) * (ζ - ζ₀)) * (ζ - ζ₀)‖ ≤
                ∫ s in (0 : ℝ)..1, ‖fk (ζ₀ + (s : ℂ) * (ζ - ζ₀)) * (ζ - ζ₀)‖ :=
              intervalIntegral.norm_integral_le_integral_norm zero_le_one
            have hseg_int : IntervalIntegrable
                (fun s : ℝ => ‖fk (ζ₀ + (s : ℂ) * (ζ - ζ₀)) * (ζ - ζ₀)‖)
                MeasureTheory.volume 0 1 :=
              (continuous_norm.comp_continuousOn hseg_c).intervalIntegrable_of_Icc zero_le_one
            have h2 := intervalIntegral.integral_mono_on zero_le_one
              hseg_int intervalIntegrable_const
              fun s hs => hlogK_bd (ζ₀ + (s : ℂ) * (ζ - ζ₀)) (hR_star ζ hζ s hs) ζ hζ
                (H_iter k (ζ₀ + (s : ℂ) * (ζ - ζ₀))) (hk_mem _ (hR_star ζ hζ s hs))
            rw [intervalIntegral.integral_const] at h2
            simp only [sub_zero, one_smul] at h2
            exact h1.trans h2
      intro k
      obtain ⟨hk_an, hk_z0, hk_mem⟩ := hcore k
      let fk : ℂ → ℂ := fun ζ => logPassageKernel_local S q Q y_lam ζ (H_iter k ζ)
      have hfk_an : AnalyticOnNhd ℂ fk R_log := fun ζ hζ =>
        (hlogK_an (ζ, H_iter k ζ) ⟨hζ, hk_mem ζ hζ⟩).comp_of_eq
          (analyticAt_id.prod (hk_an ζ hζ)) rfl
      obtain ⟨_, hprim_deriv, _⟩ :=
        exists_convex_primitive_1d_local hR_open hζ₀_mem hR_star hfk_an
      refine ⟨hk_an, hk_z0, hk_mem, fun ζ hζ => ?_⟩
      exact (hprim_deriv ζ hζ).const_add y.2.2.2.2.1
    -- Contraction along any path w_p with w_p 0 = q, w_p τ ∈ slitPlane, log(w_p τ / q) = log(w_p τ) - log q
    have hpath_contract : ∀ (w_p w_p' z_p : ℝ → ℂ),
        w_p 0 = q →
        ContinuousOn w_p (Icc (0 : ℝ) 1) →
        ContinuousOn w_p' (Icc (0 : ℝ) 1) →
        (∀ τ ∈ Icc (0 : ℝ) 1,
          w_p τ ∈ Complex.slitPlane ∧
          ‖q‖ / 2 ≤ ‖w_p τ‖ ∧ ‖w_p τ‖ ≤ 2 * ‖Q‖ ∧
          ‖w_p' τ‖ ≤ 36 * (1 + ‖Q‖) ∧
          HasDerivWithinAt w_p (w_p' τ) (Icc (0 : ℝ) 1) τ ∧
          Complex.log (w_p τ / q) = Complex.log (w_p τ) - Complex.log q) →
        z_p 0 = y.2.2.2.2.1 →
        (∀ τ ∈ Icc (0 : ℝ) 1, z_p τ ∈ Ω) →
        (∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z_p
          (w_p' τ * passageEquation S q Q y_lam (w_p τ) (z_p τ)) (Icc (0 : ℝ) 1) τ) →
        ∀ (k : ℕ), ∀ τ ∈ Icc (0 : ℝ) 1,
          ‖H_iter k (Complex.log (w_p τ)) - z_p τ‖ ≤ S.stateRadius * (1 / 2 : ℝ) ^ k := by
      intro w_p w_p' z_p hwp0 hwp_c hwp'_c hwp_pt hzp0 hzp_Ω hzp_d
      have hlog_mem : ∀ τ ∈ Icc (0 : ℝ) 1, Complex.log (w_p τ) ∈ R_log := by
        intro τ hτ
        obtain ⟨_, hw_lo, hw_hi, _, _, _⟩ := hwp_pt τ hτ
        have hw_pos : 0 < ‖w_p τ‖ := by linarith
        have him : |(Complex.log (w_p τ)).im| ≤ Real.pi := by
          rw [Complex.log_im]; exact Complex.abs_arg_le_pi (w_p τ)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Complex.log_re]; exact Real.log_lt_log (by linarith) (by linarith)
        · rw [Complex.log_re]; exact Real.log_lt_log hw_pos (by linarith)
        · linarith [(abs_le.mp him).1, Real.pi_lt_four]
        · linarith [(abs_le.mp him).2, Real.pi_lt_four]
      have hK_pullback : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : ℂ,
          logPassageKernel_local S q Q y_lam (Complex.log (w_p τ)) z * ((w_p τ)⁻¹ * w_p' τ) =
            w_p' τ * passageEquation S q Q y_lam (w_p τ) z := by
        intro τ hτ z
        obtain ⟨_, hw_lo, _, _, _, hlogdiv⟩ := hwp_pt τ hτ
        have hw_ne : w_p τ ≠ 0 := norm_pos_iff.mp (by linarith)
        have hexp_w : Complex.exp (Complex.log (w_p τ)) = w_p τ := Complex.exp_log hw_ne
        have hact_eq : Complex.exp (Complex.log (w_p τ)) +
            y.1 * q * (Complex.log (w_p τ) - Complex.log q) =
            AdditiveA.complexAction q y.1 (w_p τ) := by
          unfold AdditiveA.complexAction
          rw [hexp_w, hlogdiv]
        have harg_eq : Fin.append (Fin.append (Fin.append (Fin.append
            (logSlowProfiles_local S q Q (Complex.log (w_p τ)) y.2.1)
            (logLeftProfiles_local S q y.1 (Complex.log (w_p τ)) (lam • y.2.2.1)))
            (logRightProfiles_local S q Q y.1 (Complex.log (w_p τ)) (lam • y.2.2.2.1)))
            (fun _ : Fin 1 => z)) y.2.2.2.2.2 =
            passageArguments S q Q y_lam (w_p τ) z := by
          unfold passageArguments logSlowProfiles_local passageSlowProfiles
            logLeftProfiles_local passageLeftProfiles logRightProfiles_local passageRightProfiles
          simp only [y_lam, hact_eq]
        unfold logPassageKernel_local passageEquation
        rw [harg_eq, hexp_w]
        calc w_p τ * S.field.value (passageArguments S q Q y_lam (w_p τ) z) * ((w_p τ)⁻¹ * w_p' τ)
            = (w_p τ * (w_p τ)⁻¹) * w_p' τ * S.field.value (passageArguments S q Q y_lam (w_p τ) z) := by ring
          _ = w_p' τ * S.field.value (passageArguments S q Q y_lam (w_p τ) z) := by
                rw [mul_inv_cancel₀ hw_ne, one_mul]
      have hzp_cont : ContinuousOn z_p (Icc (0 : ℝ) 1) := fun τ hτ => (hzp_d τ hτ).continuousWithinAt
      have hlog_wp_cont : ContinuousOn (fun τ : ℝ => Complex.log (w_p τ)) (Icc (0 : ℝ) 1) :=
        fun τ hτ => (Complex.hasDerivAt_log (hwp_pt τ hτ).1).continuousAt.comp_continuousWithinAt
          (hwp_c τ hτ)
      intro k
      induction k with
      | zero =>
        intro τ hτ
        simp only [pow_zero, mul_one]
        change ‖y.2.2.2.2.1 - z_p τ‖ ≤ S.stateRadius
        have hz_lt : ‖z_p τ - (S.stateCenter : ℂ)‖ < S.stateRadius / 2 := by
          simpa [Ω, Metric.mem_ball, dist_eq_norm] using hzp_Ω τ hτ
        have htri := norm_sub_le (y.2.2.2.2.1 - (S.stateCenter : ℂ)) (z_p τ - (S.stateCenter : ℂ))
        rw [sub_sub_sub_cancel_right] at htri
        have hsr := S.stateRadius_positive
        linarith only [hz_in_S, hz_lt, htri, hsr]
      | succ k ih =>
        obtain ⟨hk_an, hk_z0, hk_mem, hk1_d⟩ := hH_props k
        obtain ⟨hk1_an, hk1_z0, _, _⟩ := hH_props (k + 1)
        let d_fn : ℝ → ℂ := fun τ => H_iter (k + 1) (Complex.log (w_p τ)) - z_p τ
        let d_fn' : ℝ → ℂ := fun τ =>
          w_p' τ * (passageEquation S q Q y_lam (w_p τ) (H_iter k (Complex.log (w_p τ))) -
            passageEquation S q Q y_lam (w_p τ) (z_p τ))
        have hd_deriv : ∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt d_fn (d_fn' τ) (Icc (0 : ℝ) 1) τ := by
          intro τ hτ
          have hlog_d : HasDerivWithinAt (fun s : ℝ => Complex.log (w_p s))
              ((w_p τ)⁻¹ * w_p' τ) (Icc (0 : ℝ) 1) τ :=
            (Complex.hasDerivAt_log (hwp_pt τ hτ).1).comp_hasDerivWithinAt τ (hwp_pt τ hτ).2.2.2.2.1
          have hH_d := (hk1_d (Complex.log (w_p τ)) (hlog_mem τ hτ)).comp_hasDerivWithinAt τ hlog_d
          have hsub := hH_d.sub (hzp_d τ hτ)
          refine hsub.congr_deriv ?_
          rw [hK_pullback τ hτ]
          dsimp [d_fn']; ring
        have hd'_cont : ContinuousOn d_fn' (Icc (0 : ℝ) 1) := by
          have hHk_c : ContinuousOn (fun τ : ℝ => H_iter k (Complex.log (w_p τ))) (Icc (0 : ℝ) 1) := by
            show ContinuousOn (H_iter k ∘ (fun τ : ℝ => Complex.log (w_p τ))) (Icc (0 : ℝ) 1)
            exact hk_an.continuousOn.comp hlog_wp_cont hlog_mem
          have hpe_eq : ∀ (g : ℝ → ℂ), ∀ τ ∈ Icc (0 : ℝ) 1,
              w_p' τ * passageEquation S q Q y_lam (w_p τ) (g τ) =
                logPassageKernel_local S q Q y_lam (Complex.log (w_p τ)) (g τ) *
                  ((w_p τ)⁻¹ * w_p' τ) := fun g τ hτ => (hK_pullback τ hτ (g τ)).symm
          have hinv_c : ContinuousOn (fun τ : ℝ => (w_p τ)⁻¹ * w_p' τ) (Icc (0 : ℝ) 1) :=
            (hwp_c.inv₀ fun τ hτ => norm_pos_iff.mp (by linarith [(hwp_pt τ hτ).2.1])).mul hwp'_c
          have hc1_ker : ContinuousOn
              (fun τ : ℝ => logPassageKernel_local S q Q y_lam (Complex.log (w_p τ))
                (H_iter k (Complex.log (w_p τ)))) (Icc (0 : ℝ) 1) := by
            show ContinuousOn ((fun ζz : ℂ × ℂ => logPassageKernel_local S q Q y_lam ζz.1 ζz.2) ∘
              (fun τ : ℝ => (Complex.log (w_p τ), H_iter k (Complex.log (w_p τ))))) (Icc (0 : ℝ) 1)
            exact hlogK_an.continuousOn.comp (hlog_wp_cont.prodMk hHk_c)
              fun τ hτ => ⟨hlog_mem τ hτ, hk_mem _ (hlog_mem τ hτ)⟩
          have hc1 : ContinuousOn
              (fun τ : ℝ => w_p' τ * passageEquation S q Q y_lam (w_p τ)
                (H_iter k (Complex.log (w_p τ)))) (Icc (0 : ℝ) 1) :=
            (hc1_ker.mul hinv_c).congr (hpe_eq _)
          have hc2_ker : ContinuousOn
              (fun τ : ℝ => logPassageKernel_local S q Q y_lam (Complex.log (w_p τ)) (z_p τ))
              (Icc (0 : ℝ) 1) := by
            show ContinuousOn ((fun ζz : ℂ × ℂ => logPassageKernel_local S q Q y_lam ζz.1 ζz.2) ∘
              (fun τ : ℝ => (Complex.log (w_p τ), z_p τ))) (Icc (0 : ℝ) 1)
            exact hlogK_an.continuousOn.comp (hlog_wp_cont.prodMk hzp_cont)
              fun τ hτ => ⟨hlog_mem τ hτ, hzp_Ω τ hτ⟩
          have hc2 : ContinuousOn
              (fun τ : ℝ => w_p' τ * passageEquation S q Q y_lam (w_p τ) (z_p τ)) (Icc (0 : ℝ) 1) :=
            (hc2_ker.mul hinv_c).congr (hpe_eq _)
          exact (hc1.sub hc2).congr fun τ _ => by dsimp [d_fn']; ring
        have hd0 : d_fn 0 = 0 := by
          dsimp [d_fn]
          rw [hwp0, hk1_z0, hzp0, sub_self]
        intro τ hτ
        have hint := integral_eq_sub_of_hasDerivWithinAt_Icc_local hd'_cont hd_deriv hτ
        rw [hd0, sub_zero] at hint
        have hpt_lip : ∀ σ ∈ Icc (0 : ℝ) τ,
            ‖d_fn' σ‖ ≤ (1 / 2) * (S.stateRadius * (1 / 2 : ℝ) ^ k) := by
          intro σ hσ
          have hσ1 : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ.1, hσ.2.trans hτ.2⟩
          obtain ⟨_, hw_lo, _, hw_sp, _, hlogdiv⟩ := hwp_pt σ hσ1
          have hw_ne : w_p σ ≠ 0 := norm_pos_iff.mp (by linarith)
          have hexp_w : Complex.exp (Complex.log (w_p σ)) = w_p σ := Complex.exp_log hw_ne
          have hact_eq : Complex.exp (Complex.log (w_p σ)) +
              y.1 * q * (Complex.log (w_p σ) - Complex.log q) =
              AdditiveA.complexAction q y.1 (w_p σ) := by
            unfold AdditiveA.complexAction; rw [hexp_w, hlogdiv]
          have hX_eq : passageSlowProfiles S q Q (w_p σ) y.2.1 =
              logSlowProfiles_local S q Q (Complex.log (w_p σ)) y.2.1 := rfl
          have hE_eq : passageLeftProfiles S q y.1 (w_p σ) (lam • y.2.2.1) =
              logLeftProfiles_local S q y.1 (Complex.log (w_p σ)) (lam • y.2.2.1) := by
            ext j; simp [passageLeftProfiles, logLeftProfiles_local, hact_eq]
          have hH_eq : passageRightProfiles S q Q y.1 (w_p σ) (lam • y.2.2.2.1) =
              logRightProfiles_local S q Q y.1 (Complex.log (w_p σ)) (lam • y.2.2.2.1) := by
            ext j; simp [passageRightProfiles, logRightProfiles_local, hact_eq]
          have hfast_sum := hlogFast_bd lam (Complex.log (w_p σ)) (hlog_mem σ hσ1)
          have hfast_prof := hfast_sum.trans hlam_prof
          have hz1_le : ‖H_iter k (Complex.log (w_p σ)) - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 2 :=
            (by simpa [Ω, Metric.mem_ball, dist_eq_norm] using hk_mem _ (hlog_mem σ hσ1) : _ < _).le
          have hz2_le : ‖z_p σ - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 2 :=
            (by simpa [Ω, Metric.mem_ball, dist_eq_norm] using hzp_Ω σ hσ1 : _ < _).le
          have hlip := passage_field_state_lipschitz_local S
            (X := passageSlowProfiles S q Q (w_p σ) y.2.1)
            (E := passageLeftProfiles S q y.1 (w_p σ) (lam • y.2.2.1))
            (H := passageRightProfiles S q Q y.1 (w_p σ) (lam • y.2.2.2.1))
            (by rw [hX_eq]; exact hlogSlow_bd _ (hlog_mem σ hσ1))
            (by
              rw [hE_eq]
              have hnn := norm_nonneg (logRightProfiles_local S q Q y.1 (Complex.log (w_p σ)) (lam • y.2.2.2.1))
              linarith only [hfast_prof, hnn])
            (by
              rw [hH_eq]
              have hnn := norm_nonneg (logLeftProfiles_local S q y.1 (Complex.log (w_p σ)) (lam • y.2.2.1))
              linarith only [hfast_prof, hnn])
            hη_S hz1_le hz2_le
          dsimp [d_fn']
          rw [norm_mul]
          calc ‖w_p' σ‖ * ‖passageEquation S q Q y_lam (w_p σ) (H_iter k (Complex.log (w_p σ))) -
                  passageEquation S q Q y_lam (w_p σ) (z_p σ)‖
              ≤ (36 * (1 + ‖Q‖)) *
                  (32 * S.field.bound / (S.profileRadius * S.stateRadius) *
                    (‖lam‖ * K_fast) * ‖H_iter k (Complex.log (w_p σ)) - z_p σ‖) := by
                refine mul_le_mul hw_sp (hlip.trans ?_) (norm_nonneg _) (by positivity)
                rw [hE_eq, hH_eq]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hfast_sum
                    (by positivity [S.field.bound_positive, S.profileRadius_positive, S.stateRadius_positive]))
                  (norm_nonneg _)
            _ = (‖lam‖ * C_lip_R) * ‖H_iter k (Complex.log (w_p σ)) - z_p σ‖ := by
                dsimp [C_lip_R]; ring
            _ ≤ (1 / 2) * (S.stateRadius * (1 / 2 : ℝ) ^ k) :=
                mul_le_mul hlam_lip (ih σ hσ1) (norm_nonneg _) (by norm_num)
        have hsub : Icc (0 : ℝ) τ ⊆ Icc (0 : ℝ) 1 := fun σ hσ => ⟨hσ.1, hσ.2.trans hτ.2⟩
        have h1 : ‖d_fn τ‖ ≤ ∫ σ in (0 : ℝ)..τ, ‖d_fn' σ‖ := by
          rw [← hint]; exact intervalIntegral.norm_integral_le_integral_norm hτ.1
        have hd'_norm_int : IntervalIntegrable (fun σ => ‖d_fn' σ‖) MeasureTheory.volume 0 τ :=
          (continuous_norm.comp_continuousOn (hd'_cont.mono hsub)).intervalIntegrable_of_Icc hτ.1
        have h2 := intervalIntegral.integral_mono_on hτ.1
          hd'_norm_int intervalIntegrable_const hpt_lip
        rw [intervalIntegral.integral_const] at h2
        simp only [sub_zero, smul_eq_mul] at h2
        have hτ_le1 : τ ≤ 1 := hτ.2
        have hconst_nn : 0 ≤ (1 / 2) * (S.stateRadius * (1 / 2 : ℝ) ^ k) := by
          positivity [S.stateRadius_positive]
        calc ‖d_fn τ‖ ≤ τ * ((1 / 2) * (S.stateRadius * (1 / 2 : ℝ) ^ k)) := h1.trans h2
          _ ≤ 1 * ((1 / 2) * (S.stateRadius * (1 / 2 : ℝ) ^ k)) :=
              mul_le_mul_of_nonneg_right hτ_le1 hconst_nn
          _ = S.stateRadius * (1 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring
    -- Apply hpath_contract to Pc.trajectory (q, Q, y_lam) (margin Pc.margin) and z_vol lam (margin M)
    have hdom_lam := hPc_dom lam hlam_U
    have hbd_0 : ∀ k : ℕ,
        ‖H_iter k (Complex.log (Hilbert16.AdditiveA.inverseAction (q, y.1, Q))) -
          Pc.output q Q y_lam‖ ≤ S.stateRadius * (1 / 2 : ℝ) ^ k := by
      intro k
      have hc0 := hpath_contract (additiveBPassagePath Pc.margin q y.1 Q)
        (additiveBPassagePathDeriv Pc.margin q y.1 Q) (Pc.trajectory (q, Q, y_lam))
        hw0_start hw0_cont hw0'_cont
        (fun τ hτ => ⟨(hw0_reg τ hτ).2.1, (hw0_reg τ hτ).2.2.2.1, (hw0_reg τ hτ).2.2.2.2.1,
          (hw0_reg τ hτ).2.2.2.2.2.1, (hw0_reg τ hτ).2.2.2.2.2.2, (hw0_logdiv τ hτ).2⟩)
        (Pc.trajectory_start (q, Q, y_lam) hdom_lam)
        (fun τ hτ => by
          simpa [Ω, Metric.mem_ball, dist_eq_norm] using Pc.trajectory_room (q, Q, y_lam) hdom_lam τ hτ)
        (fun τ hτ => Pc.trajectory_equation (q, Q, y_lam) hdom_lam τ hτ)
        k 1 ⟨zero_le_one, le_rfl⟩
      rwa [hw0_end, Pc.trajectory_end (q, Q, y_lam) hdom_lam] at hc0
    have hbd_1 : ∀ k : ℕ,
        ‖H_iter k (Complex.log (Hilbert16.AdditiveA.inverseAction (q, y.1, Q))) -
          z_vol lam 1‖ ≤ S.stateRadius * (1 / 2 : ℝ) ^ k := by
      intro k
      obtain ⟨hz0, hz_bd, hz_d⟩ := hz_vol_ode lam hlam_U
      have hc1 := hpath_contract w_M w_M' (z_vol lam)
        hw1_start hw1_cont hw1'_cont
        (fun τ hτ => ⟨(hw1_reg τ hτ).2.1, (hw1_reg τ hτ).2.2.2.1, (hw1_reg τ hτ).2.2.2.2.1,
          (hw1_reg τ hτ).2.2.2.2.2.1, (hw1_reg τ hτ).2.2.2.2.2.2, (hw1_logdiv τ hτ).2⟩)
        hz0
        (fun τ hτ => by
          rw [Metric.mem_ball, dist_eq_norm]
          linarith [hz_bd τ hτ, S.stateRadius_positive])
        hz_d k 1 ⟨zero_le_one, le_rfl⟩
      dsimp only [w_M] at hc1
      rwa [hw1_end] at hc1
    -- Conclude Pc.output q Q y_lam = z_vol lam 1 by letting k → ∞
    have hdiff_le : ∀ k : ℕ,
        ‖Pc.output q Q y_lam - z_vol lam 1‖ ≤ (2 * S.stateRadius) * (1 / 2 : ℝ) ^ k := by
      intro k
      let mid := H_iter k (Complex.log (Hilbert16.AdditiveA.inverseAction (q, y.1, Q)))
      have htri : ‖Pc.output q Q y_lam - z_vol lam 1‖ ≤
          ‖mid - Pc.output q Q y_lam‖ + ‖mid - z_vol lam 1‖ := by
        have h := norm_add_le (Pc.output q Q y_lam - mid) (mid - z_vol lam 1)
        rw [sub_add_sub_cancel, norm_sub_rev (Pc.output q Q y_lam) mid] at h
        exact h
      calc ‖Pc.output q Q y_lam - z_vol lam 1‖
          ≤ S.stateRadius * (1 / 2 : ℝ) ^ k + S.stateRadius * (1 / 2 : ℝ) ^ k :=
            htri.trans (add_le_add (hbd_0 k) (hbd_1 k))
        _ = (2 * S.stateRadius) * (1 / 2 : ℝ) ^ k := by ring
    have htend : Filter.Tendsto (fun k : ℕ => (2 * S.stateRadius) * (1 / 2 : ℝ) ^ k)
        Filter.atTop (nhds 0) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)
      simpa using hp.const_mul (2 * S.stateRadius)
    have hle_zero : ‖Pc.output q Q y_lam - z_vol lam 1‖ ≤ 0 :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hdiff_le)
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle_zero)
  -- Identity theorem on preconnected open ball U_lam = ball 0 (8 / 7)
  have hF0_an : AnalyticOnNhd ℂ (fun lam => Pc.output q Q (scaleFastPoint_local S y lam)) U_lam := by
    intro lam hlam
    have hmap : AnalyticAt ℂ (fun z : ℂ => (q, Q, scaleFastPoint_local S y z)) lam := by
      unfold scaleFastPoint_local
      exact analyticAt_const.prod (analyticAt_const.prod (analyticAt_const.prod
        (analyticAt_const.prod ((passage_analyticAt_scaleVector_local y.2.2.1 lam).prod
          ((passage_analyticAt_scaleVector_local y.2.2.2.1 lam).prod
            (analyticAt_const.prod analyticAt_const))))))
    exact (Pc.analytic (q, Q, scaleFastPoint_local S y lam) (hPc_dom lam hlam)).comp_of_eq hmap rfl
  have hF1_an : AnalyticOnNhd ℂ (fun lam => z_vol lam 1) U_lam :=
    hz_vol_an 1 ⟨zero_le_one, le_rfl⟩
  have hev : (fun lam => Pc.output q Q (scaleFastPoint_local S y lam)) =ᶠ[nhds (0 : ℂ)]
      (fun lam => z_vol lam 1) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr_tiny_pos) htiny_eq
  have h0_U : (0 : ℂ) ∈ U_lam := Metric.mem_ball_self (by norm_num)
  have h1_U : (1 : ℂ) ∈ U_lam := by
    rw [Metric.mem_ball, dist_zero_right, norm_one]; norm_num
  have heq_1 := hF0_an.eqOn_of_preconnected_of_eventuallyEq hF1_an
    (convex_ball (0 : ℂ) (8 / 7)).isPreconnected h0_U hev h1_U
  have hy_one : scaleFastPoint_local S y 1 = y := by
    rcases y with ⟨δ, χ, e, d, z_in, η⟩
    simp [scaleFastPoint_local]
  dsimp only at heq_1
  rw [hy_one] at heq_1
  obtain ⟨hz0, hz_bd, hz_d⟩ := hz_vol_ode 1 h1_U
  refine ⟨z_vol 1, hz0, heq_1.symm, hz_bd, fun τ hτ => ?_⟩
  have hd := hz_d τ hτ
  dsimp [G_vol] at hd
  rwa [hy_one] at hd

private def zeroBoundedAnalyticField_local (a : ℕ) : BoundedAnalyticField a where
  domain := Set.univ
  domain_open := isOpen_univ
  value := fun _ => 0
  analytic := analyticOnNhd_const
  bound := 1
  bound_positive := one_pos
  bounded := fun _ _ => by simp
  real_values := fun _ _ => by simp

private def dummyRegularBaseFlow_local : RegularBaseFlow 0 where
  stateCenter := 0
  stateRadius := 1
  stateRadius_positive := one_pos
  parameterCenter := 0
  parameterRadius := 1
  parameterRadius_positive := one_pos
  stateBound := 3
  stateBound_positive := by norm_num
  stateSlack := 1
  stateSlack_positive := one_pos
  field := zeroBoundedAnalyticField_local (1 + 1 + 0)
  field_room := fun _ _ _ _ _ _ => Set.mem_univ _
  flow := fun p => p.2.2
  largerDomain := {p : Space 0 × ℝ × ℝ | |p.2.2| < 1}
  larger_open := isOpen_lt (continuous_abs.comp (continuous_snd.comp continuous_snd)) continuous_const
  flow_analytic := fun p _ =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ (Space 0) (ℝ × ℝ))).analyticAt p
  room := fun _ z _ _ hz _ => by simpa [sub_zero] using hz
  trajectory_room := fun _ z _ hp => by
    change |z - 0| + 1 < 3
    rw [sub_zero]
    have hlt : |z| < 1 := hp
    linarith
  initial := fun _ _ _ => rfl
  solution := fun _ z t _ => by
    simpa [BoundedAnalyticField.realValue, zeroBoundedAnalyticField_local] using hasDerivAt_const t z
  regular := fun _ z _ _ => by
    change deriv (fun v : ℝ => v) z ≠ 0
    rw [deriv_id'']
    exact one_ne_zero

private def dummyLayerSpec_local (S : AdditiveBSpec) : LayerSpec where
  left := S.left
  right := S.right
  ordinaryDimension := 0
  base := dummyRegularBaseFlow_local
  field := zeroBoundedAnalyticField_local (1 + S.left.count + S.right.count + 1 + 0)
  profileRadius := 1
  profileRadius_positive := one_pos
  zero_layers := fun _ _ _ => rfl
  larger_room := fun _ _ _ _ _ _ _ _ _ _ => Set.mem_univ _

private abbrev fastLeftPart_local (S : AdditiveBSpec)
    (Z : ComplexSpace (S.left.count + S.right.count)) : ComplexSpace S.left.count :=
  fun i => Z (Fin.castAdd S.right.count i)

private abbrev fastRightPart_local (S : AdditiveBSpec)
    (Z : ComplexSpace (S.left.count + S.right.count)) : ComplexSpace S.right.count :=
  fun j => Z (Fin.natAdd S.left.count j)

private abbrev fastLeftIndex_local (S : AdditiveBSpec)
    (μ : AdditiveFastIndex S) : Fin S.left.count → ℕ :=
  fun i => μ (Fin.castAdd S.right.count i)

private abbrev fastRightIndex_local (S : AdditiveBSpec)
    (μ : AdditiveFastIndex S) : Fin S.right.count → ℕ :=
  fun j => μ (Fin.natAdd S.left.count j)

private lemma norm_fastParts_le_local (S : AdditiveBSpec)
    (Z : ComplexSpace (S.left.count + S.right.count)) :
    ‖fastLeftPart_local S Z‖ ≤ ‖Z‖ ∧ ‖fastRightPart_local S Z‖ ≤ ‖Z‖ :=
  ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg Z)).mpr fun _ => norm_le_pi_norm Z _,
    (pi_norm_le_iff_of_nonneg (norm_nonneg Z)).mpr fun _ => norm_le_pi_norm Z _⟩

private lemma finAppend_fastParts_local (S : AdditiveBSpec)
    (Z : ComplexSpace (S.left.count + S.right.count)) :
    Fin.append (fastLeftPart_local S Z) (fastRightPart_local S Z) = Z := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [Fin.append_left, Fin.append_right]

private lemma finAppend_fastIndices_local (S : AdditiveBSpec) (μ : AdditiveFastIndex S) :
    Fin.append (fastLeftIndex_local S μ) (fastRightIndex_local S μ) = μ := by
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [Fin.append_left, Fin.append_right]

private lemma fastMonomial_parts_mul_local (S : AdditiveBSpec)
    (Z : ComplexSpace (S.left.count + S.right.count))
    (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ) :
    fastMonomial (fastLeftPart_local S Z) m * fastMonomial (fastRightPart_local S Z) n =
      fastMonomial Z (Fin.append m n) := by
  unfold fastMonomial fastLeftPart_local fastRightPart_local
  rw [Fin.prod_univ_add]
  simp [Fin.append_left, Fin.append_right]

private lemma chargeRetained_dummyLayerSpec_iff_local (S : AdditiveBSpec) (K : ℕ)
    (μ : AdditiveFastIndex S) :
    Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K μ ↔
      fastLeftIndex_local S μ ∈ boundedLeftIndices S K ∨
        fastRightIndex_local S μ ∈ boundedRightIndices S K := by
  rw [mem_boundedLeftIndices_iff, mem_boundedRightIndices_iff]
  rfl

private theorem sphere_mem_center_add_real_local {c : ℂ} {r : ℝ} (hr : 0 ≤ r) :
    c + (r : ℂ) ∈ Metric.sphere c r := by
  rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr]

private theorem complex_taylor_remainder_bound_local {c : ℂ} {r M : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball c r))
    (hM : ∀ z ∈ Metric.sphere c r, ‖f z‖ ≤ M)
    (K : ℕ) {w : ℂ} (hw : ‖w‖ ≤ r / 2) :
    ‖f (c + w) - ∑ i ∈ Finset.range (K + 1),
        iteratedDeriv i f c * w ^ i / (i.factorial : ℂ)‖ ≤
      (2 * M / r ^ (K + 1)) * ‖w‖ ^ (K + 1) := by
  have hmem_sph : c + (r : ℂ) ∈ Metric.sphere c r := sphere_mem_center_add_real_local hr.le
  have hM0 : 0 ≤ M := (norm_nonneg (f (c + (r : ℂ)))).trans (hM _ hmem_sph)
  have hw_nonneg : 0 ≤ ‖w‖ := norm_nonneg w
  have hw_lt : ‖w‖ < r := lt_of_le_of_lt hw (by linarith)
  have hmem_ball : c + w ∈ Metric.ball c r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hw_lt
  have h_taylor := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn hmem_ball
  let a : ℕ → ℂ := fun n => (n.factorial : ℂ)⁻¹ * (w ^ n * iteratedDeriv n f c)
  have h_taylor' : HasSum a (f (c + w)) := by
    simpa only [add_sub_cancel_left, smul_eq_mul] using h_taylor
  have ha_eq (n : ℕ) : a n = iteratedDeriv n f c * w ^ n / (n.factorial : ℂ) := by
    dsimp [a]
    ring
  have h_sum_split :
      HasSum (fun n ↦ a (n + (K + 1))) (f (c + w) - ∑ i ∈ Finset.range (K + 1), a i) := by
    rw [hasSum_nat_add_iff (K + 1)]
    have hcancel :
        f (c + w) - ∑ i ∈ Finset.range (K + 1), a i + ∑ i ∈ Finset.range (K + 1), a i = f (c + w) :=
      sub_add_cancel _ _
    rwa [hcancel]
  have h_eq_tsum : f (c + w) - ∑ i ∈ Finset.range (K + 1), a i = ∑' n, a (n + (K + 1)) :=
    h_sum_split.tsum_eq.symm
  have h_sum_eq : (∑ i ∈ Finset.range (K + 1), a i) =
      ∑ i ∈ Finset.range (K + 1), iteratedDeriv i f c * w ^ i / (i.factorial : ℂ) :=
    Finset.sum_congr rfl (fun i _ => ha_eq i)
  let b : ℕ → ℝ := fun n ↦ (M / r ^ (K + 1)) * ‖w‖ ^ (K + 1) * (1 / 2 : ℝ) ^ n
  have hb_sum : HasSum b ((2 * M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) := by
    have hgeom := hasSum_geometric_two.mul_left ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1))
    have hrew : ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * 2 =
        (2 * M / r ^ (K + 1)) * ‖w‖ ^ (K + 1) := by ring
    exact hrew ▸ hgeom
  have ha_le (n : ℕ) : ‖a (n + (K + 1))‖ ≤ b n := by
    set m := n + (K + 1)
    have hm_fact : (m.factorial : ℝ) ≠ 0 := by positivity
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr hf hM
    have hnorm_a : ‖a m‖ = (m.factorial : ℝ)⁻¹ * ‖w‖ ^ m * ‖iteratedDeriv m f c‖ := by
      dsimp [a]
      rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
      ring
    have hbound_m : ‖a m‖ ≤ (M / r ^ m) * ‖w‖ ^ m := by
      rw [hnorm_a]
      have h1 : (m.factorial : ℝ)⁻¹ * ‖w‖ ^ m * ‖iteratedDeriv m f c‖ ≤
          (m.factorial : ℝ)⁻¹ * ‖w‖ ^ m * ((m.factorial : ℝ) * M / r ^ m) := by
        gcongr
      have h2 : (m.factorial : ℝ)⁻¹ * ‖w‖ ^ m * ((m.factorial : ℝ) * M / r ^ m) =
          (M / r ^ m) * ‖w‖ ^ m := by
        field_simp
      exact h1.trans_eq h2
    have hr_pow : r ^ m = r ^ (K + 1) * r ^ n := by
      dsimp [m]; rw [add_comm, pow_add]
    have hw_pow : ‖w‖ ^ m = ‖w‖ ^ (K + 1) * ‖w‖ ^ n := by
      dsimp [m]; rw [add_comm, pow_add]
    have hdecomp : (M / r ^ m) * ‖w‖ ^ m =
        ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * (‖w‖ / r) ^ n := by
      rw [hr_pow, hw_pow]
      have h1 : M / (r ^ (K + 1) * r ^ n) = (M / r ^ (K + 1)) * (1 / r ^ n) := by ring
      rw [h1]
      calc (M / r ^ (K + 1)) * (1 / r ^ n) * (‖w‖ ^ (K + 1) * ‖w‖ ^ n)
        _ = ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * (‖w‖ ^ n / r ^ n) := by ring
        _ = ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * (‖w‖ / r) ^ n := by rw [div_pow]
    have hratio : ‖w‖ / r ≤ 1 / 2 := by
      have h1 : ‖w‖ / r ≤ (r / 2) / r := div_le_div_of_nonneg_right hw hr.le
      have h2 : (r / 2) / r = 1 / 2 := by field_simp
      linarith
    have hratio_nonneg : 0 ≤ ‖w‖ / r := div_nonneg hw_nonneg hr.le
    have hpow_le : (‖w‖ / r) ^ n ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ hratio_nonneg hratio n
    have hcoeff_nonneg : 0 ≤ (M / r ^ (K + 1)) * ‖w‖ ^ (K + 1) := by positivity
    have hfinal : ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * (‖w‖ / r) ^ n ≤
        ((M / r ^ (K + 1)) * ‖w‖ ^ (K + 1)) * (1 / 2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_left hpow_le hcoeff_nonneg
    rw [hdecomp] at hbound_m
    exact hbound_m.trans hfinal
  have h_norm := tsum_of_norm_bounded hb_sum ha_le
  have h_eq :
      f (c + w) - ∑ i ∈ Finset.range (K + 1), iteratedDeriv i f c * w ^ i / (i.factorial : ℂ) =
      ∑' n, a (n + (K + 1)) := by
    rw [← h_sum_eq, h_eq_tsum]
  rw [h_eq]
  exact h_norm

private def sliceJointDeriv_local {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (F : ℂ × W → ℂ) : ℕ → (ℂ × W → ℂ)
  | 0 => F
  | k + 1 => fun z => fderiv ℂ (sliceJointDeriv_local F k) z (1, 0)

private theorem sliceJointDeriv_analytic_local {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] {F : ℂ × W → ℂ} {O : Set (ℂ × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) :
    ∀ k : ℕ, AnalyticOnNhd ℂ (sliceJointDeriv_local F k) O := by
  intro k
  induction k with
  | zero => exact hF
  | succ k ih =>
      exact (ContinuousLinearMap.apply ℂ ℂ ((1 : ℂ), (0 : W))).comp_analyticOnNhd
        (ih.fderiv_of_isOpen hO)

private theorem sliceJointDeriv_eq_local {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    [CompleteSpace W] {F : ℂ × W → ℂ} {O : Set (ℂ × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) :
    ∀ (k : ℕ) (l : ℂ) (w : W), (l, w) ∈ O →
      iteratedDeriv k (fun ζ => F (ζ, w)) l = sliceJointDeriv_local F k (l, w) := by
  intro k
  induction k with
  | zero => intro _ _ _; rfl
  | succ k ih =>
      intro l w hlw
      rw [iteratedDeriv_succ]
      let V : Set ℂ := {ζ | (ζ, w) ∈ O}
      have hV : IsOpen V := hO.preimage (continuous_id.prodMk continuous_const)
      have hlV : l ∈ V := hlw
      have heq : (iteratedDeriv k (fun ζ => F (ζ, w))) =ᶠ[nhds l]
          (fun ζ => sliceJointDeriv_local F k (ζ, w)) := by
        filter_upwards [hV.mem_nhds hlV] with ζ hζ
        exact ih ζ w hζ
      rw [heq.deriv_eq]
      have hJointDiff : DifferentiableAt ℂ (sliceJointDeriv_local F k) (l, w) :=
        (sliceJointDeriv_analytic_local hO hF k (l, w) hlw).differentiableAt
      have hmap : HasDerivAt (fun ζ : ℂ => (ζ, w)) ((1 : ℂ), (0 : W)) l :=
        HasDerivAt.prodMk (hasDerivAt_id l) (hasDerivAt_const l w)
      exact (HasFDerivAt.comp_hasDerivAt l hJointDiff.hasFDerivAt hmap).deriv

private theorem slice_iteratedDeriv_analytic_local {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℂ W] [CompleteSpace W] {F : ℂ × W → ℂ} {O : Set (ℂ × W)}
    (hO : IsOpen O) (hF : AnalyticOnNhd ℂ F O) (k : ℕ) :
    AnalyticOnNhd ℂ (fun w => iteratedDeriv k (fun ζ => F (ζ, w)) 0) {w | (0, w) ∈ O} := by
  let A : Set W := {w | (0, w) ∈ O}
  have hA : IsOpen A := hO.preimage (continuous_const.prodMk continuous_id)
  have hJoint : AnalyticOnNhd ℂ (sliceJointDeriv_local F k) O :=
    sliceJointDeriv_analytic_local hO hF k
  have hpair : AnalyticOnNhd ℂ (fun w : W => ((0 : ℂ), w)) A := fun _ _ =>
    analyticAt_const.prod analyticAt_id
  have hcomp : AnalyticOnNhd ℂ (fun w : W => sliceJointDeriv_local F k (0, w)) A :=
    hJoint.comp hpair (fun _ hw => hw)
  have hEq : A.EqOn (fun w => sliceJointDeriv_local F k (0, w))
      (fun w => iteratedDeriv k (fun ζ => F (ζ, w)) 0) :=
    fun w hw => (sliceJointDeriv_eq_local hO hF k 0 w hw).symm
  exact AnalyticOnNhd.congr hA hcomp hEq

private def snocSubst_local {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) :
    Fin (n + 1) → MvPolynomial (Fin n) ℂ :=
  fun i => if h : i.val < n then MvPolynomial.X ⟨i.val, h⟩ else Q

private lemma eval_snoc_snocSubst_local {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ)
    (Q : MvPolynomial (Fin n) ℂ) (z : ComplexSpace n) :
    MvPolynomial.eval
        (Fin.snoc (α := fun _ : Fin (n + 1) => ℂ) z (MvPolynomial.eval z Q)) P =
      MvPolynomial.eval z (MvPolynomial.eval₂Hom MvPolynomial.C (snocSubst_local Q) P) := by
  classical
  let Y : ComplexSpace (n + 1) :=
    Fin.snoc (α := fun _ : Fin (n + 1) => ℂ) z (MvPolynomial.eval z Q)
  have hmap : MvPolynomial.eval Y =
      (MvPolynomial.eval z).comp (MvPolynomial.eval₂Hom MvPolynomial.C (snocSubst_local Q)) := by
    apply MvPolynomial.ringHom_ext'
    · ext c; simp
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Y, snocSubst_local]
      · simp [Y, snocSubst_local]
  exact congrArg (fun f : MvPolynomial (Fin (n + 1)) ℂ →+* ℂ => f P) hmap

private lemma analyticAt_complexCoord_local {m : ℕ} (i : Fin m) (z : ComplexSpace m) :
    AnalyticAt ℂ (fun x : ComplexSpace m => x i) z :=
  (ContinuousLinearMap.proj i : ComplexSpace m →L[ℂ] ℂ).analyticAt z

private lemma analyticAt_fastLeftPart_local (S : AdditiveBSpec) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ComplexSpace (S.left.count + S.right.count)} {x : E}
    (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun p => fastLeftPart_local S (f p)) x :=
  analyticAt_pi_iff.mpr fun i =>
    (analyticAt_complexCoord_local (Fin.castAdd S.right.count i) (f x)).comp_of_eq hf rfl

private lemma analyticAt_fastRightPart_local (S : AdditiveBSpec) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ComplexSpace (S.left.count + S.right.count)} {x : E}
    (hf : AnalyticAt ℂ f x) :
    AnalyticAt ℂ (fun p => fastRightPart_local S (f p)) x :=
  analyticAt_pi_iff.mpr fun j =>
    (analyticAt_complexCoord_local (Fin.natAdd S.left.count j) (f x)).comp_of_eq hf rfl

private lemma analyticOnNhd_truncatedTransform_parts_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R) :
    AnalyticOnNhd ℂ
      (fun Z : ComplexSpace (S.left.count + S.right.count) =>
        truncatedTransform T K upper q R x (fastLeftPart_local S Z) (fastRightPart_local S Z))
      (Metric.ball 0 T.fastRadius) := by
  intro Z hZ
  have hZ_lt : ‖Z‖ < T.fastRadius := mem_ball_zero_iff.mp hZ
  obtain ⟨hEL, hHR⟩ := norm_fastParts_le_local S Z
  let g : ComplexSpace (S.left.count + S.right.count) →
      AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count :=
    fun W => (x, fastLeftPart_local S W, fastRightPart_local S W)
  have hg : AnalyticAt ℂ g Z :=
    analyticAt_const.prod
      ((analyticAt_fastLeftPart_local S analyticAt_id).prod
        (analyticAt_fastRightPart_local S analyticAt_id))
  have htr := truncatedTransform_analytic T K upper hq hR (g Z)
    ⟨hx, lt_of_le_of_lt hEL hZ_lt, lt_of_le_of_lt hHR hZ_lt⟩
  exact htr.comp hg

private lemma analyticOnNhd_truncatedDrift_parts_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R) :
    AnalyticOnNhd ℂ
      (fun Z : ComplexSpace (S.left.count + S.right.count) =>
        truncatedDrift T K upper q R x (fastLeftPart_local S Z) (fastRightPart_local S Z))
      (Metric.ball 0 T.fastRadius) := by
  intro Z hZ
  have hZ_lt : ‖Z‖ < T.fastRadius := mem_ball_zero_iff.mp hZ
  obtain ⟨hEL, hHR⟩ := norm_fastParts_le_local S Z
  let g : ComplexSpace (S.left.count + S.right.count) →
      AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count :=
    fun W => (x, fastLeftPart_local S W, fastRightPart_local S W)
  have hg : AnalyticAt ℂ g Z :=
    analyticAt_const.prod
      ((analyticAt_fastLeftPart_local S analyticAt_id).prod
        (analyticAt_fastRightPart_local S analyticAt_id))
  have hdr := truncatedDrift_analytic T K upper hq hR (g Z)
    ⟨hx, lt_of_le_of_lt hEL hZ_lt, lt_of_le_of_lt hHR hZ_lt⟩
  exact hdr.comp hg

private lemma analyticAt_eval_mvPoly_local {m : ℕ} (P : MvPolynomial (Fin m) ℂ)
    (z : ComplexSpace m) :
    AnalyticAt ℂ (fun x : ComplexSpace m => MvPolynomial.eval x P) z := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c =>
      simp only [MvPolynomial.eval_C]
      exact analyticAt_const
  | add p q hp hq =>
      simp only [MvPolynomial.eval_add]
      exact hp.add hq
  | mul_X p i hp =>
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
      exact hp.mul (analyticAt_complexCoord_local i z)

private theorem multiTaylorCoefficient_comp_snoc_local {n : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    {F : ComplexSpace (n + 1) → ℂ} {φ : ComplexSpace n → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 ρ))
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 ρ)) (hφ0 : φ 0 = 0) (N : ℕ)
    (α : Fin n → ℕ) (hα : ∑ i, α i ≤ N) :
    Hilbert16.OneRateLayers.multiTaylorCoefficient
        (fun z : ComplexSpace n => F (Fin.snoc (α := fun _ => ℂ) z (φ z))) α =
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (snocSubst_local (finiteFastPolynomial N
          (Hilbert16.OneRateLayers.multiTaylorCoefficient φ)))
        (finiteFastPolynomial N (Hilbert16.OneRateLayers.multiTaylorCoefficient F))).coeff
        (Finsupp.equivFunOnFinite.symm α) := by
  classical
  let E_n := ComplexSpace n
  let E_n1 := ComplexSpace (n + 1)
  let P := finiteFastPolynomial N (Hilbert16.OneRateLayers.multiTaylorCoefficient F)
  let Q := finiteFastPolynomial N (Hilbert16.OneRateLayers.multiTaylorCoefficient φ)
  let Y : E_n → E_n1 := fun z => Fin.snoc (α := fun _ : Fin (n + 1) => ℂ) z (φ z)
  let Y' : E_n → E_n1 := fun z => Fin.snoc (α := fun _ : Fin (n + 1) => ℂ) z (MvPolynomial.eval z Q)
  let H : E_n1 → ℂ := fun z => MvPolynomial.eval z P
  let W := MvPolynomial.eval₂Hom MvPolynomial.C (snocSubst_local Q) P
  let R_rem : E_n → ℂ := fun z => F (Y z) - MvPolynomial.eval z W
  have hφ0coeff :
      Hilbert16.OneRateLayers.multiTaylorCoefficient φ (0 : Fin n → ℕ) = φ 0 :=
    Hilbert16.OneRateLayers.multiTaylorCoefficient_zero_index φ
  have hQ0 : MvPolynomial.eval (0 : E_n) Q = 0 := by
    rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
    dsimp only [Q]
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
    have h0deg : (∑ i : Fin n, (0 : Fin n →₀ ℕ) i) ≤ N := by simp
    simp only [h0deg, ↓reduceIte]
    change Hilbert16.OneRateLayers.multiTaylorCoefficient φ (0 : Fin n → ℕ) = 0
    rw [hφ0coeff, hφ0]
  have hY0 : Y 0 = 0 := by
    funext i
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · simp only [Y, Fin.snoc_last]; exact hφ0
    · simp only [Y, Fin.snoc_castSucc]; rfl
  have hYanalytic0 : AnalyticAt ℂ Y (0 : E_n) := by
    apply AnalyticAt.pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Y] using hφ 0 (Metric.mem_ball_self hρ)
    · simpa [Y] using analyticAt_complexCoord_local j (0 : E_n)
  have hYtendsto : Filter.Tendsto Y (nhds (0 : E_n)) (nhds (0 : E_n1)) := by
    have hcont : ContinuousAt Y (0 : E_n) := hYanalytic0.continuousAt
    change Filter.Tendsto Y (nhds (0 : E_n)) (nhds (Y 0)) at hcont
    rwa [hY0] at hcont
  have hYbigO : (fun z : E_n => Y z) =O[nhds (0 : E_n)] fun z => z := by
    simpa [hY0] using hYanalytic0.differentiableAt.isBigO_sub
  have hYnorm : (fun z : E_n => ‖Y z‖) =O[nhds (0 : E_n)] fun z => ‖z‖ := hYbigO.norm_norm
  have hQanalytic : AnalyticOnNhd ℂ (fun z : E_n => MvPolynomial.eval z Q) Set.univ :=
    fun z _ => analyticAt_eval_mvPoly_local Q z
  have hY'0 : Y' 0 = 0 := by
    funext i
    refine Fin.lastCases ?_ (fun _ => ?_) i
    · simp only [Y', Fin.snoc_last]; exact hQ0
    · simp only [Y', Fin.snoc_castSucc]; rfl
  have hY'analytic0 : AnalyticAt ℂ Y' (0 : E_n) := by
    apply AnalyticAt.pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Y'] using hQanalytic 0 (Set.mem_univ _)
    · simpa [Y'] using analyticAt_complexCoord_local j (0 : E_n)
  have hY'tendsto : Filter.Tendsto Y' (nhds (0 : E_n)) (nhds (0 : E_n1)) := by
    have hcont : ContinuousAt Y' (0 : E_n) := hY'analytic0.continuousAt
    change Filter.Tendsto Y' (nhds (0 : E_n)) (nhds (Y' 0)) at hcont
    rwa [hY'0] at hcont
  have hHanalytic : AnalyticOnNhd ℂ H Set.univ :=
    fun z _ => analyticAt_eval_mvPoly_local P z
  obtain ⟨K_lip, V, hV, hLip⟩ := (hHanalytic 0 (Set.mem_univ _)).contDiffAt.exists_lipschitzOnWith
  have hYV : ∀ᶠ z in nhds (0 : E_n), Y z ∈ V := hYtendsto.eventually hV
  have hY'V : ∀ᶠ z in nhds (0 : E_n), Y' z ∈ V := hY'tendsto.eventually hV
  have hLipBound : (fun z : E_n => H (Y z) - H (Y' z)) =O[nhds (0 : E_n)]
      (fun z => ‖Y z - Y' z‖) := by
    apply Asymptotics.IsBigO.of_bound (K_lip : ℝ)
    filter_upwards [hYV, hY'V] with z hz hz'
    have h := hLip.dist_le_mul (Y z) hz (Y' z) hz'
    rw [dist_eq_norm_sub, dist_eq_norm_sub] at h
    simpa using h
  have hYdeltaNorm (z : E_n) : ‖Y z - Y' z‖ = ‖φ z - MvPolynomial.eval z Q‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · change ‖(Fin.snoc (α := fun _ : Fin (n + 1) => ℂ) z (φ z)) (Fin.last n) -
          (Fin.snoc (α := fun _ : Fin (n + 1) => ℂ) z (MvPolynomial.eval z Q)) (Fin.last n)‖ ≤ _
        rw [Fin.snoc_last, Fin.snoc_last]
      · change ‖(Fin.snoc (α := fun _ : Fin (n + 1) => ℂ) z (φ z)) (Fin.castSucc j) -
          (Fin.snoc (α := fun _ : Fin (n + 1) => ℂ) z (MvPolynomial.eval z Q)) (Fin.castSucc j)‖ ≤ _
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        simp
    · have hlast := norm_le_pi_norm (Y z - Y' z) (Fin.last n)
      change ‖(Y z - Y' z) (Fin.last n)‖ ≤ ‖Y z - Y' z‖ at hlast
      have hcoord : (Y z - Y' z) (Fin.last n) = φ z - MvPolynomial.eval z Q := by
        change (Fin.snoc (α := fun _ : Fin (n + 1) => ℂ) z (φ z)) (Fin.last n) -
          (Fin.snoc (α := fun _ : Fin (n + 1) => ℂ) z (MvPolynomial.eval z Q)) (Fin.last n) = _
        rw [Fin.snoc_last, Fin.snoc_last]
      rwa [hcoord] at hlast
  have hdeltaNorm : (fun z : E_n => ‖Y z - Y' z‖) =O[nhds (0 : E_n)]
      (fun z => ‖z‖ ^ (N + 1)) := by
    have heq : (fun z : E_n => ‖Y z - Y' z‖) = fun z => ‖φ z - MvPolynomial.eval z Q‖ :=
      funext hYdeltaNorm
    rw [heq]
    have hremφ : (fun z : E_n => φ z - MvPolynomial.eval z Q) =O[nhds (0 : E_n)]
        (fun z => ‖z‖ ^ (N + 1)) := by
      simpa [Q] using (Hilbert16.OneRateLayers.multiTaylor_remainder_isBigO hρ hφ N)
    exact hremφ.norm_left
  have hPdiff : (fun z : E_n => H (Y z) - H (Y' z)) =O[nhds (0 : E_n)]
      (fun z => ‖z‖ ^ (N + 1)) := hLipBound.trans hdeltaNorm
  have hremF : (fun y : E_n1 => F y - MvPolynomial.eval y P) =O[nhds (0 : E_n1)]
      (fun y => ‖y‖ ^ (N + 1)) := by
    simpa [P] using (Hilbert16.OneRateLayers.multiTaylor_remainder_isBigO hρ hF N)
  have hFcomp : (fun z : E_n => F (Y z) - H (Y z)) =O[nhds (0 : E_n)]
      (fun z => ‖z‖ ^ (N + 1)) := by
    have hcomp : (fun z : E_n => F (Y z) - H (Y z)) =O[nhds (0 : E_n)]
        (fun z => ‖Y z‖ ^ (N + 1)) := hremF.comp_tendsto hYtendsto
    exact hcomp.trans (hYnorm.pow (N + 1))
  have hBigO : R_rem =O[nhds (0 : E_n)] (fun z => ‖z‖ ^ (N + 1)) := by
    have hsub (z : E_n) : H (Y' z) = MvPolynomial.eval z W := by
      simpa [H, W, Y'] using eval_snoc_snocSubst_local P Q z
    have heq : R_rem = fun z : E_n => (F (Y z) - H (Y z)) + (H (Y z) - H (Y' z)) := by
      funext z; simp only [R_rem]; rw [hsub]; ring
    rw [heq]
    exact hFcomp.add hPdiff
  have hYimage : ∀ᶠ z in nhds (0 : E_n), Y z ∈ Metric.ball 0 ρ :=
    hYtendsto.eventually (Metric.ball_mem_nhds _ hρ)
  obtain ⟨rY, hrY, hYball⟩ := Metric.eventually_nhds_iff_ball.mp hYimage
  obtain ⟨C, _, hCwith⟩ := hBigO.exists_pos
  obtain ⟨rB, hrB, hBball⟩ := Metric.eventually_nhds_iff_ball.mp hCwith.bound
  let r : ℝ := min rY (min ρ rB)
  have hr : 0 < r := lt_min hrY (lt_min hρ hrB)
  have hrYle : r ≤ rY := min_le_left _ _
  have hrρle : r ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hrBle : r ≤ rB := (min_le_right _ _).trans (min_le_right _ _)
  have hYmaps : Set.MapsTo Y (Metric.ball 0 r) (Metric.ball 0 ρ) :=
    fun z hz => hYball z (Metric.ball_subset_ball hrYle hz)
  have hYanalytic : AnalyticOnNhd ℂ Y (Metric.ball 0 r) := by
    intro z hz
    apply AnalyticAt.pi
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [Y] using hφ z (Metric.ball_subset_ball hrρle hz)
    · simpa [Y] using analyticAt_complexCoord_local j z
  have hFanalytic : AnalyticOnNhd ℂ (fun z : E_n => F (Y z)) (Metric.ball 0 r) :=
    hF.comp hYanalytic hYmaps
  have hWanalytic : AnalyticOnNhd ℂ (fun z : E_n => MvPolynomial.eval z W) (Metric.ball 0 r) :=
    fun z _ => analyticAt_eval_mvPoly_local W z
  have hRanalytic : AnalyticOnNhd ℂ R_rem (Metric.ball 0 r) := hFanalytic.sub hWanalytic
  let rW : ℝ := r / 2
  have hrW : 0 < rW := by dsimp [rW]; linarith
  have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y : E_n,
      (∀ i, ‖y i‖ ≤ ε ^ ((fun _ : Fin n => 1) i) * rW) →
        y ∈ Metric.ball 0 r ∧ ‖R_rem y‖ ≤ (C * rW ^ (N + 1)) * ε ^ (N + 1) := by
    intro ε hε hε1 y hy
    have hyNorm : ‖y‖ ≤ ε * rW :=
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by simpa using hy i
    have hylt : ‖y‖ < r := calc
      ‖y‖ ≤ ε * rW := hyNorm
      _ ≤ rW := by nlinarith [hε1, hrW]
      _ < r := by dsimp [rW]; linarith
    have hyball : y ∈ Metric.ball 0 r := by simpa [Metric.mem_ball, dist_zero_right] using hylt
    have hlocal : ‖R_rem y‖ ≤ C * ‖y‖ ^ (N + 1) := by
      simpa using hBball y (Metric.ball_subset_ball hrBle hyball)
    refine ⟨hyball, ?_⟩
    calc ‖R_rem y‖ ≤ C * ‖y‖ ^ (N + 1) := hlocal
      _ ≤ C * (ε * rW) ^ (N + 1) := by gcongr
      _ = (C * rW ^ (N + 1)) * ε ^ (N + 1) := by rw [mul_pow]; ring
  have hvanish : Hilbert16.OneRateLayers.multiTaylorCoefficient R_rem α = 0 :=
    Hilbert16.OneRateLayers.multiTaylorCoefficient_eq_zero_of_weighted hRanalytic
      (fun _ : Fin n => 1) N hrW hbound (by simpa using hα)
  have hsubcoeff :=
    Hilbert16.OneRateLayers.multiTaylorCoefficient_sub hr hFanalytic hWanalytic α
  change Hilbert16.OneRateLayers.multiTaylorCoefficient
    (fun z : E_n => F (Y z) - MvPolynomial.eval z W) α = 0 at hvanish
  rw [hsubcoeff, Hilbert16.OneRateLayers.multiTaylorCoefficient_eval W α] at hvanish
  exact sub_eq_zero.mp hvanish

private lemma coeff_pow_congr_of_le_local {n : ℕ} {Q Q' : MvPolynomial (Fin n) ℂ}
    {m : Fin n →₀ ℕ} (hQ : ∀ a ≤ m, Q.coeff a = Q'.coeff a) :
    ∀ (k : ℕ), ∀ a ≤ m, (Q ^ k).coeff a = (Q' ^ k).coeff a
  | 0, _, _ => by simp
  | k + 1, a, ha => by
      rw [pow_succ, pow_succ]
      exact Hilbert16.OneRateLayers.coeff_mul_congr_of_le
        (fun b hb => coeff_pow_congr_of_le_local hQ k b (hb.trans ha))
        (fun b hb => hQ b (hb.trans ha))

private lemma eval₂_snocSubst_congr_of_le_local {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) ℂ) {Q Q' : MvPolynomial (Fin n) ℂ}
    {m : Fin n →₀ ℕ} (hQ : ∀ a ≤ m, Q.coeff a = Q'.coeff a) :
    (MvPolynomial.eval₂Hom MvPolynomial.C (snocSubst_local Q) P).coeff m =
      (MvPolynomial.eval₂Hom MvPolynomial.C (snocSubst_local Q') P).coeff m := by
  classical
  have hmon : ∀ (U : MvPolynomial (Fin n) ℂ) (ν : Fin (n + 1) →₀ ℕ) (c : ℂ),
      (MvPolynomial.eval₂Hom MvPolynomial.C (snocSubst_local U)) (MvPolynomial.monomial ν c) =
        (MvPolynomial.C c * ∏ i : Fin n, MvPolynomial.X i ^ ν (Fin.castSucc i)) *
          U ^ ν (Fin.last n) := by
    intro U ν c
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial,
      Finsupp.prod_fintype ν (fun i e => snocSubst_local U i ^ e) (fun _ => by simp),
      Fin.prod_univ_castSucc]
    simp [snocSubst_local, mul_assoc]
  rw [P.as_sum, map_sum, MvPolynomial.coeff_sum, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [hmon Q ν (P.coeff ν), hmon Q' ν (P.coeff ν)]
  exact Hilbert16.OneRateLayers.coeff_mul_congr_of_le (fun _ _ => rfl)
    (fun a ha => coeff_pow_congr_of_le_local hQ (ν (Fin.last n)) a ha)

private lemma additiveBFieldTaylor_eq_multiTaylorCoefficient_local
    (G : AdditiveLateralGeometry) (S : AdditiveBSpec) (upper : Bool) (q R : ℝ)
    (x : AdditiveBPoint S) :
    additiveBFieldTaylor G S upper q R x =
      Hilbert16.OneRateLayers.multiTaylorCoefficient
        (fun y : ComplexSpace (S.left.count + S.right.count + 1) =>
          additiveBFieldValue G S upper q R x
            (fun i => y (Fin.castAdd 1 i))
            (x.2 + y (Fin.last (S.left.count + S.right.count)))) := by
  funext μ
  unfold additiveBFieldTaylor profileTaylorCoefficient
    Hilbert16.OneRateLayers.multiTaylorCoefficient
  have hfun :
      (fun X : ComplexSpace (S.left.count + S.right.count + 1) =>
        additiveBFieldValue G S upper q R x
          (fun i => Fin.append X (0 : Fin 0 → ℂ) (Fin.castAdd 1 i))
          (x.2 + Fin.append X (0 : Fin 0 → ℂ) (Fin.last (S.left.count + S.right.count)))) =
      (fun X : ComplexSpace (S.left.count + S.right.count + 1) =>
        additiveBFieldValue G S upper q R x
          (fun i => X (Fin.castAdd 1 i))
          (x.2 + X (Fin.last (S.left.count + S.right.count)))) := by
    funext X
    have heta : (0 : Fin 0 → ℂ) = Fin.elim0 := Subsingleton.elim _ _
    simp [heta]
  rw [hfun]

open Classical in
private lemma truncatedTransform_drift_mixed_coefficients_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q R : ℝ}
    (hq : T.geometry.threshold < q) (hR : 4 * q < R) {x : AdditiveBPoint S}
    (hx : x ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q R) :
    truncatedTransform T K upper q R x 0 0 = 0 ∧
    (∀ Z ∈ Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius,
      ‖truncatedTransform T K upper q R x (fastLeftPart_local S Z)
        (fastRightPart_local S Z)‖ ≤ mixedMajorantConst T K) ∧
    (∀ Z ∈ Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius,
      ‖truncatedDrift T K upper q R x (fastLeftPart_local S Z)
        (fastRightPart_local S Z)‖ ≤ driftMajorantConst T K) ∧
    (∀ μ : AdditiveFastIndex S,
      Hilbert16.OneRateLayers.multiTaylorCoefficient
        (fun Z => truncatedTransform T K upper q R x (fastLeftPart_local S Z)
          (fastRightPart_local S Z)) μ =
        if Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K μ then
          T.transformCoefficient upper q R μ x
        else 0) ∧
    (∀ μ : AdditiveFastIndex S,
      Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) 0 μ →
      Hilbert16.OneRateLayers.multiTaylorCoefficient
        (fun Z => mixedTransform T K upper q R x (fastLeftPart_local S Z)
          (fastRightPart_local S Z)) μ = 0) ∧
    (∀ μ : AdditiveFastIndex S,
      Hilbert16.OneRateLayers.multiTaylorCoefficient
        (fun Z => truncatedDrift T K upper q R x (fastLeftPart_local S Z)
          (fastRightPart_local S Z)) μ =
        if Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K μ then
          T.driftCoefficient upper q R μ x
        else 0) := by
  classical
  have hfast_pos : 0 < T.fastRadius := T.fastRadius_positive
  have h0_lt : ‖(0 : ComplexSpace S.left.count)‖ < T.fastRadius := by simpa using hfast_pos
  have h0R_lt : ‖(0 : ComplexSpace S.right.count)‖ < T.fastRadius := by simpa using hfast_pos
  -- 1. Value at 0
  have ht00 : truncatedTransform T K upper q R x 0 0 = 0 := by
    rw [truncatedTransform_eq_pure_add_mixed,
      mixedTransform_zero_left_local T K upper hq hR hx h0R_lt]
    have hpure0 := (truncated_zero_budget T upper q R x 0 0).1
    -- pureLeftTransform _ 0 + pureRightTransform _ 0 = 0
    have hL0 : pureLeftTransform T upper q R x 0 = 0 := by
      have hs := T.right_tail_sum true 0 upper q R x 0 hq hR hx h0_lt
      change HasSum (fun m : Fin S.left.count → ℕ =>
        T.transformCoefficient upper q R (Fin.append m 0) x * fastMonomial 0 m)
        (pureLeftTransform T upper q R x 0) at hs
      have hc : (fun m : Fin S.left.count → ℕ =>
          T.transformCoefficient upper q R (Fin.append m 0) x * fastMonomial 0 m) =
          fun m => if m = 0 then T.transformCoefficient upper q R (Fin.append 0 0) x else 0 := by
        funext m; rw [fastMonomial_zero_local]; split_ifs with hm <;> [subst hm; skip] <;> simp
      rw [hc] at hs
      rw [hs.unique (hasSum_ite_eq 0 _)]
      apply T.transform_balanced
      unfold additiveImbalance
      rw [additiveRightCharge_append, additiveLeftCharge_append,
        (additiveRightSideCharge_eq_zero_iff S 0).mpr rfl,
        (additiveLeftSideCharge_eq_zero_iff S 0).mpr rfl]
      simp
    have hR0 : pureRightTransform T upper q R x 0 = 0 := by
      have hs := T.left_tail_sum true 0 upper q R x 0 hq hR hx h0R_lt
      change HasSum (fun n : Fin S.right.count → ℕ =>
        T.transformCoefficient upper q R (Fin.append 0 n) x * fastMonomial 0 n)
        (pureRightTransform T upper q R x 0) at hs
      have hc : (fun n : Fin S.right.count → ℕ =>
          T.transformCoefficient upper q R (Fin.append 0 n) x * fastMonomial 0 n) =
          fun n => if n = 0 then T.transformCoefficient upper q R (Fin.append 0 0) x else 0 := by
        funext n; rw [fastMonomial_zero_local]; split_ifs with hn <;> [subst hn; skip] <;> simp
      rw [hc] at hs
      rw [hs.unique (hasSum_ite_eq 0 _)]
      apply T.transform_balanced
      unfold additiveImbalance
      rw [additiveRightCharge_append, additiveLeftCharge_append,
        (additiveRightSideCharge_eq_zero_iff S 0).mpr rfl,
        (additiveLeftSideCharge_eq_zero_iff S 0).mpr rfl]
      simp
    simp [hL0, hR0]
  -- 2. Uniform bound on truncatedTransform
  have htrunc_bd : ∀ Z ∈ Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius,
      ‖truncatedTransform T K upper q R x (fastLeftPart_local S Z)
        (fastRightPart_local S Z)‖ ≤ mixedMajorantConst T K := by
    intro Z hZ
    have hZ_lt : ‖Z‖ < T.fastRadius := mem_ball_zero_iff.mp hZ
    obtain ⟨hEL, hHR⟩ := norm_fastParts_le_local S Z
    have hE : ‖fastLeftPart_local S Z‖ < T.fastRadius := lt_of_le_of_lt hEL hZ_lt
    have hH : ‖fastRightPart_local S Z‖ < T.fastRadius := lt_of_le_of_lt hHR hZ_lt
    let E := fastLeftPart_local S Z
    let H := fastRightPart_local S Z
    have hleft_bd : ∀ m : Fin S.left.count → ℕ,
        ‖T.leftTail true m upper q R x H‖ ≤
          ∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n := by
      intro m
      have hs := T.left_tail_sum true m upper q R x H hq hR hx hH
      rw [← hs.tsum_eq]
      have hterm : ∀ n : Fin S.right.count → ℕ,
          ‖T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial H n‖ ≤
            T.fastRadius ^ (∑ i, n i) * T.majorant m n := by
        intro n
        have hmaj : ‖T.transformCoefficient upper q R (Fin.append m n) x‖ ≤ T.majorant m n := by
          linarith [T.majorizes upper q R m n x hq hR hx,
            norm_nonneg (T.driftCoefficient upper q R (Fin.append m n) x)]
        have hmon : ‖fastMonomial H n‖ ≤ T.fastRadius ^ (∑ i, n i) :=
          (fastMonomial_norm_le_local H n).trans (pow_le_pow_left₀ (norm_nonneg H) hH.le _)
        rw [norm_mul, mul_comm (T.fastRadius ^ _)]
        exact mul_le_mul hmaj hmon (norm_nonneg _) (T.majorant_nonnegative m n)
      exact (norm_tsum_le_tsum_norm hs.summable.norm).trans
        (Summable.tsum_le_tsum hterm hs.summable.norm (T.rows_summable m))
    have hright_bd : ∀ n : Fin S.right.count → ℕ,
        ‖T.rightTail true n upper q R x E‖ ≤
          ∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n := by
      intro n
      have hs := T.right_tail_sum true n upper q R x E hq hR hx hE
      rw [← hs.tsum_eq]
      have hterm : ∀ m : Fin S.left.count → ℕ,
          ‖T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m‖ ≤
            T.fastRadius ^ (∑ i, m i) * T.majorant m n := by
        intro m
        have hmaj : ‖T.transformCoefficient upper q R (Fin.append m n) x‖ ≤ T.majorant m n := by
          linarith [T.majorizes upper q R m n x hq hR hx,
            norm_nonneg (T.driftCoefficient upper q R (Fin.append m n) x)]
        have hmon : ‖fastMonomial E m‖ ≤ T.fastRadius ^ (∑ i, m i) :=
          (fastMonomial_norm_le_local E m).trans (pow_le_pow_left₀ (norm_nonneg E) hE.le _)
        rw [norm_mul, mul_comm (T.fastRadius ^ _)]
        exact mul_le_mul hmaj hmon (norm_nonneg _) (T.majorant_nonnegative m n)
      exact (norm_tsum_le_tsum_norm hs.summable.norm).trans
        (Summable.tsum_le_tsum hterm hs.summable.norm (T.columns_summable n))
    unfold truncatedTransform mixedMajorantConst
    have hs1 : ‖∑ m ∈ boundedLeftIndices S K, T.leftTail true m upper q R x H * fastMonomial E m‖ ≤
        ∑ m ∈ boundedLeftIndices S K,
          (∑' n, T.fastRadius ^ (∑ i, n i) * T.majorant m n) * T.fastRadius ^ (∑ i, m i) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hleft_bd m)
        ((fastMonomial_norm_le_local E m).trans (pow_le_pow_left₀ (norm_nonneg E) hE.le _))
        (norm_nonneg _) (tsum_nonneg fun n => mul_nonneg (pow_nonneg hfast_pos.le _)
          (T.majorant_nonnegative m n))
    have hs2 : ‖∑ n ∈ boundedRightIndices S K, T.rightTail true n upper q R x E * fastMonomial H n‖ ≤
        ∑ n ∈ boundedRightIndices S K,
          (∑' m, T.fastRadius ^ (∑ i, m i) * T.majorant m n) * T.fastRadius ^ (∑ i, n i) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hright_bd n)
        ((fastMonomial_norm_le_local H n).trans (pow_le_pow_left₀ (norm_nonneg H) hH.le _))
        (norm_nonneg _) (tsum_nonneg fun m => mul_nonneg (pow_nonneg hfast_pos.le _)
          (T.majorant_nonnegative m n))
    have hs3 : ‖∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
          T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m * fastMonomial H n‖ ≤
        ∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
          T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_))
      rw [norm_mul, norm_mul]
      have hmaj : ‖T.transformCoefficient upper q R (Fin.append m n) x‖ ≤ T.majorant m n := by
        linarith [T.majorizes upper q R m n x hq hR hx,
          norm_nonneg (T.driftCoefficient upper q R (Fin.append m n) x)]
      exact mul_le_mul
        (mul_le_mul hmaj ((fastMonomial_norm_le_local E m).trans
          (pow_le_pow_left₀ (norm_nonneg E) hE.le _)) (norm_nonneg _) (T.majorant_nonnegative m n))
        ((fastMonomial_norm_le_local H n).trans (pow_le_pow_left₀ (norm_nonneg H) hH.le _))
        (norm_nonneg _) (mul_nonneg (T.majorant_nonnegative m n) (pow_nonneg hfast_pos.le _))
    have htri := (norm_sub_le
      ((∑ m ∈ boundedLeftIndices S K, T.leftTail true m upper q R x H * fastMonomial E m) +
        (∑ n ∈ boundedRightIndices S K, T.rightTail true n upper q R x E * fastMonomial H n))
      (∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
        T.transformCoefficient upper q R (Fin.append m n) x * fastMonomial E m * fastMonomial H n)).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hs1 hs2)) hs3)
    linarith [T.stateRadius_positive]
  -- 3. Uniform bound on truncatedDrift
  have hdrift_bd : ∀ Z ∈ Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius,
      ‖truncatedDrift T K upper q R x (fastLeftPart_local S Z)
        (fastRightPart_local S Z)‖ ≤ driftMajorantConst T K := by
    intro Z hZ
    have hZ_lt : ‖Z‖ < T.fastRadius := mem_ball_zero_iff.mp hZ
    obtain ⟨hEL, hHR⟩ := norm_fastParts_le_local S Z
    have hE : ‖fastLeftPart_local S Z‖ < T.fastRadius := lt_of_le_of_lt hEL hZ_lt
    have hH : ‖fastRightPart_local S Z‖ < T.fastRadius := lt_of_le_of_lt hHR hZ_lt
    unfold truncatedDrift driftMajorantConst
    have hsum : ‖∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
          T.driftCoefficient upper q R (Fin.append m n) x *
            fastMonomial (fastLeftPart_local S Z) m * fastMonomial (fastRightPart_local S Z) n‖ ≤
        ∑ m ∈ boundedLeftIndices S K, ∑ n ∈ boundedRightIndices S K,
          T.majorant m n * T.fastRadius ^ (∑ i, m i) * T.fastRadius ^ (∑ i, n i) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_))
      rw [norm_mul, norm_mul]
      have hmaj : ‖T.driftCoefficient upper q R (Fin.append m n) x‖ ≤ T.majorant m n := by
        linarith [T.majorizes upper q R m n x hq hR hx,
          norm_nonneg (T.transformCoefficient upper q R (Fin.append m n) x)]
      exact mul_le_mul
        (mul_le_mul hmaj ((fastMonomial_norm_le_local _ m).trans
          (pow_le_pow_left₀ (norm_nonneg _) hE.le _)) (norm_nonneg _) (T.majorant_nonnegative m n))
        ((fastMonomial_norm_le_local _ n).trans (pow_le_pow_left₀ (norm_nonneg _) hH.le _))
        (norm_nonneg _) (mul_nonneg (T.majorant_nonnegative m n) (pow_nonneg hfast_pos.le _))
    linarith
  -- 4. Analyticity & HasSum for truncatedTransform (arbitrary budget L_bud)
  have htrunc_coeff_any : ∀ (L_bud : ℕ) (μ : AdditiveFastIndex S),
      Hilbert16.OneRateLayers.multiTaylorCoefficient
        (fun Z => truncatedTransform T L_bud upper q R x (fastLeftPart_local S Z)
          (fastRightPart_local S Z)) μ =
        if Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) L_bud μ then
          T.transformCoefficient upper q R μ x
        else 0 := by
    intro L_bud
    have han := analyticOnNhd_truncatedTransform_parts_local T L_bud upper hq hR hx
    have hsum : ∀ Z : ComplexSpace (S.left.count + S.right.count), ‖Z‖ < T.fastRadius →
        HasSum (fun μ : AdditiveFastIndex S =>
          (if Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) L_bud μ then
            T.transformCoefficient upper q R μ x
          else 0) * fastMonomial Z μ)
          (truncatedTransform T L_bud upper q R x (fastLeftPart_local S Z)
            (fastRightPart_local S Z)) := by
      intro Z hZ_lt
      obtain ⟨hEL, hHR⟩ := norm_fastParts_le_local S Z
      have hE : ‖fastLeftPart_local S Z‖ < T.fastRadius := lt_of_le_of_lt hEL hZ_lt
      have hH : ‖fastRightPart_local S Z‖ < T.fastRadius := lt_of_le_of_lt hHR hZ_lt
      -- Left tail sum for each m
      have hL_row : ∀ m : Fin S.left.count → ℕ,
          HasSum (fun μ : AdditiveFastIndex S =>
            (if fastLeftIndex_local S μ = m then T.transformCoefficient upper q R μ x else 0) *
              fastMonomial Z μ)
            (T.leftTail true m upper q R x (fastRightPart_local S Z) *
              fastMonomial (fastLeftPart_local S Z) m) := by
        intro m
        have hs := (T.left_tail_sum true m upper q R x (fastRightPart_local S Z) hq hR hx hH).mul_right
          (fastMonomial (fastLeftPart_local S Z) m)
        have hinj : Function.Injective (fun n : Fin S.right.count → ℕ => Fin.append m n) := by
          intro n₁ n₂ heq
          funext j
          have := congrFun heq (Fin.natAdd S.left.count j)
          simpa [Fin.append_right] using this
        have hzero : ∀ μ : AdditiveFastIndex S,
            μ ∉ Set.range (fun n : Fin S.right.count → ℕ => Fin.append m n) →
            (if fastLeftIndex_local S μ = m then T.transformCoefficient upper q R μ x else 0) *
              fastMonomial Z μ = 0 := by
          intro μ hnot
          have hne : fastLeftIndex_local S μ ≠ m := by
            intro hm
            apply hnot
            refine ⟨fastRightIndex_local S μ, ?_⟩
            dsimp only
            rw [← hm, finAppend_fastIndices_local]
          simp [hne]
        refine (hinj.hasSum_iff hzero).mp (hs.congr_fun fun n => ?_)
        dsimp only [Function.comp_def]
        have hml : fastLeftIndex_local S (Fin.append m n) = m := by
          funext i; simp [fastLeftIndex_local, Fin.append_left]
        simp only [hml, ↓reduceIte]
        rw [← fastMonomial_parts_mul_local]
        ring
      -- Right tail sum for each n
      have hR_col : ∀ n : Fin S.right.count → ℕ,
          HasSum (fun μ : AdditiveFastIndex S =>
            (if fastRightIndex_local S μ = n then T.transformCoefficient upper q R μ x else 0) *
              fastMonomial Z μ)
            (T.rightTail true n upper q R x (fastLeftPart_local S Z) *
              fastMonomial (fastRightPart_local S Z) n) := by
        intro n
        have hs := (T.right_tail_sum true n upper q R x (fastLeftPart_local S Z) hq hR hx hE).mul_right
          (fastMonomial (fastRightPart_local S Z) n)
        have hinj : Function.Injective (fun m : Fin S.left.count → ℕ => Fin.append m n) := by
          intro m₁ m₂ heq
          funext i
          have := congrFun heq (Fin.castAdd S.right.count i)
          simpa [Fin.append_left] using this
        have hzero : ∀ μ : AdditiveFastIndex S,
            μ ∉ Set.range (fun m : Fin S.left.count → ℕ => Fin.append m n) →
            (if fastRightIndex_local S μ = n then T.transformCoefficient upper q R μ x else 0) *
              fastMonomial Z μ = 0 := by
          intro μ hnot
          have hne : fastRightIndex_local S μ ≠ n := by
            intro hn
            apply hnot
            refine ⟨fastLeftIndex_local S μ, ?_⟩
            dsimp only
            rw [← hn, finAppend_fastIndices_local]
          simp [hne]
        refine (hinj.hasSum_iff hzero).mp (hs.congr_fun fun m => ?_)
        dsimp only [Function.comp_def]
        have hnr : fastRightIndex_local S (Fin.append m n) = n := by
          funext j; simp [fastRightIndex_local, Fin.append_right]
        simp only [hnr, ↓reduceIte]
        rw [← fastMonomial_parts_mul_local]
        ring
      -- Finite sum over m ∈ boundedLeftIndices
      have hs1 : HasSum (fun μ : AdditiveFastIndex S =>
          (if fastLeftIndex_local S μ ∈ boundedLeftIndices S L_bud then
            T.transformCoefficient upper q R μ x else 0) * fastMonomial Z μ)
          (∑ m ∈ boundedLeftIndices S L_bud,
            T.leftTail true m upper q R x (fastRightPart_local S Z) *
              fastMonomial (fastLeftPart_local S Z) m) := by
        refine (hasSum_sum fun m _ => hL_row m).congr_fun fun μ => ?_
        rw [← Finset.sum_mul]
        congr 1
        by_cases hm : fastLeftIndex_local S μ ∈ boundedLeftIndices S L_bud
        · rw [Finset.sum_eq_single (fastLeftIndex_local S μ)]
          · simp [hm]
          · intro m' _ hne; simp [Ne.symm hne]
          · intro hnot; exact (hnot hm).elim
        · simp only [hm, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun m' hm' => ?_
          have hne : fastLeftIndex_local S μ ≠ m' := fun heq => hm (heq ▸ hm')
          simp [hne]
      -- Finite sum over n ∈ boundedRightIndices
      have hs2 : HasSum (fun μ : AdditiveFastIndex S =>
          (if fastRightIndex_local S μ ∈ boundedRightIndices S L_bud then
            T.transformCoefficient upper q R μ x else 0) * fastMonomial Z μ)
          (∑ n ∈ boundedRightIndices S L_bud,
            T.rightTail true n upper q R x (fastLeftPart_local S Z) *
              fastMonomial (fastRightPart_local S Z) n) := by
        refine (hasSum_sum fun n _ => hR_col n).congr_fun fun μ => ?_
        rw [← Finset.sum_mul]
        congr 1
        by_cases hn : fastRightIndex_local S μ ∈ boundedRightIndices S L_bud
        · rw [Finset.sum_eq_single (fastRightIndex_local S μ)]
          · simp [hn]
          · intro n' _ hne; simp [Ne.symm hne]
          · intro hnot; exact (hnot hn).elim
        · simp only [hn, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun n' hn' => ?_
          have hne : fastRightIndex_local S μ ≠ n' := fun heq => hn (heq ▸ hn')
          simp [hne]
      -- Finite double sum
      have hs3 : HasSum (fun μ : AdditiveFastIndex S =>
          (if fastLeftIndex_local S μ ∈ boundedLeftIndices S L_bud ∧
              fastRightIndex_local S μ ∈ boundedRightIndices S L_bud then
            T.transformCoefficient upper q R μ x else 0) * fastMonomial Z μ)
          (∑ m ∈ boundedLeftIndices S L_bud, ∑ n ∈ boundedRightIndices S L_bud,
            T.transformCoefficient upper q R (Fin.append m n) x *
              fastMonomial (fastLeftPart_local S Z) m *
              fastMonomial (fastRightPart_local S Z) n) := by
        have hpt : ∀ (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ),
            HasSum (fun μ : AdditiveFastIndex S =>
              if μ = Fin.append m n then
                T.transformCoefficient upper q R (Fin.append m n) x *
                  fastMonomial (fastLeftPart_local S Z) m *
                  fastMonomial (fastRightPart_local S Z) n
              else 0)
              (T.transformCoefficient upper q R (Fin.append m n) x *
                fastMonomial (fastLeftPart_local S Z) m *
                fastMonomial (fastRightPart_local S Z) n) :=
          fun m n => hasSum_ite_eq (Fin.append m n) _
        refine (hasSum_sum fun m _ => hasSum_sum fun n _ => hpt m n).congr_fun fun μ => ?_
        by_cases hmn : fastLeftIndex_local S μ ∈ boundedLeftIndices S L_bud ∧
            fastRightIndex_local S μ ∈ boundedRightIndices S L_bud
        · rw [ite_eq_left hmn]
          rw [Finset.sum_eq_single (fastLeftIndex_local S μ)]
          · rw [Finset.sum_eq_single (fastRightIndex_local S μ)]
            · rw [finAppend_fastIndices_local]
              simp only [↓reduceIte]
              rw [mul_assoc, fastMonomial_parts_mul_local, finAppend_fastIndices_local]
            · intro n' _ hne
              have hne_app : μ ≠ Fin.append (fastLeftIndex_local S μ) n' := by
                intro heq
                apply hne
                funext j
                have := congrFun heq (Fin.natAdd S.left.count j)
                simpa [fastRightIndex_local, Fin.append_right] using this.symm
              simp [hne_app]
            · intro hnot; exact (hnot hmn.2).elim
          · intro m' _ hne
            refine Finset.sum_eq_zero fun n' _ => ?_
            have hne_app : μ ≠ Fin.append m' n' := by
              intro heq
              apply hne
              funext i
              have := congrFun heq (Fin.castAdd S.right.count i)
              simpa [fastLeftIndex_local, Fin.append_left] using this.symm
            simp [hne_app]
          · intro hnot; exact (hnot hmn.1).elim
        · simp only [hmn, ↓reduceIte, zero_mul]
          symm
          refine Finset.sum_eq_zero fun m' hm' => Finset.sum_eq_zero fun n' hn' => ?_
          have hne_app : μ ≠ Fin.append m' n' := by
            intro heq
            apply hmn
            have hL_eq : fastLeftIndex_local S μ = m' := by
              funext i; have := congrFun heq (Fin.castAdd S.right.count i)
              simpa [fastLeftIndex_local, Fin.append_left] using this
            have hR_eq : fastRightIndex_local S μ = n' := by
              funext j; have := congrFun heq (Fin.natAdd S.left.count j)
              simpa [fastRightIndex_local, Fin.append_right] using this
            exact ⟨hL_eq ▸ hm', hR_eq ▸ hn'⟩
          simp [hne_app]
      unfold truncatedTransform
      refine ((hs1.add hs2).sub hs3).congr_fun fun μ => ?_
      rw [chargeRetained_dummyLayerSpec_iff_local]
      by_cases hA : fastLeftIndex_local S μ ∈ boundedLeftIndices S L_bud
      · by_cases hB : fastRightIndex_local S μ ∈ boundedRightIndices S L_bud
        · simp only [hA, hB, or_self, and_self, ↓reduceIte]; ring
        · simp only [hA, hB, or_false, and_false, ↓reduceIte]; ring
      · by_cases hB : fastRightIndex_local S μ ∈ boundedRightIndices S L_bud
        · simp only [hA, hB, false_or, false_and, ↓reduceIte]; ring
        · simp only [hA, hB, or_self, and_self, ↓reduceIte]; ring
    have heq := Hilbert16.OneRateLayers.multiTaylorCoefficient_eq_of_hasSum hfast_pos han hsum
    exact fun μ => congrFun heq μ
  -- 5. Mixed transform vanishing on chargeRetained 0
  have hmix_zero : ∀ μ : AdditiveFastIndex S,
      Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) 0 μ →
      Hilbert16.OneRateLayers.multiTaylorCoefficient
        (fun Z => mixedTransform T K upper q R x (fastLeftPart_local S Z)
          (fastRightPart_local S Z)) μ = 0 := by
    intro μ hμ0
    have han_K := analyticOnNhd_truncatedTransform_parts_local T K upper hq hR hx
    have han_0 := analyticOnNhd_truncatedTransform_parts_local T 0 upper hq hR hx
    have hfun : (fun Z => mixedTransform T K upper q R x (fastLeftPart_local S Z)
        (fastRightPart_local S Z)) =
        fun Z => truncatedTransform T K upper q R x (fastLeftPart_local S Z)
          (fastRightPart_local S Z) -
          truncatedTransform T 0 upper q R x (fastLeftPart_local S Z)
          (fastRightPart_local S Z) :=
      funext fun Z => mixedTransform_eq_sub_zero T K upper q R x _ _
    have hμK : Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K μ := by
      rcases hμ0 with hL | hR
      · exact Or.inl (hL.trans (Nat.zero_le K))
      · exact Or.inr (hR.trans (Nat.zero_le K))
    rw [hfun, Hilbert16.OneRateLayers.multiTaylorCoefficient_sub hfast_pos han_K han_0 μ,
      htrunc_coeff_any K μ, htrunc_coeff_any 0 μ]
    simp only [hμK, hμ0, ↓reduceIte, sub_self]
  -- 6. Drift coefficients
  have hdrift_coeff : ∀ μ : AdditiveFastIndex S,
      Hilbert16.OneRateLayers.multiTaylorCoefficient
        (fun Z => truncatedDrift T K upper q R x (fastLeftPart_local S Z)
          (fastRightPart_local S Z)) μ =
        if Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K μ then
          T.driftCoefficient upper q R μ x
        else 0 := by
    have han_d := analyticOnNhd_truncatedDrift_parts_local T K upper hq hR hx
    have hsum_d : ∀ Z : ComplexSpace (S.left.count + S.right.count), ‖Z‖ < T.fastRadius →
        HasSum (fun μ : AdditiveFastIndex S =>
          (if Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K μ then
            T.driftCoefficient upper q R μ x
          else 0) * fastMonomial Z μ)
          (truncatedDrift T K upper q R x (fastLeftPart_local S Z)
            (fastRightPart_local S Z)) := by
      intro Z _
      have hpt : ∀ (m : Fin S.left.count → ℕ) (n : Fin S.right.count → ℕ),
          HasSum (fun μ : AdditiveFastIndex S =>
            if μ = Fin.append m n then
              T.driftCoefficient upper q R (Fin.append m n) x *
                fastMonomial (fastLeftPart_local S Z) m *
                fastMonomial (fastRightPart_local S Z) n
            else 0)
            (T.driftCoefficient upper q R (Fin.append m n) x *
              fastMonomial (fastLeftPart_local S Z) m *
              fastMonomial (fastRightPart_local S Z) n) :=
        fun m n => hasSum_ite_eq (Fin.append m n) _
      unfold truncatedDrift
      refine (hasSum_sum fun m _ => hasSum_sum fun n _ => hpt m n).congr_fun fun μ => ?_
      have hiff_drift :
          (if fastLeftIndex_local S μ ∈ boundedLeftIndices S K ∧
              fastRightIndex_local S μ ∈ boundedRightIndices S K then
            T.driftCoefficient upper q R μ x else 0) =
          (if Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K μ then
            T.driftCoefficient upper q R μ x else 0) := by
        rw [chargeRetained_dummyLayerSpec_iff_local]
        by_cases hboth : fastLeftIndex_local S μ ∈ boundedLeftIndices S K ∧
            fastRightIndex_local S μ ∈ boundedRightIndices S K
        · have hor : fastLeftIndex_local S μ ∈ boundedLeftIndices S K ∨
              fastRightIndex_local S μ ∈ boundedRightIndices S K := Or.inl hboth.1
          rw [ite_eq_left hboth, ite_eq_left hor]
        · simp only [hboth, ↓reduceIte]
          by_cases hor : fastLeftIndex_local S μ ∈ boundedLeftIndices S K ∨
              fastRightIndex_local S μ ∈ boundedRightIndices S K
          · simp only [hor, ↓reduceIte]
            symm
            apply T.drift_support upper q R μ x
            right
            intro himb
            apply hboth
            rw [mem_boundedLeftIndices_iff, mem_boundedRightIndices_iff] at hor ⊢
            have hbal : additiveLeftSideCharge S (fastLeftIndex_local S μ) =
                additiveRightSideCharge S (fastRightIndex_local S μ) := by
              unfold additiveImbalance at himb
              change (additiveRightSideCharge S (fastRightIndex_local S μ) : ℤ) -
                (additiveLeftSideCharge S (fastLeftIndex_local S μ) : ℤ) = 0 at himb
              omega
            rcases hor with hL | hR
            · exact ⟨hL, hbal ▸ hL⟩
            · exact ⟨hbal.symm ▸ hR, hR⟩
          · simp only [hor, ↓reduceIte]
      rw [← hiff_drift]
      by_cases hmn : fastLeftIndex_local S μ ∈ boundedLeftIndices S K ∧
          fastRightIndex_local S μ ∈ boundedRightIndices S K
      · rw [ite_eq_left hmn]
        rw [Finset.sum_eq_single (fastLeftIndex_local S μ)]
        · rw [Finset.sum_eq_single (fastRightIndex_local S μ)]
          · rw [finAppend_fastIndices_local]
            simp only [↓reduceIte]
            rw [mul_assoc, fastMonomial_parts_mul_local, finAppend_fastIndices_local]
          · intro n' _ hne
            have hne_app : μ ≠ Fin.append (fastLeftIndex_local S μ) n' := by
              intro heq
              apply hne
              funext j
              have := congrFun heq (Fin.natAdd S.left.count j)
              simpa [fastRightIndex_local, Fin.append_right] using this.symm
            simp [hne_app]
          · intro hnot; exact (hnot hmn.2).elim
        · intro m' _ hne
          refine Finset.sum_eq_zero fun n' _ => ?_
          have hne_app : μ ≠ Fin.append m' n' := by
            intro heq
            apply hne
            funext i
            have := congrFun heq (Fin.castAdd S.right.count i)
            simpa [fastLeftIndex_local, Fin.append_left] using this.symm
          simp [hne_app]
        · intro hnot; exact (hnot hmn.1).elim
      · simp only [hmn, ↓reduceIte, zero_mul]
        symm
        refine Finset.sum_eq_zero fun m' hm' => Finset.sum_eq_zero fun n' hn' => ?_
        have hne_app : μ ≠ Fin.append m' n' := by
          intro heq
          apply hmn
          have hL_eq : fastLeftIndex_local S μ = m' := by
            funext i; have := congrFun heq (Fin.castAdd S.right.count i)
            simpa [fastLeftIndex_local, Fin.append_left] using this
          have hR_eq : fastRightIndex_local S μ = n' := by
            funext j; have := congrFun heq (Fin.natAdd S.left.count j)
            simpa [fastRightIndex_local, Fin.append_right] using this
          exact ⟨hL_eq ▸ hm', hR_eq ▸ hn'⟩
        simp [hne_app]
    have heq := Hilbert16.OneRateLayers.multiTaylorCoefficient_eq_of_hasSum hfast_pos han_d hsum_d
    exact fun μ => congrFun heq μ
  exact ⟨ht00, htrunc_bd, hdrift_bd, htrunc_coeff_any K, hmix_zero, hdrift_coeff⟩

private lemma additiveBDriftProduct_eq_zero_of_balanced_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) (q R : ℝ)
    (x : AdditiveBPoint S) {μ : AdditiveFastIndex S} (hbal : additiveImbalance S μ = 0) :
    additiveBDriftProduct S (T.transformCoefficient upper q R)
      (T.driftCoefficient upper q R) μ x = 0 := by
  unfold additiveBDriftProduct
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hp_add : p.1 + p.2 = Finsupp.equivFunOnFinite.symm μ :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  let ν₁ : AdditiveFastIndex S := fun k => p.1 k
  let ν₂ : AdditiveFastIndex S := fun k => p.2 k
  have hsum_imb : additiveImbalance S ν₁ + additiveImbalance S ν₂ = 0 := by
    have hpt : ∀ k, ν₁ k + ν₂ k = μ k := fun k => by
      change (p.1 + p.2) k = μ k
      rw [hp_add]
      rfl
    have hL : additiveLeftCharge S ν₁ + additiveLeftCharge S ν₂ = additiveLeftCharge S μ := by
      unfold additiveLeftCharge
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← Nat.mul_add, hpt]
    have hR : additiveRightCharge S ν₁ + additiveRightCharge S ν₂ = additiveRightCharge S μ := by
      unfold additiveRightCharge
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [← Nat.mul_add, hpt]
    unfold additiveImbalance at hbal ⊢
    omega
  rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
    Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
  by_cases himb2 : additiveImbalance S ν₂ = 0
  · have himb1 : additiveImbalance S ν₁ = 0 := by omega
    have hconst : (fun u => T.transformCoefficient upper q R ν₁ (x.1, u)) = fun _ => 0 :=
      funext fun u => T.transform_balanced upper q R ν₁ (x.1, u) himb1
    change (if ∑ i, p.1 i ≤ additiveFastDegree μ then
        deriv (fun u => T.transformCoefficient upper q R ν₁ (x.1, u)) x.2 else 0) * _ = 0
    rw [hconst, deriv_const]
    simp
  · have hd0 : T.driftCoefficient upper q R ν₂ x = 0 :=
      T.drift_support upper q R ν₂ x (Or.inr himb2)
    change _ * (if ∑ i, p.2 i ≤ additiveFastDegree μ then
        T.driftCoefficient upper q R ν₂ x else 0) = 0
    rw [hd0]
    simp

private def lateralFlowRate_local (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q₀ R₀ : ℝ) (x₀ : AdditiveBPoint S) :
    Fin (S.left.count + S.right.count) → ℂ :=
  let L_last := lateralSlowProfiles G S.slow upper q₀ R₀ x₀.1 (Fin.last S.slow.count)
  Fin.append
    (fun i => ((S.leftPower i : ℚ) : ℂ) / x₀.1.2.1 - (S.left.weight i : ℂ) * (1 + L_last))
    (fun j => ((S.rightPower j : ℚ) : ℂ) / x₀.1.2.1 + (S.right.weight j : ℂ) * (1 + L_last))

private def lateralFlowScale_local (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q₀ R₀ : ℝ) (x₀ : AdditiveBPoint S) (s : ℂ)
    (Z : ComplexSpace (S.left.count + S.right.count)) :
    ComplexSpace (S.left.count + S.right.count) :=
  fun k => Complex.exp (lateralFlowRate_local G S upper q₀ R₀ x₀ k * s) * Z k

private def lateralFlowRateBound_local (S : AdditiveBSpec) : ℝ :=
  1 + (∑ i, |((S.leftPower i : ℚ) : ℝ)|) + (∑ j, |((S.rightPower j : ℚ) : ℝ)|) +
    2 * (∑ i, (S.left.weight i : ℝ)) + 2 * (∑ j, (S.right.weight j : ℝ))

private lemma lateralFlowRateBound_pos_local (S : AdditiveBSpec) :
    0 < lateralFlowRateBound_local S := by
  unfold lateralFlowRateBound_local
  have h1 : 0 ≤ ∑ i, |((S.leftPower i : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ ∑ j, |((S.rightPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h3 : 0 ≤ ∑ i, (S.left.weight i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h4 : 0 ≤ ∑ j, (S.right.weight j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  linarith

private def lateralFlowStepRadius_local (S : AdditiveBSpec) : ℝ :=
  Real.log 2 / lateralFlowRateBound_local S

private lemma lateralFlowStepRadius_pos_local (S : AdditiveBSpec) :
    0 < lateralFlowStepRadius_local S :=
  div_pos (Real.log_pos (by norm_num)) (lateralFlowRateBound_pos_local S)

private lemma norm_lateralFlowScale_le_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) {q₀ R₀ : ℝ}
    (hq₀ : T.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀) {x₀ : AdditiveBPoint S}
    (hx₀ : x₀ ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q₀ R₀)
    (hw1 : 1 ≤ ‖x₀.1.2.1‖) :
    (∀ k, ‖lateralFlowRate_local T.geometry S upper q₀ R₀ x₀ k‖ ≤
      lateralFlowRateBound_local S) ∧
    (∀ s ∈ Metric.ball (0 : ℂ) (lateralFlowStepRadius_local S),
      ∀ Z : ComplexSpace (S.left.count + S.right.count),
        ‖lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ s Z‖ ≤ 2 * ‖Z‖) := by
  have hprof := T.profile_room upper q₀ R₀ x₀ hq₀ hR₀ hx₀
  let L_last := lateralSlowProfiles T.geometry S.slow upper q₀ R₀ x₀.1 (Fin.last S.slow.count)
  have hL_le : ‖L_last‖ ≤ 1 / 4 :=
    ((norm_le_pi_norm _ _).trans hprof.le).trans (min_le_right _ _)
  have h1L_le : ‖(1 : ℂ) + L_last‖ ≤ 2 := by
    have htri := norm_add_le (1 : ℂ) L_last
    rw [norm_one] at htri
    linarith
  have hw_pos : 0 < ‖x₀.1.2.1‖ := lt_of_lt_of_le zero_lt_one hw1
  have hrate : ∀ k, ‖lateralFlowRate_local T.geometry S upper q₀ R₀ x₀ k‖ ≤
      lateralFlowRateBound_local S := by
    intro k
    have h1 : 0 ≤ ∑ i, |((S.leftPower i : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ j, |((S.rightPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h3 : 0 ≤ ∑ i, (S.left.weight i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have h4 : 0 ≤ ∑ j, (S.right.weight j : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    unfold lateralFlowRate_local lateralFlowRateBound_local
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
      have hdiv : ‖((S.leftPower i : ℚ) : ℂ) / x₀.1.2.1‖ ≤ |((S.leftPower i : ℚ) : ℝ)| := by
        rw [norm_div, Complex.norm_ratCast]
        exact div_le_self (abs_nonneg _) hw1
      have hmul : ‖(S.left.weight i : ℂ) * (1 + L_last)‖ ≤ 2 * (S.left.weight i : ℝ) := by
        rw [norm_mul, Complex.norm_natCast, mul_comm]
        exact mul_le_mul_of_nonneg_right h1L_le (Nat.cast_nonneg _)
      have hi1 : |((S.leftPower i : ℚ) : ℝ)| ≤ ∑ l, |((S.leftPower l : ℚ) : ℝ)| :=
        Finset.single_le_sum (f := fun l : Fin S.left.count => |((S.leftPower l : ℚ) : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have hi2 : (S.left.weight i : ℝ) ≤ ∑ l, (S.left.weight l : ℝ) :=
        Finset.single_le_sum (f := fun l : Fin S.left.count => (S.left.weight l : ℝ))
          (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
      have htri := norm_sub_le (((S.leftPower i : ℚ) : ℂ) / x₀.1.2.1)
        ((S.left.weight i : ℂ) * (1 + L_last))
      change ‖((S.leftPower i : ℚ) : ℂ) / x₀.1.2.1 -
        (S.left.weight i : ℂ) * (1 + L_last)‖ ≤ _
      linarith
    · simp only [Fin.append_right]
      have hdiv : ‖((S.rightPower j : ℚ) : ℂ) / x₀.1.2.1‖ ≤ |((S.rightPower j : ℚ) : ℝ)| := by
        rw [norm_div, Complex.norm_ratCast]
        exact div_le_self (abs_nonneg _) hw1
      have hmul : ‖(S.right.weight j : ℂ) * (1 + L_last)‖ ≤ 2 * (S.right.weight j : ℝ) := by
        rw [norm_mul, Complex.norm_natCast, mul_comm]
        exact mul_le_mul_of_nonneg_right h1L_le (Nat.cast_nonneg _)
      have hj1 : |((S.rightPower j : ℚ) : ℝ)| ≤ ∑ l, |((S.rightPower l : ℚ) : ℝ)| :=
        Finset.single_le_sum (f := fun l : Fin S.right.count => |((S.rightPower l : ℚ) : ℝ)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      have hj2 : (S.right.weight j : ℝ) ≤ ∑ l, (S.right.weight l : ℝ) :=
        Finset.single_le_sum (f := fun l : Fin S.right.count => (S.right.weight l : ℝ))
          (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ j)
      have htri := norm_add_le (((S.rightPower j : ℚ) : ℂ) / x₀.1.2.1)
        ((S.right.weight j : ℂ) * (1 + L_last))
      change ‖((S.rightPower j : ℚ) : ℂ) / x₀.1.2.1 +
        (S.right.weight j : ℂ) * (1 + L_last)‖ ≤ _
      linarith
  refine ⟨hrate, fun s hs Z => ?_⟩
  have hs_lt : ‖s‖ < lateralFlowStepRadius_local S := mem_ball_zero_iff.mp hs
  have hB_pos := lateralFlowRateBound_pos_local S
  have hsB : lateralFlowRateBound_local S * ‖s‖ ≤ Real.log 2 := by
    unfold lateralFlowStepRadius_local at hs_lt
    have h1 := (lt_div_iff₀ hB_pos).mp hs_lt
    linarith
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg Z))).mpr fun k => ?_
  unfold lateralFlowScale_local
  rw [norm_mul]
  have hexp_le : ‖Complex.exp (lateralFlowRate_local T.geometry S upper q₀ R₀ x₀ k * s)‖ ≤ 2 := by
    rw [Complex.norm_exp]
    calc Real.exp (lateralFlowRate_local T.geometry S upper q₀ R₀ x₀ k * s).re
        ≤ Real.exp ‖lateralFlowRate_local T.geometry S upper q₀ R₀ x₀ k * s‖ :=
          Real.exp_le_exp.mpr (Complex.re_le_norm _)
      _ ≤ Real.exp (Real.log 2) := by
          apply Real.exp_le_exp.mpr
          rw [norm_mul]
          exact (mul_le_mul_of_nonneg_right (hrate k) (norm_nonneg s)).trans hsB
      _ = 2 := Real.exp_log (by norm_num)
  exact mul_le_mul hexp_le (norm_le_pi_norm Z k) (norm_nonneg _) (by norm_num)

private lemma prod_lateralFlowScale_pow_local (G : AdditiveLateralGeometry) (S : AdditiveBSpec)
    (upper : Bool) (q₀ R₀ : ℝ) (x₀ : AdditiveBPoint S) (s : ℂ) (μ : AdditiveFastIndex S) :
    (∏ k, Complex.exp (lateralFlowRate_local G S upper q₀ R₀ x₀ k * s) ^ μ k) =
      Complex.exp (((additiveImbalance S μ : ℂ) *
        (1 + lateralSlowProfiles G S.slow upper q₀ R₀ x₀.1 (Fin.last S.slow.count)) +
        (additiveFastPower S μ : ℂ) / x₀.1.2.1) * s) := by
  simp_rw [← Complex.exp_nat_mul]
  rw [← Complex.exp_sum]
  congr 1
  unfold lateralFlowRate_local additiveImbalance additiveLeftCharge additiveRightCharge
    additiveFastPower
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  push_cast
  have hL : (∑ i : Fin S.left.count,
      (μ (Fin.castAdd S.right.count i) : ℂ) *
        ((((S.leftPower i : ℚ) : ℂ) / x₀.1.2.1 -
          (S.left.weight i : ℂ) *
            (1 + lateralSlowProfiles G S.slow upper q₀ R₀ x₀.1 (Fin.last S.slow.count))) * s)) =
      ((∑ i : Fin S.left.count, ((S.leftPower i : ℚ) : ℂ) *
          (μ (Fin.castAdd S.right.count i) : ℂ)) / x₀.1.2.1 -
        (∑ i : Fin S.left.count, (S.left.weight i : ℂ) *
          (μ (Fin.castAdd S.right.count i) : ℂ)) *
          (1 + lateralSlowProfiles G S.slow upper q₀ R₀ x₀.1 (Fin.last S.slow.count))) * s := by
    rw [sub_mul, Finset.sum_div, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hR : (∑ j : Fin S.right.count,
      (μ (Fin.natAdd S.left.count j) : ℂ) *
        ((((S.rightPower j : ℚ) : ℂ) / x₀.1.2.1 +
          (S.right.weight j : ℂ) *
            (1 + lateralSlowProfiles G S.slow upper q₀ R₀ x₀.1 (Fin.last S.slow.count))) * s)) =
      ((∑ j : Fin S.right.count, ((S.rightPower j : ℚ) : ℂ) *
          (μ (Fin.natAdd S.left.count j) : ℂ)) / x₀.1.2.1 +
        (∑ j : Fin S.right.count, (S.right.weight j : ℂ) *
          (μ (Fin.natAdd S.left.count j) : ℂ)) *
          (1 + lateralSlowProfiles G S.slow upper q₀ R₀ x₀.1 (Fin.last S.slow.count))) * s := by
    rw [add_mul, Finset.sum_div, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hL, hR]
  ring

private def pureTransformedState_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) (q₀ R₀ : ℝ)
    (x₀ : AdditiveBPoint S) (Z : ComplexSpace (S.left.count + S.right.count)) : ℂ :=
  x₀.2 + pureLeftTransform T upper q₀ R₀ x₀ (fastLeftPart_local S Z) +
    pureRightTransform T upper q₀ R₀ x₀ (fastRightPart_local S Z)

private def normalResidualB_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (q₀ R₀ : ℝ)
    (x₀ : AdditiveBPoint S) (Z : ComplexSpace (S.left.count + S.right.count)) : ℂ :=
  let E := fastLeftPart_local S Z
  let H := fastRightPart_local S Z
  additiveBFieldValue T.geometry S upper q₀ R₀ x₀ Z
    (x₀.2 + truncatedTransform T K upper q₀ R₀ x₀ E H) -
  truncatedDrift T K upper q₀ R₀ x₀ E H -
  deriv (fun w => truncatedTransform T K upper q₀ R₀ ((x₀.1.1, w, x₀.1.2.2), x₀.2) E H) x₀.1.2.1 -
  deriv (fun u => truncatedTransform T K upper q₀ R₀ (x₀.1, u) E H) x₀.2 *
    truncatedDrift T K upper q₀ R₀ x₀ E H -
  deriv (fun s => truncatedTransform T K upper q₀ R₀ x₀
    (fastLeftPart_local S (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ s Z))
    (fastRightPart_local S (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ s Z))) 0

private def truncatedResidualB_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) (q₀ R₀ : ℝ)
    (x₀ : AdditiveBPoint S) (Z : ComplexSpace (S.left.count + S.right.count)) : ℂ :=
  let E := fastLeftPart_local S Z
  let H := fastRightPart_local S Z
  (∑ i ∈ Finset.range (K + 1),
    iteratedDeriv i (fun ζ : ℂ => additiveBFieldValue T.geometry S upper q₀ R₀ x₀ Z
      (pureTransformedState_local T upper q₀ R₀ x₀ Z + ζ)) 0 *
      mixedTransform T K upper q₀ R₀ x₀ E H ^ i / (i.factorial : ℂ)) -
  truncatedDrift T K upper q₀ R₀ x₀ E H -
  deriv (fun w => truncatedTransform T K upper q₀ R₀ ((x₀.1.1, w, x₀.1.2.2), x₀.2) E H) x₀.1.2.1 -
  deriv (fun u => truncatedTransform T K upper q₀ R₀ (x₀.1, u) E H) x₀.2 *
    truncatedDrift T K upper q₀ R₀ x₀ E H -
  deriv (fun s => truncatedTransform T K upper q₀ R₀ x₀
    (fastLeftPart_local S (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ s Z))
    (fastRightPart_local S (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ s Z))) 0

private def truncatedResidualMajorantConst_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) : ℝ :=
  (∑ i ∈ Finset.range (K + 1), S.field.bound * (2 * mixedMajorantConst T K / S.stateRadius) ^ i) +
    driftMajorantConst T K +
    128 * mixedMajorantConst T K / T.geometry.tilt +
    (4 * mixedMajorantConst T K / T.stateRadius) * driftMajorantConst T K +
    2 * mixedMajorantConst T K / lateralFlowStepRadius_local S

private lemma truncatedResidualMajorantConst_pos_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) :
    0 < truncatedResidualMajorantConst_local T K := by
  unfold truncatedResidualMajorantConst_local
  have h1 : 0 ≤ ∑ i ∈ Finset.range (K + 1),
      S.field.bound * (2 * mixedMajorantConst T K / S.stateRadius) ^ i :=
    Finset.sum_nonneg fun i _ => mul_nonneg S.field.bound_positive.le
      (pow_nonneg (div_nonneg (mul_nonneg (by norm_num) (mixedMajorantConst_pos T K).le)
        S.stateRadius_positive.le) _)
  have h2 := driftMajorantConst_pos T K
  have h3 : 0 ≤ 128 * mixedMajorantConst T K / T.geometry.tilt :=
    div_nonneg (mul_nonneg (by norm_num) (mixedMajorantConst_pos T K).le)
      T.geometry.tilt_positive.le
  have h4 : 0 ≤ (4 * mixedMajorantConst T K / T.stateRadius) * driftMajorantConst T K :=
    mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (mixedMajorantConst_pos T K).le)
      T.stateRadius_positive.le) h2.le
  have h5 : 0 ≤ 2 * mixedMajorantConst T K / lateralFlowStepRadius_local S :=
    div_nonneg (mul_nonneg (by norm_num) (mixedMajorantConst_pos T K).le)
      (lateralFlowStepRadius_pos_local S).le
  linarith

private lemma additiveBFieldValue_state_slice_analytic_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (upper : Bool) {q₀ R₀ : ℝ}
    (hq₀ : T.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀) {x₀ : AdditiveBPoint S}
    (hx₀ : x₀ ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q₀ R₀)
    (hu₀ : ‖x₀.2 - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 2) :
    (∀ ζ ∈ Metric.ball (0 : ℂ) (3 / 4 * S.stateRadius),
      ∀ Z ∈ Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius,
        ‖additiveBFieldValue T.geometry S upper q₀ R₀ x₀ Z
          (pureTransformedState_local T upper q₀ R₀ x₀ Z + ζ)‖ ≤ S.field.bound) ∧
    AnalyticOnNhd ℂ
      (fun p : ℂ × ComplexSpace (S.left.count + S.right.count) =>
        additiveBFieldValue T.geometry S upper q₀ R₀ x₀ p.2
          (pureTransformedState_local T upper q₀ R₀ x₀ p.2 + p.1))
      (Metric.ball (0 : ℂ) (3 / 4 * S.stateRadius) ×ˢ
        Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius) ∧
    AnalyticOnNhd ℂ
      (fun y : ComplexSpace (S.left.count + S.right.count + 1) =>
        additiveBFieldValue T.geometry S upper q₀ R₀ x₀
          (fun i => y (Fin.castAdd 1 i))
          (x₀.2 + y (Fin.last (S.left.count + S.right.count))))
      (Metric.ball 0 (min T.fastRadius (S.stateRadius / 2))) := by
  have hprof_full := T.profile_room upper q₀ R₀ x₀ hq₀ hR₀ hx₀
  have hX_lt : ‖(fun i => lateralSlowProfiles T.geometry S.slow upper q₀ R₀ x₀.1
      (Fin.castAdd 1 i))‖ < S.profileRadius := by
    have hle : ‖(fun i => lateralSlowProfiles T.geometry S.slow upper q₀ R₀ x₀.1
        (Fin.castAdd 1 i))‖ ≤ ‖lateralSlowProfiles T.geometry S.slow upper q₀ R₀ x₀.1‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm _ _
    exact lt_of_le_of_lt hle (hprof_full.trans_le (min_le_left _ _))
  have hη_lt : ‖(fun i => x₀.1.2.2 (Fin.natAdd (S.slow.count + 1) i)) -
      complexify S.parameterCenter‖ < S.parameterRadius :=
    hx₀.2.2.1.2.trans T.parameterRadius_small
  have hdom_mem : ∀ (Z : ComplexSpace (S.left.count + S.right.count)) (v : ℂ),
      ‖Z‖ < T.fastRadius → ‖v - (S.stateCenter : ℂ)‖ < S.stateRadius →
      Fin.append (Fin.append (Fin.append (Fin.append
        (fun i => lateralSlowProfiles T.geometry S.slow upper q₀ R₀ x₀.1 (Fin.castAdd 1 i))
        (fastLeftPart_local S Z))
        (fastRightPart_local S Z)) (fun _ : Fin 1 => v))
        (fun i => x₀.1.2.2 (Fin.natAdd (S.slow.count + 1) i)) ∈ S.field.domain := by
    intro Z v hZ hv
    obtain ⟨hEL, hHR⟩ := norm_fastParts_le_local S Z
    have hE_lt : ‖fastLeftPart_local S Z‖ < S.profileRadius :=
      (lt_of_le_of_lt hEL hZ).trans (T.fastRadius_small.trans (by linarith [S.profileRadius_positive]))
    have hH_lt : ‖fastRightPart_local S Z‖ < S.profileRadius :=
      (lt_of_le_of_lt hHR hZ).trans (T.fastRadius_small.trans (by linarith [S.profileRadius_positive]))
    exact S.larger_room _ _ _ v _ hX_lt hE_lt hH_lt hv hη_lt
  have hv_pure_lt : ∀ (ζ : ℂ) (Z : ComplexSpace (S.left.count + S.right.count)),
      ‖ζ‖ < 3 / 4 * S.stateRadius → ‖Z‖ < T.fastRadius →
      ‖(pureTransformedState_local T upper q₀ R₀ x₀ Z + ζ) - (S.stateCenter : ℂ)‖ <
        S.stateRadius := by
    intro ζ Z hζ hZ
    obtain ⟨hEL, hHR⟩ := norm_fastParts_le_local S Z
    have hpure := (pure_transforms_small T upper hq₀ hR₀ hx₀
      (lt_of_le_of_lt hEL hZ) (lt_of_le_of_lt hHR hZ)).2.2.1
    have hrew : (pureTransformedState_local T upper q₀ R₀ x₀ Z + ζ) - (S.stateCenter : ℂ) =
        (x₀.2 - (S.stateCenter : ℂ)) +
          (pureLeftTransform T upper q₀ R₀ x₀ (fastLeftPart_local S Z) +
            pureRightTransform T upper q₀ R₀ x₀ (fastRightPart_local S Z)) + ζ := by
      unfold pureTransformedState_local; ring
    rw [hrew]
    have htri := (norm_add_le
      ((x₀.2 - (S.stateCenter : ℂ)) +
        (pureLeftTransform T upper q₀ R₀ x₀ (fastLeftPart_local S Z) +
          pureRightTransform T upper q₀ R₀ x₀ (fastRightPart_local S Z))) ζ).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    linarith [T.stateRadius_small, T.stateRadius_positive, S.stateRadius_positive]
  refine ⟨?_, ?_, ?_⟩
  · intro ζ hζ Z hZ
    exact S.field.bounded _
      (hdom_mem Z _ (mem_ball_zero_iff.mp hZ)
        (hv_pure_lt ζ Z (mem_ball_zero_iff.mp hζ) (mem_ball_zero_iff.mp hZ)))
  · intro ⟨ζ, Z⟩ ⟨hζ, hZ⟩
    have hZ_lt : ‖Z‖ < T.fastRadius := mem_ball_zero_iff.mp hZ
    have hζ_lt : ‖ζ‖ < 3 / 4 * S.stateRadius := mem_ball_zero_iff.mp hζ
    obtain ⟨hEL, hHR⟩ := norm_fastParts_le_local S Z
    let p₀ : ℂ × ComplexSpace (S.left.count + S.right.count) := (ζ, Z)
    have hZ_an : AnalyticAt ℂ (fun p : ℂ × ComplexSpace (S.left.count + S.right.count) => p.2) p₀ :=
      analyticAt_snd
    have hζ_an : AnalyticAt ℂ (fun p : ℂ × ComplexSpace (S.left.count + S.right.count) => p.1) p₀ :=
      analyticAt_fst
    have hE_an : AnalyticAt ℂ
        (fun p : ℂ × ComplexSpace (S.left.count + S.right.count) => fastLeftPart_local S p.2) p₀ :=
      analyticAt_fastLeftPart_local S hZ_an
    have hH_an : AnalyticAt ℂ
        (fun p : ℂ × ComplexSpace (S.left.count + S.right.count) => fastRightPart_local S p.2) p₀ :=
      analyticAt_fastRightPart_local S hZ_an
    have hpL_an : AnalyticAt ℂ
        (fun p : ℂ × ComplexSpace (S.left.count + S.right.count) =>
          pureLeftTransform T upper q₀ R₀ x₀ (fastLeftPart_local S p.2)) p₀ :=
      (T.right_tail_analytic true 0 upper q₀ R₀ hq₀ hR₀ (x₀, fastLeftPart_local S Z)
        ⟨hx₀, lt_of_le_of_lt hEL hZ_lt⟩).comp_of_eq (analyticAt_const.prod hE_an) rfl
    have hpR_an : AnalyticAt ℂ
        (fun p : ℂ × ComplexSpace (S.left.count + S.right.count) =>
          pureRightTransform T upper q₀ R₀ x₀ (fastRightPart_local S p.2)) p₀ :=
      (T.left_tail_analytic true 0 upper q₀ R₀ hq₀ hR₀ (x₀, fastRightPart_local S Z)
        ⟨hx₀, lt_of_le_of_lt hHR hZ_lt⟩).comp_of_eq (analyticAt_const.prod hH_an) rfl
    have hv_an : AnalyticAt ℂ
        (fun p : ℂ × ComplexSpace (S.left.count + S.right.count) =>
          (fun _ : Fin 1 => pureTransformedState_local T upper q₀ R₀ x₀ p.2 + p.1)) p₀ :=
      analyticAt_pi_iff.mpr fun _ => ((analyticAt_const.add hpL_an).add hpR_an).add hζ_an
    have harg_an : AnalyticAt ℂ
        (fun p : ℂ × ComplexSpace (S.left.count + S.right.count) =>
          Fin.append (Fin.append (Fin.append (Fin.append
            (fun i => lateralSlowProfiles T.geometry S.slow upper q₀ R₀ x₀.1 (Fin.castAdd 1 i))
            (fastLeftPart_local S p.2))
            (fastRightPart_local S p.2))
            (fun _ : Fin 1 => pureTransformedState_local T upper q₀ R₀ x₀ p.2 + p.1))
            (fun i => x₀.1.2.2 (Fin.natAdd (S.slow.count + 1) i))) p₀ :=
      passage_analyticAt_finAppend_local
        (passage_analyticAt_finAppend_local
          (passage_analyticAt_finAppend_local
            (passage_analyticAt_finAppend_local analyticAt_const hE_an) hH_an)
          hv_an) analyticAt_const
    exact (S.field.analytic _ (hdom_mem Z _ hZ_lt (hv_pure_lt ζ Z hζ_lt hZ_lt))).comp_of_eq harg_an rfl
  · intro y hy
    have hy_lt : ‖y‖ < min T.fastRadius (S.stateRadius / 2) := mem_ball_zero_iff.mp hy
    let Z : ComplexSpace (S.left.count + S.right.count) := fun i => y (Fin.castAdd 1 i)
    have hZ_lt : ‖Z‖ < T.fastRadius :=
      lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun _ => norm_le_pi_norm y _)
        (hy_lt.trans_le (min_le_left _ _))
    have hlast_lt : ‖y (Fin.last (S.left.count + S.right.count))‖ < S.stateRadius / 2 :=
      lt_of_le_of_lt (norm_le_pi_norm y _) (hy_lt.trans_le (min_le_right _ _))
    have hv_lt : ‖(x₀.2 + y (Fin.last (S.left.count + S.right.count))) - (S.stateCenter : ℂ)‖ <
        S.stateRadius := by
      have hrew : (x₀.2 + y (Fin.last _)) - (S.stateCenter : ℂ) =
          (x₀.2 - (S.stateCenter : ℂ)) + y (Fin.last _) := by ring
      rw [hrew]
      have htri := norm_add_le (x₀.2 - (S.stateCenter : ℂ)) (y (Fin.last _))
      linarith [T.stateRadius_small, T.stateRadius_positive, S.stateRadius_positive]
    have hE_an : AnalyticAt ℂ
        (fun y' : ComplexSpace (S.left.count + S.right.count + 1) =>
          fastLeftPart_local S (fun i => y' (Fin.castAdd 1 i))) y :=
      analyticAt_pi_iff.mpr fun i => analyticAt_complexCoord_local _ y
    have hH_an : AnalyticAt ℂ
        (fun y' : ComplexSpace (S.left.count + S.right.count + 1) =>
          fastRightPart_local S (fun i => y' (Fin.castAdd 1 i))) y :=
      analyticAt_pi_iff.mpr fun j => analyticAt_complexCoord_local _ y
    have hv_an : AnalyticAt ℂ
        (fun y' : ComplexSpace (S.left.count + S.right.count + 1) =>
          (fun _ : Fin 1 => x₀.2 + y' (Fin.last (S.left.count + S.right.count)))) y :=
      analyticAt_pi_iff.mpr fun _ => analyticAt_const.add (analyticAt_complexCoord_local _ y)
    have harg_an : AnalyticAt ℂ
        (fun y' : ComplexSpace (S.left.count + S.right.count + 1) =>
          Fin.append (Fin.append (Fin.append (Fin.append
            (fun i => lateralSlowProfiles T.geometry S.slow upper q₀ R₀ x₀.1 (Fin.castAdd 1 i))
            (fastLeftPart_local S (fun i => y' (Fin.castAdd 1 i))))
            (fastRightPart_local S (fun i => y' (Fin.castAdd 1 i))))
            (fun _ : Fin 1 => x₀.2 + y' (Fin.last (S.left.count + S.right.count))))
            (fun i => x₀.1.2.2 (Fin.natAdd (S.slow.count + 1) i))) y :=
      passage_analyticAt_finAppend_local
        (passage_analyticAt_finAppend_local
          (passage_analyticAt_finAppend_local
            (passage_analyticAt_finAppend_local analyticAt_const hE_an) hH_an)
          hv_an) analyticAt_const
    exact (S.field.analytic _ (hdom_mem Z _ hZ_lt hv_lt)).comp_of_eq harg_an rfl

private lemma normalResidualB_sub_truncated_bound_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q₀ R₀ : ℝ}
    (hq₀ : T.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀) {x₀ : AdditiveBPoint S}
    (hx₀ : x₀ ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q₀ R₀)
    (hu₀ : ‖x₀.2 - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 2)
    {Z : ComplexSpace (S.left.count + S.right.count)} (hZ : ‖Z‖ < T.fastRadius)
    (hmix : ‖mixedTransform T K upper q₀ R₀ x₀
      (fastLeftPart_local S Z) (fastRightPart_local S Z)‖ ≤ S.stateRadius / 4) :
    ‖normalResidualB_local T K upper q₀ R₀ x₀ Z -
        truncatedResidualB_local T K upper q₀ R₀ x₀ Z‖ ≤
      (2 * S.field.bound / (S.stateRadius / 2) ^ (K + 1)) *
        ‖mixedTransform T K upper q₀ R₀ x₀
          (fastLeftPart_local S Z) (fastRightPart_local S Z)‖ ^ (K + 1) := by
  obtain ⟨hf_bd, hf_an, _⟩ := additiveBFieldValue_state_slice_analytic_local T upper hq₀ hR₀ hx₀ hu₀
  let r : ℝ := S.stateRadius / 2
  have hr : 0 < r := half_pos S.stateRadius_positive
  let f : ℂ → ℂ := fun ζ => additiveBFieldValue T.geometry S upper q₀ R₀ x₀ Z
    (pureTransformedState_local T upper q₀ R₀ x₀ Z + ζ)
  have hf_ball : ∀ ζ ∈ Metric.ball (0 : ℂ) (3 / 4 * S.stateRadius), AnalyticAt ℂ f ζ := by
    intro ζ hζ
    exact (hf_an (ζ, Z) ⟨hζ, mem_ball_zero_iff.mpr hZ⟩).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl
  have hsub_cl : closure (Metric.ball (0 : ℂ) r) ⊆ Metric.ball (0 : ℂ) (3 / 4 * S.stateRadius) := by
    rw [closure_ball _ hr.ne']
    intro ζ hζ
    have hle : ‖ζ‖ ≤ r := by simpa [Metric.mem_closedBall] using hζ
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [r] at hle
    linarith [S.stateRadius_positive]
  have hf_diff : DiffContOnCl ℂ f (Metric.ball 0 r) :=
    ((show DifferentiableOn ℂ f (Metric.ball 0 (3 / 4 * S.stateRadius)) from
      fun ζ hζ => (hf_ball ζ hζ).differentiableAt.differentiableWithinAt).mono hsub_cl).diffContOnCl
  have hsphere : ∀ ζ ∈ Metric.sphere (0 : ℂ) r, ‖f ζ‖ ≤ S.field.bound := by
    intro ζ hζ
    have hζ_in : ζ ∈ Metric.ball (0 : ℂ) (3 / 4 * S.stateRadius) := by
      apply hsub_cl
      rw [closure_ball _ hr.ne']
      exact Metric.sphere_subset_closedBall hζ
    exact hf_bd ζ hζ_in Z (mem_ball_zero_iff.mpr hZ)
  let w_mix := mixedTransform T K upper q₀ R₀ x₀ (fastLeftPart_local S Z) (fastRightPart_local S Z)
  have hw_le : ‖w_mix‖ ≤ r / 2 := by dsimp [r, w_mix]; linarith
  have htay := complex_taylor_remainder_bound_local hr hf_diff hsphere K hw_le
  have hstate_eq : x₀.2 + truncatedTransform T K upper q₀ R₀ x₀
      (fastLeftPart_local S Z) (fastRightPart_local S Z) =
      pureTransformedState_local T upper q₀ R₀ x₀ Z + (0 + w_mix) := by
    rw [truncatedTransform_eq_pure_add_mixed]
    unfold pureTransformedState_local w_mix
    ring
  have hdiff_eq : normalResidualB_local T K upper q₀ R₀ x₀ Z -
      truncatedResidualB_local T K upper q₀ R₀ x₀ Z =
      f (0 + w_mix) - ∑ i ∈ Finset.range (K + 1),
        iteratedDeriv i f 0 * w_mix ^ i / (i.factorial : ℂ) := by
    unfold normalResidualB_local truncatedResidualB_local
    dsimp only [f]
    rw [hstate_eq, zero_add]
    ring
  rw [hdiff_eq]
  exact htay

private lemma analyticOnNhd_truncatedTransform_w_parts_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q₀ R₀ : ℝ}
    (hq₀ : T.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀) {x₀ : AdditiveBPoint S}
    (hu₀_ball : x₀.2 ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius)
    (hdom_ball : ∀ w' ∈ Metric.closedBall x₀.1.2.1 (T.geometry.tilt / 64),
      ∀ u' ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius,
        ((x₀.1.1, w', x₀.1.2.2), u') ∈ additiveBParameterDomain T.geometry S
          T.profileRadius T.parameterRadius T.stateRadius upper q₀ R₀) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ComplexSpace (S.left.count + S.right.count) =>
        truncatedTransform T K upper q₀ R₀ ((x₀.1.1, p.1, x₀.1.2.2), x₀.2)
          (fastLeftPart_local S p.2) (fastRightPart_local S p.2))
      (Metric.ball x₀.1.2.1 (T.geometry.tilt / 64) ×ˢ
        Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius) := by
  intro p₀ ⟨hw', hZ⟩
  have hZ_lt : ‖p₀.2‖ < T.fastRadius := mem_ball_zero_iff.mp hZ
  obtain ⟨hEL, hHR⟩ := norm_fastParts_le_local S p₀.2
  let g : ℂ × ComplexSpace (S.left.count + S.right.count) →
      AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count :=
    fun p => (((x₀.1.1, p.1, x₀.1.2.2), x₀.2),
      fastLeftPart_local S p.2, fastRightPart_local S p.2)
  have hg : AnalyticAt ℂ g p₀ :=
    ((analyticAt_const.prod (analyticAt_fst.prod analyticAt_const)).prod analyticAt_const).prod
      ((analyticAt_fastLeftPart_local S analyticAt_snd).prod
        (analyticAt_fastRightPart_local S analyticAt_snd))
  have htr := truncatedTransform_analytic T K upper hq₀ hR₀ (g p₀)
    ⟨hdom_ball p₀.1 (Metric.ball_subset_closedBall hw') x₀.2 hu₀_ball,
      lt_of_le_of_lt hEL hZ_lt, lt_of_le_of_lt hHR hZ_lt⟩
  exact htr.comp hg

private lemma analyticOnNhd_truncatedTransform_u_parts_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q₀ R₀ r_u : ℝ}
    (hq₀ : T.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀) {x₀ : AdditiveBPoint S}
    (hdom_u : ∀ u' ∈ Metric.ball x₀.2 r_u,
      (x₀.1, u') ∈ additiveBParameterDomain T.geometry S
        T.profileRadius T.parameterRadius T.stateRadius upper q₀ R₀) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ComplexSpace (S.left.count + S.right.count) =>
        truncatedTransform T K upper q₀ R₀ (x₀.1, p.1)
          (fastLeftPart_local S p.2) (fastRightPart_local S p.2))
      (Metric.ball x₀.2 r_u ×ˢ
        Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius) := by
  intro p₀ ⟨hu', hZ⟩
  have hZ_lt : ‖p₀.2‖ < T.fastRadius := mem_ball_zero_iff.mp hZ
  obtain ⟨hEL, hHR⟩ := norm_fastParts_le_local S p₀.2
  let g : ℂ × ComplexSpace (S.left.count + S.right.count) →
      AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count :=
    fun p => ((x₀.1, p.1), fastLeftPart_local S p.2, fastRightPart_local S p.2)
  have hg : AnalyticAt ℂ g p₀ :=
    (analyticAt_const.prod analyticAt_fst).prod
      ((analyticAt_fastLeftPart_local S analyticAt_snd).prod
        (analyticAt_fastRightPart_local S analyticAt_snd))
  have htr := truncatedTransform_analytic T K upper hq₀ hR₀ (g p₀)
    ⟨hdom_u p₀.1 hu', lt_of_le_of_lt hEL hZ_lt, lt_of_le_of_lt hHR hZ_lt⟩
  exact htr.comp hg

private lemma analyticOnNhd_truncatedTransform_scale_parts_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q₀ R₀ : ℝ}
    (hq₀ : T.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀) {x₀ : AdditiveBPoint S}
    (hx₀ : x₀ ∈ additiveBParameterDomain T.geometry S
      T.profileRadius T.parameterRadius T.stateRadius upper q₀ R₀)
    (hw1 : 1 ≤ ‖x₀.1.2.1‖) :
    AnalyticOnNhd ℂ
      (fun p : ℂ × ComplexSpace (S.left.count + S.right.count) =>
        truncatedTransform T K upper q₀ R₀ x₀
          (fastLeftPart_local S (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ p.1 p.2))
          (fastRightPart_local S (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ p.1 p.2)))
      (Metric.ball (0 : ℂ) (lateralFlowStepRadius_local S) ×ˢ
        Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) (T.fastRadius / 2)) := by
  obtain ⟨_, hscale_le⟩ := norm_lateralFlowScale_le_local T upper hq₀ hR₀ hx₀ hw1
  have hφ_an := analyticOnNhd_truncatedTransform_parts_local T K upper hq₀ hR₀ hx₀
  intro p₀ ⟨hs, hZ⟩
  have hZ_lt : ‖p₀.2‖ < T.fastRadius / 2 := mem_ball_zero_iff.mp hZ
  have hsc_lt : ‖lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ p₀.1 p₀.2‖ < T.fastRadius :=
    lt_of_le_of_lt (hscale_le p₀.1 hs p₀.2) (by linarith)
  let h_sc : ℂ × ComplexSpace (S.left.count + S.right.count) →
      ComplexSpace (S.left.count + S.right.count) :=
    fun p => lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ p.1 p.2
  have hh_sc : AnalyticAt ℂ h_sc p₀ := by
    apply AnalyticAt.pi
    intro k
    unfold lateralFlowScale_local
    exact ((analyticAt_const.mul analyticAt_fst).cexp).mul
      ((analyticAt_complexCoord_local k p₀.2).comp analyticAt_snd)
  exact (hφ_an (h_sc p₀) (mem_ball_zero_iff.mpr hsc_lt)).comp hh_sc

set_option maxHeartbeats 400000 in
private lemma normalResidualB_coefficients_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q₀ R₀ : ℝ}
    (hq₀ : T.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀) {x₀ : AdditiveBPoint S}
    (hu₀ : ‖x₀.2 - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 2)
    (hw1 : 1 ≤ ‖x₀.1.2.1‖)
    (hdom_ball : ∀ w' ∈ Metric.closedBall x₀.1.2.1 (T.geometry.tilt / 64),
      ∀ u' ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius,
        ((x₀.1.1, w', x₀.1.2.2), u') ∈ additiveBParameterDomain T.geometry S
          T.profileRadius T.parameterRadius T.stateRadius upper q₀ R₀) :
    ∃ ρ_res : ℝ, 0 < ρ_res ∧
      AnalyticOnNhd ℂ (normalResidualB_local T K upper q₀ R₀ x₀) (Metric.ball 0 ρ_res) ∧
      ∀ μ : AdditiveFastIndex S,
        Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K μ →
        Hilbert16.OneRateLayers.multiTaylorCoefficient
          (normalResidualB_local T K upper q₀ R₀ x₀) μ = 0 := by
  have hr_w : 0 < T.geometry.tilt / 64 := div_pos T.geometry.tilt_positive (by norm_num)
  have hu₀_ball : x₀.2 ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius := by
    rw [Metric.mem_ball, dist_eq_norm]
    linarith [T.stateRadius_positive]
  have hx₀ : x₀ ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q₀ R₀ := by
    simpa using hdom_ball x₀.1.2.1 (Metric.mem_closedBall_self hr_w.le) x₀.2 hu₀_ball
  obtain ⟨hφ0, _, _, hφ_co, _, hdr_co⟩ :=
    truncatedTransform_drift_mixed_coefficients_local T K upper hq₀ hR₀ hx₀
  obtain ⟨_, _, hF_an⟩ := additiveBFieldValue_state_slice_analytic_local T upper hq₀ hR₀ hx₀ hu₀
  let φ_trunc : ComplexSpace (S.left.count + S.right.count) → ℂ := fun Z =>
    truncatedTransform T K upper q₀ R₀ x₀ (fastLeftPart_local S Z) (fastRightPart_local S Z)
  have hφ_an : AnalyticOnNhd ℂ φ_trunc (Metric.ball 0 T.fastRadius) :=
    analyticOnNhd_truncatedTransform_parts_local T K upper hq₀ hR₀ hx₀
  have hφ0_z : φ_trunc 0 = 0 := by
    change truncatedTransform T K upper q₀ R₀ x₀ 0 0 = 0
    exact hφ0
  -- Term 1: Field composition
  let r_F : ℝ := min T.fastRadius (S.stateRadius / 2)
  have hr_F : 0 < r_F := lt_min T.fastRadius_positive (half_pos S.stateRadius_positive)
  obtain ⟨δ_t, hδ_t, hδ_φ⟩ := Metric.continuousAt_iff.mp
    (hφ_an 0 (Metric.mem_ball_self T.fastRadius_positive)).continuousAt r_F hr_F
  let ρ₁ : ℝ := min δ_t r_F
  have hρ₁ : 0 < ρ₁ := lt_min hδ_t hr_F
  let A_term : ComplexSpace (S.left.count + S.right.count) → ℂ := fun Z =>
    additiveBFieldValue T.geometry S upper q₀ R₀ x₀ Z (x₀.2 + φ_trunc Z)
  let F_field : ComplexSpace (S.left.count + S.right.count + 1) → ℂ := fun y =>
    additiveBFieldValue T.geometry S upper q₀ R₀ x₀
      (fun i => y (Fin.castAdd 1 i))
      (x₀.2 + y (Fin.last (S.left.count + S.right.count)))
  have hA_eq_snoc : A_term =
      fun Z : ComplexSpace (S.left.count + S.right.count) =>
        F_field (Fin.snoc (α := fun _ => ℂ) Z (φ_trunc Z)) := by
    funext Z
    dsimp [A_term, F_field]
    have hcs : ∀ i : Fin (S.left.count + S.right.count), Fin.castAdd 1 i = Fin.castSucc i :=
      fun _ => rfl
    have h1 : (fun i => (Fin.snoc (α := fun _ => ℂ) Z (φ_trunc Z)) (Fin.castAdd 1 i)) = Z := by
      funext i; rw [hcs, Fin.snoc_castSucc]
    rw [h1, Fin.snoc_last]
  have hA_an : AnalyticOnNhd ℂ A_term (Metric.ball 0 ρ₁) := by
    rw [hA_eq_snoc]
    intro Z hZ
    have hZ_lt : ‖Z‖ < ρ₁ := mem_ball_zero_iff.mp hZ
    have hZ_δ : dist Z 0 < δ_t := by
      rw [dist_zero_right]; exact lt_of_lt_of_le hZ_lt (min_le_left _ _)
    have hφ_lt : ‖φ_trunc Z‖ < r_F := by
      have h := hδ_φ hZ_δ; rwa [hφ0_z, dist_zero_right] at h
    have hZ_min : ‖Z‖ < r_F := lt_of_lt_of_le hZ_lt (min_le_right _ _)
    have hsnoc_mem : Fin.snoc (α := fun _ => ℂ) Z (φ_trunc Z) ∈
        Metric.ball (0 : ComplexSpace (S.left.count + S.right.count + 1)) r_F := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr_F]
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]; exact hφ_lt
      · rw [Fin.snoc_castSucc]; exact lt_of_le_of_lt (norm_le_pi_norm Z j) hZ_min
    have hsnoc_an : AnalyticAt ℂ
        (fun Y : ComplexSpace (S.left.count + S.right.count) =>
          Fin.snoc (α := fun _ => ℂ) Y (φ_trunc Y)) Z := by
      apply AnalyticAt.pi
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hφ_an Z (mem_ball_zero_iff.mpr (hZ_min.trans_le (min_le_left _ _)))
      · simpa using analyticAt_complexCoord_local j Z
    exact (hF_an _ hsnoc_mem).comp_of_eq hsnoc_an rfl
  have hA_co : ∀ μ : AdditiveFastIndex S,
      Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K μ →
      Hilbert16.OneRateLayers.multiTaylorCoefficient A_term μ =
        additiveBCompositionCoefficient T.geometry S upper q₀ R₀
          (T.transformCoefficient upper q₀ R₀) μ x₀ := by
    intro μ hμ_ret
    rw [hA_eq_snoc, multiTaylorCoefficient_comp_snoc_local hr_F hF_an
      (hφ_an.mono (Metric.ball_subset_ball (min_le_left _ _))) hφ0_z
      (additiveFastDegree μ) μ le_rfl]
    have hF_tay : Hilbert16.OneRateLayers.multiTaylorCoefficient F_field =
        additiveBFieldTaylor T.geometry S upper q₀ R₀ x₀ :=
      (additiveBFieldTaylor_eq_multiTaylorCoefficient_local T.geometry S upper q₀ R₀ x₀).symm
    rw [hF_tay]
    refine eval₂_snocSubst_congr_of_le_local _ fun a ha => ?_
    rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
      Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
    split_ifs with hdeg
    · let ν : AdditiveFastIndex S := fun k => a k
      have hν_le : ν ≤ μ := fun k => ha k
      have hν_ret : Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K ν :=
        Hilbert16.OneRateLayers.chargeRetained_of_le (dummyLayerSpec_local S) K hν_le hμ_ret
      change Hilbert16.OneRateLayers.multiTaylorCoefficient φ_trunc ν =
        T.transformCoefficient upper q₀ R₀ ν x₀
      rw [hφ_co ν]
      simp only [hν_ret, ↓reduceIte]
    · rfl
  -- Term 2: Truncated drift
  let B_term : ComplexSpace (S.left.count + S.right.count) → ℂ := fun Z =>
    truncatedDrift T K upper q₀ R₀ x₀ (fastLeftPart_local S Z) (fastRightPart_local S Z)
  have hB_an : AnalyticOnNhd ℂ B_term (Metric.ball 0 T.fastRadius) :=
    analyticOnNhd_truncatedDrift_parts_local T K upper hq₀ hR₀ hx₀
  -- Term 3: Endpoint w-derivative
  let C_term : ComplexSpace (S.left.count + S.right.count) → ℂ := fun Z =>
    deriv (fun w => truncatedTransform T K upper q₀ R₀ ((x₀.1.1, w, x₀.1.2.2), x₀.2)
      (fastLeftPart_local S Z) (fastRightPart_local S Z)) x₀.1.2.1
  let F_w : ℂ × ComplexSpace (S.left.count + S.right.count) → ℂ := fun p =>
    truncatedTransform T K upper q₀ R₀ ((x₀.1.1, p.1, x₀.1.2.2), x₀.2)
      (fastLeftPart_local S p.2) (fastRightPart_local S p.2)
  have hFw_an : AnalyticOnNhd ℂ F_w
      (Metric.ball x₀.1.2.1 (T.geometry.tilt / 64) ×ˢ
        Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius) :=
    analyticOnNhd_truncatedTransform_w_parts_local T K upper hq₀ hR₀ hu₀_ball hdom_ball
  obtain ⟨hC_an, hC_co_raw⟩ :=
    Hilbert16.OneRateLayers.multiTaylorCoefficient_deriv_param hr_w T.fastRadius_positive hFw_an
  have hC_co : ∀ μ : AdditiveFastIndex S,
      Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K μ →
      Hilbert16.OneRateLayers.multiTaylorCoefficient C_term μ =
        deriv (fun w => T.transformCoefficient upper q₀ R₀ μ ((x₀.1.1, w, x₀.1.2.2), x₀.2))
          x₀.1.2.1 := by
    intro μ hμ_ret
    change Hilbert16.OneRateLayers.multiTaylorCoefficient
      (fun Z => deriv (fun w => F_w (w, Z)) x₀.1.2.1) μ = _
    rw [hC_co_raw μ]
    have hev : (fun w => Hilbert16.OneRateLayers.multiTaylorCoefficient (fun Z => F_w (w, Z)) μ) =ᶠ[
        nhds x₀.1.2.1]
        (fun w => T.transformCoefficient upper q₀ R₀ μ ((x₀.1.1, w, x₀.1.2.2), x₀.2)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_w)] with w hw
      have hco_w := (truncatedTransform_drift_mixed_coefficients_local T K upper hq₀ hR₀
        (hdom_ball w (Metric.ball_subset_closedBall hw) x₀.2 hu₀_ball)).2.2.2.1 μ
      simpa [F_w, hμ_ret] using hco_w
    exact hev.deriv_eq
  -- Term 4: State u-derivative times drift
  let r_u : ℝ := 3 / 8 * T.stateRadius
  have hr_u : 0 < r_u := by dsimp [r_u]; positivity [T.stateRadius_positive]
  have hu_sub : ∀ u' ∈ Metric.ball x₀.2 r_u, u' ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius := by
    intro u' hu'
    have hu'_lt : ‖u' - x₀.2‖ < 3 / 8 * T.stateRadius := by
      simpa [Metric.mem_ball, dist_eq_norm, r_u] using hu'
    rw [Metric.mem_ball, dist_eq_norm]
    have hrew : u' - (S.stateCenter : ℂ) = (u' - x₀.2) + (x₀.2 - (S.stateCenter : ℂ)) := by ring
    rw [hrew]
    have htri := norm_add_le (u' - x₀.2) (x₀.2 - (S.stateCenter : ℂ))
    linarith [T.stateRadius_positive]
  let G_term : ComplexSpace (S.left.count + S.right.count) → ℂ := fun Z =>
    deriv (fun u => truncatedTransform T K upper q₀ R₀ (x₀.1, u)
      (fastLeftPart_local S Z) (fastRightPart_local S Z)) x₀.2
  let F_u : ℂ × ComplexSpace (S.left.count + S.right.count) → ℂ := fun p =>
    truncatedTransform T K upper q₀ R₀ (x₀.1, p.1)
      (fastLeftPart_local S p.2) (fastRightPart_local S p.2)
  have hFu_an : AnalyticOnNhd ℂ F_u
      (Metric.ball x₀.2 r_u ×ˢ
        Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius) :=
    analyticOnNhd_truncatedTransform_u_parts_local T K upper hq₀ hR₀ fun u' hu' => by
      simpa using hdom_ball x₀.1.2.1 (Metric.mem_closedBall_self hr_w.le) u' (hu_sub u' hu')
  obtain ⟨hG_an, hG_co_raw⟩ :=
    Hilbert16.OneRateLayers.multiTaylorCoefficient_deriv_param hr_u T.fastRadius_positive hFu_an
  have hG_co : ∀ ν : AdditiveFastIndex S,
      Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K ν →
      Hilbert16.OneRateLayers.multiTaylorCoefficient G_term ν =
        deriv (fun u => T.transformCoefficient upper q₀ R₀ ν (x₀.1, u)) x₀.2 := by
    intro ν hν_ret
    change Hilbert16.OneRateLayers.multiTaylorCoefficient
      (fun Z => deriv (fun u => F_u (u, Z)) x₀.2) ν = _
    rw [hG_co_raw ν]
    have hev : (fun u => Hilbert16.OneRateLayers.multiTaylorCoefficient (fun Z => F_u (u, Z)) ν) =ᶠ[
        nhds x₀.2]
        (fun u => T.transformCoefficient upper q₀ R₀ ν (x₀.1, u)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_u)] with u hu
      have hx_u : (x₀.1, u) ∈ additiveBParameterDomain T.geometry S T.profileRadius
          T.parameterRadius T.stateRadius upper q₀ R₀ := by
        simpa using hdom_ball x₀.1.2.1 (Metric.mem_closedBall_self hr_w.le) u (hu_sub u hu)
      have hco_u := (truncatedTransform_drift_mixed_coefficients_local T K upper hq₀ hR₀ hx_u).2.2.2.1 ν
      simpa [F_u, hν_ret] using hco_u
    exact hev.deriv_eq
  let D_term : ComplexSpace (S.left.count + S.right.count) → ℂ := fun Z => G_term Z * B_term Z
  have hD_an : AnalyticOnNhd ℂ D_term (Metric.ball 0 T.fastRadius) := hG_an.mul hB_an
  have hD_co : ∀ μ : AdditiveFastIndex S,
      Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K μ →
      Hilbert16.OneRateLayers.multiTaylorCoefficient D_term μ =
        additiveBDriftProduct S (T.transformCoefficient upper q₀ R₀)
          (T.driftCoefficient upper q₀ R₀) μ x₀ := by
    intro μ hμ_ret
    rw [Hilbert16.OneRateLayers.multiTaylorCoefficient_mul T.fastRadius_positive hG_an hB_an
      (additiveFastDegree μ) μ le_rfl]
    unfold additiveBDriftProduct
    refine Hilbert16.OneRateLayers.coeff_mul_congr_of_le (fun a ha => ?_) (fun b hb => ?_)
    · rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
        Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
      split_ifs with hdeg
      · let ν : AdditiveFastIndex S := fun k => a k
        have hν_ret : Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K ν :=
          Hilbert16.OneRateLayers.chargeRetained_of_le (dummyLayerSpec_local S) K
            (fun k => ha k) hμ_ret
        exact hG_co ν hν_ret
      · rfl
    · rw [Hilbert16.OneRateLayers.finiteFastPolynomial_coeff,
        Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
      split_ifs with hdeg
      · let ν : AdditiveFastIndex S := fun k => b k
        have hν_ret : Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K ν :=
          Hilbert16.OneRateLayers.chargeRetained_of_le (dummyLayerSpec_local S) K
            (fun k => hb k) hμ_ret
        change Hilbert16.OneRateLayers.multiTaylorCoefficient B_term ν =
          T.driftCoefficient upper q₀ R₀ ν x₀
        rw [hdr_co ν]
        simp only [hν_ret, ↓reduceIte]
      · rfl
  -- Term 5: Lateral flow scale s-derivative
  let r_s : ℝ := lateralFlowStepRadius_local S
  have hr_s : 0 < r_s := lateralFlowStepRadius_pos_local S
  obtain ⟨_, hscale_le⟩ := norm_lateralFlowScale_le_local T upper hq₀ hR₀ hx₀ hw1
  let E_term : ComplexSpace (S.left.count + S.right.count) → ℂ := fun Z =>
    deriv (fun s => φ_trunc (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ s Z)) 0
  let F_s : ℂ × ComplexSpace (S.left.count + S.right.count) → ℂ := fun p =>
    φ_trunc (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ p.1 p.2)
  have hFs_an : AnalyticOnNhd ℂ F_s
      (Metric.ball (0 : ℂ) r_s ×ˢ
        Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) (T.fastRadius / 2)) :=
    analyticOnNhd_truncatedTransform_scale_parts_local T K upper hq₀ hR₀ hx₀ hw1
  obtain ⟨hE_an, hE_co_raw⟩ :=
    Hilbert16.OneRateLayers.multiTaylorCoefficient_deriv_param hr_s
      (half_pos T.fastRadius_positive) hFs_an
  have hE_co : ∀ μ : AdditiveFastIndex S,
      Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K μ →
      Hilbert16.OneRateLayers.multiTaylorCoefficient E_term μ =
        (((additiveImbalance S μ : ℂ) *
          (1 + lateralSlowProfiles T.geometry S.slow upper q₀ R₀ x₀.1 (Fin.last S.slow.count)) +
          (additiveFastPower S μ : ℂ) / x₀.1.2.1) *
          T.transformCoefficient upper q₀ R₀ μ x₀) := by
    intro μ hμ_ret
    let c_diag : ℂ :=
      (additiveImbalance S μ : ℂ) *
        (1 + lateralSlowProfiles T.geometry S.slow upper q₀ R₀ x₀.1 (Fin.last S.slow.count)) +
        (additiveFastPower S μ : ℂ) / x₀.1.2.1
    change Hilbert16.OneRateLayers.multiTaylorCoefficient
      (fun Z => deriv (fun s => F_s (s, Z)) 0) μ = c_diag * T.transformCoefficient upper q₀ R₀ μ x₀
    rw [hE_co_raw μ]
    have hev : (fun s => Hilbert16.OneRateLayers.multiTaylorCoefficient (fun Z => F_s (s, Z)) μ) =ᶠ[
        nhds (0 : ℂ)]
        (fun s => Complex.exp (c_diag * s) * T.transformCoefficient upper q₀ R₀ μ x₀) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_s)] with s hs
      have hc_map : ∀ X : ComplexSpace (S.left.count + S.right.count),
          ‖X‖ < T.fastRadius / 2 →
          ‖(fun k => Complex.exp (lateralFlowRate_local T.geometry S upper q₀ R₀ x₀ k * s) * X k)‖ <
            T.fastRadius :=
        fun X hX => lt_of_le_of_lt (hscale_le s hs X) (by linarith)
      have hsc_co := Hilbert16.OneRateLayers.multiTaylorCoefficient_comp_scale
        (half_pos T.fastRadius_positive) hφ_an
        (fun k => Complex.exp (lateralFlowRate_local T.geometry S upper q₀ R₀ x₀ k * s))
        hc_map μ
      change Hilbert16.OneRateLayers.multiTaylorCoefficient
        (fun X => φ_trunc fun k =>
          Complex.exp (lateralFlowRate_local T.geometry S upper q₀ R₀ x₀ k * s) * X k) μ = _
      rw [hsc_co, prod_lateralFlowScale_pow_local, hφ_co μ]
      simp only [hμ_ret, ↓reduceIte]
      rfl
    rw [hev.deriv_eq]
    have hd_exp : HasDerivAt
        (fun s : ℂ => Complex.exp (c_diag * s) * T.transformCoefficient upper q₀ R₀ μ x₀)
        (c_diag * T.transformCoefficient upper q₀ R₀ μ x₀) 0 := by
      have h1 : HasDerivAt (fun s : ℂ => c_diag * s) c_diag 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul c_diag
      have h2 := h1.cexp.mul_const (T.transformCoefficient upper q₀ R₀ μ x₀)
      simpa using h2
    exact hd_exp.deriv
  -- Combine all 5 terms on ρ_res := min ρ₁ (T.fastRadius / 2)
  let ρ_res : ℝ := min ρ₁ (T.fastRadius / 2)
  have hρ_res : 0 < ρ_res := lt_min hρ₁ (half_pos T.fastRadius_positive)
  have hsub_ρ₁ : Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) ρ_res ⊆
      Metric.ball 0 ρ₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hsub_fast2 : Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) ρ_res ⊆
      Metric.ball 0 (T.fastRadius / 2) := Metric.ball_subset_ball (min_le_right _ _)
  have hsub_fast : Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) ρ_res ⊆
      Metric.ball 0 T.fastRadius :=
    hsub_fast2.trans (Metric.ball_subset_ball (half_le_self T.fastRadius_positive.le))
  have hres_eq : normalResidualB_local T K upper q₀ R₀ x₀ =
      fun Z => (((A_term Z - B_term Z) - C_term Z) - D_term Z) - E_term Z := by
    funext Z; rfl
  have hA_r := hA_an.mono hsub_ρ₁
  have hB_r := hB_an.mono hsub_fast
  have hC_r := hC_an.mono hsub_fast
  have hD_r := hD_an.mono hsub_fast
  have hE_r := hE_an.mono hsub_fast2
  have hAB_r : AnalyticOnNhd ℂ (fun Z => A_term Z - B_term Z) (Metric.ball 0 ρ_res) :=
    hA_r.sub hB_r
  have hABC_r : AnalyticOnNhd ℂ (fun Z => (A_term Z - B_term Z) - C_term Z) (Metric.ball 0 ρ_res) :=
    hAB_r.sub hC_r
  have hABCD_r : AnalyticOnNhd ℂ (fun Z => ((A_term Z - B_term Z) - C_term Z) - D_term Z)
      (Metric.ball 0 ρ_res) :=
    hABC_r.sub hD_r
  have hres_an : AnalyticOnNhd ℂ (normalResidualB_local T K upper q₀ R₀ x₀)
      (Metric.ball 0 ρ_res) := by
    rw [hres_eq]; exact hABCD_r.sub hE_r
  refine ⟨ρ_res, hρ_res, hres_an, fun μ hμ_ret => ?_⟩
  rw [hres_eq,
    Hilbert16.OneRateLayers.multiTaylorCoefficient_sub hρ_res hABCD_r hE_r μ,
    Hilbert16.OneRateLayers.multiTaylorCoefficient_sub hρ_res hABC_r hD_r μ,
    Hilbert16.OneRateLayers.multiTaylorCoefficient_sub hρ_res hAB_r hC_r μ,
    Hilbert16.OneRateLayers.multiTaylorCoefficient_sub hρ_res hA_r hB_r μ,
    hA_co μ hμ_ret, hdr_co μ, hC_co μ hμ_ret, hD_co μ hμ_ret, hE_co μ hμ_ret]
  simp only [hμ_ret, ↓reduceIte]
  by_cases himb : additiveImbalance S μ = 0
  · have hdr_eq : T.driftCoefficient upper q₀ R₀ μ x₀ =
        additiveBCompositionCoefficient T.geometry S upper q₀ R₀
          (T.transformCoefficient upper q₀ R₀) μ x₀ := by
      rw [T.drift_equation upper q₀ R₀ μ x₀ hq₀ hR₀ hx₀]
      simp only [himb, ↓reduceIte]
    have hCw0 : (fun w => T.transformCoefficient upper q₀ R₀ μ ((x₀.1.1, w, x₀.1.2.2), x₀.2)) =
        fun _ => 0 :=
      funext fun w => T.transform_balanced upper q₀ R₀ μ _ himb
    have hD0 := additiveBDriftProduct_eq_zero_of_balanced_local T upper q₀ R₀ x₀ himb
    have ht0 := T.transform_balanced upper q₀ R₀ μ x₀ himb
    rw [hdr_eq, hCw0, deriv_const, hD0, ht0]
    ring
  · have hdr0 : T.driftCoefficient upper q₀ R₀ μ x₀ = 0 :=
      T.drift_support upper q₀ R₀ μ x₀ (Or.inr himb)
    have hteq := (T.transform_equation upper q₀ R₀ μ x₀ hq₀ hR₀ himb hx₀).deriv
    rw [hdr0, hteq]
    ring

set_option maxHeartbeats 400000 in
private lemma truncatedResidualB_analytic_and_bound_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q₀ R₀ : ℝ}
    (hq₀ : T.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀) {x₀ : AdditiveBPoint S}
    (hu₀ : ‖x₀.2 - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 2)
    (hw1 : 1 ≤ ‖x₀.1.2.1‖)
    (hdom_ball : ∀ w' ∈ Metric.closedBall x₀.1.2.1 (T.geometry.tilt / 64),
      ∀ u' ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius,
        ((x₀.1.1, w', x₀.1.2.2), u') ∈ additiveBParameterDomain T.geometry S
          T.profileRadius T.parameterRadius T.stateRadius upper q₀ R₀) :
    AnalyticOnNhd ℂ (truncatedResidualB_local T K upper q₀ R₀ x₀)
      (Metric.ball 0 (T.fastRadius / 2)) ∧
    ∀ Z ∈ Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) (T.fastRadius / 2),
      ‖truncatedResidualB_local T K upper q₀ R₀ x₀ Z‖ ≤
        truncatedResidualMajorantConst_local T K := by
  have hr_w : 0 < T.geometry.tilt / 64 := div_pos T.geometry.tilt_positive (by norm_num)
  have hu₀_ball : x₀.2 ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith [T.stateRadius_positive]
  have hx₀ : x₀ ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q₀ R₀ := by
    simpa using hdom_ball x₀.1.2.1 (Metric.mem_closedBall_self hr_w.le) x₀.2 hu₀_ball
  obtain ⟨_, htrunc_bd, hdrift_bd, _, _, _⟩ :=
    truncatedTransform_drift_mixed_coefficients_local T K upper hq₀ hR₀ hx₀
  obtain ⟨hf_bd, hf_an, _⟩ := additiveBFieldValue_state_slice_analytic_local T upper hq₀ hR₀ hx₀ hu₀
  -- Analyticity of the 5 terms on Metric.ball 0 (T.fastRadius / 2)
  have hmix_an : AnalyticOnNhd ℂ
      (fun Z => mixedTransform T K upper q₀ R₀ x₀
        (fastLeftPart_local S Z) (fastRightPart_local S Z))
      (Metric.ball 0 T.fastRadius) := by
    have hfun : (fun Z => mixedTransform T K upper q₀ R₀ x₀
        (fastLeftPart_local S Z) (fastRightPart_local S Z)) =
        fun Z => truncatedTransform T K upper q₀ R₀ x₀
          (fastLeftPart_local S Z) (fastRightPart_local S Z) -
          truncatedTransform T 0 upper q₀ R₀ x₀
          (fastLeftPart_local S Z) (fastRightPart_local S Z) :=
      funext fun Z => mixedTransform_eq_sub_zero T K upper q₀ R₀ x₀ _ _
    rw [hfun]
    exact (analyticOnNhd_truncatedTransform_parts_local T K upper hq₀ hR₀ hx₀).sub
      (analyticOnNhd_truncatedTransform_parts_local T 0 upper hq₀ hR₀ hx₀)
  have hT1_an : AnalyticOnNhd ℂ
      (fun Z : ComplexSpace (S.left.count + S.right.count) =>
        ∑ i ∈ Finset.range (K + 1),
          iteratedDeriv i (fun ζ : ℂ => additiveBFieldValue T.geometry S upper q₀ R₀ x₀ Z
            (pureTransformedState_local T upper q₀ R₀ x₀ Z + ζ)) 0 *
            mixedTransform T K upper q₀ R₀ x₀
              (fastLeftPart_local S Z) (fastRightPart_local S Z) ^ i / (i.factorial : ℂ))
      (Metric.ball 0 T.fastRadius) := by
    intro Z hZ
    refine analyticAt_finset_sum _ fun i _ => ?_
    have hO_open : IsOpen (Metric.ball (0 : ℂ) (3 / 4 * S.stateRadius) ×ˢ
        Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius) :=
      Metric.isOpen_ball.prod Metric.isOpen_ball
    have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 4 * S.stateRadius) :=
      Metric.mem_ball_self (by positivity [S.stateRadius_positive])
    have hsl := slice_iteratedDeriv_analytic_local hO_open hf_an i Z ⟨h0_mem, hZ⟩
    have hm := (hmix_an Z hZ).pow i
    have hrew : (fun Y : ComplexSpace (S.left.count + S.right.count) =>
        iteratedDeriv i (fun ζ : ℂ => additiveBFieldValue T.geometry S upper q₀ R₀ x₀ Y
          (pureTransformedState_local T upper q₀ R₀ x₀ Y + ζ)) 0 *
          mixedTransform T K upper q₀ R₀ x₀
            (fastLeftPart_local S Y) (fastRightPart_local S Y) ^ i / (i.factorial : ℂ)) =
        fun Y => (iteratedDeriv i (fun ζ : ℂ => additiveBFieldValue T.geometry S upper q₀ R₀ x₀ Y
          (pureTransformedState_local T upper q₀ R₀ x₀ Y + ζ)) 0 *
          mixedTransform T K upper q₀ R₀ x₀
            (fastLeftPart_local S Y) (fastRightPart_local S Y) ^ i) *
          ((i.factorial : ℂ)⁻¹) := by
      funext Y; rw [div_eq_mul_inv]
    rw [hrew]
    exact (hsl.mul hm).mul analyticAt_const
  have hB_an : AnalyticOnNhd ℂ
      (fun Z => truncatedDrift T K upper q₀ R₀ x₀
        (fastLeftPart_local S Z) (fastRightPart_local S Z))
      (Metric.ball 0 T.fastRadius) :=
    analyticOnNhd_truncatedDrift_parts_local T K upper hq₀ hR₀ hx₀
  let F_w : ℂ × ComplexSpace (S.left.count + S.right.count) → ℂ := fun p =>
    truncatedTransform T K upper q₀ R₀ ((x₀.1.1, p.1, x₀.1.2.2), x₀.2)
      (fastLeftPart_local S p.2) (fastRightPart_local S p.2)
  have hFw_an : AnalyticOnNhd ℂ F_w
      (Metric.ball x₀.1.2.1 (T.geometry.tilt / 64) ×ˢ
        Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius) :=
    analyticOnNhd_truncatedTransform_w_parts_local T K upper hq₀ hR₀ hu₀_ball hdom_ball
  have hC_an :=
    (Hilbert16.OneRateLayers.multiTaylorCoefficient_deriv_param hr_w T.fastRadius_positive hFw_an).1
  let r_u : ℝ := 3 / 8 * T.stateRadius
  have hr_u : 0 < r_u := by dsimp [r_u]; positivity [T.stateRadius_positive]
  have hu_sub : ∀ u' ∈ Metric.ball x₀.2 r_u, u' ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius := by
    intro u' hu'
    have hu'_lt : ‖u' - x₀.2‖ < 3 / 8 * T.stateRadius := by
      simpa [Metric.mem_ball, dist_eq_norm, r_u] using hu'
    rw [Metric.mem_ball, dist_eq_norm]
    have hrew : u' - (S.stateCenter : ℂ) = (u' - x₀.2) + (x₀.2 - (S.stateCenter : ℂ)) := by ring
    rw [hrew]
    have htri := norm_add_le (u' - x₀.2) (x₀.2 - (S.stateCenter : ℂ))
    linarith [T.stateRadius_positive]
  let F_u : ℂ × ComplexSpace (S.left.count + S.right.count) → ℂ := fun p =>
    truncatedTransform T K upper q₀ R₀ (x₀.1, p.1)
      (fastLeftPart_local S p.2) (fastRightPart_local S p.2)
  have hFu_an : AnalyticOnNhd ℂ F_u
      (Metric.ball x₀.2 r_u ×ˢ
        Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius) :=
    analyticOnNhd_truncatedTransform_u_parts_local T K upper hq₀ hR₀ fun u' hu' => by
      simpa using hdom_ball x₀.1.2.1 (Metric.mem_closedBall_self hr_w.le) u' (hu_sub u' hu')
  have hG_an :=
    (Hilbert16.OneRateLayers.multiTaylorCoefficient_deriv_param hr_u T.fastRadius_positive hFu_an).1
  obtain ⟨_, hscale_le⟩ := norm_lateralFlowScale_le_local T upper hq₀ hR₀ hx₀ hw1
  let F_s : ℂ × ComplexSpace (S.left.count + S.right.count) → ℂ := fun p =>
    truncatedTransform T K upper q₀ R₀ x₀
      (fastLeftPart_local S (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ p.1 p.2))
      (fastRightPart_local S (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ p.1 p.2))
  have hFs_an : AnalyticOnNhd ℂ F_s
      (Metric.ball (0 : ℂ) (lateralFlowStepRadius_local S) ×ˢ
        Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) (T.fastRadius / 2)) :=
    analyticOnNhd_truncatedTransform_scale_parts_local T K upper hq₀ hR₀ hx₀ hw1
  have hE_an := (Hilbert16.OneRateLayers.multiTaylorCoefficient_deriv_param
    (lateralFlowStepRadius_pos_local S) (half_pos T.fastRadius_positive) hFs_an).1
  have hsub_fast : Metric.ball (0 : ComplexSpace (S.left.count + S.right.count))
      (T.fastRadius / 2) ⊆ Metric.ball 0 T.fastRadius :=
    Metric.ball_subset_ball (half_le_self T.fastRadius_positive.le)
  have htr_an : AnalyticOnNhd ℂ (truncatedResidualB_local T K upper q₀ R₀ x₀)
      (Metric.ball 0 (T.fastRadius / 2)) :=
    ((((hT1_an.mono hsub_fast).sub (hB_an.mono hsub_fast)).sub (hC_an.mono hsub_fast)).sub
      ((hG_an.mono hsub_fast).mul (hB_an.mono hsub_fast))).sub hE_an
  refine ⟨htr_an, fun Z hZ => ?_⟩
  have hZ_full : Z ∈ Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius :=
    hsub_fast hZ
  have hZ_lt : ‖Z‖ < T.fastRadius := mem_ball_zero_iff.mp hZ_full
  obtain ⟨hEL, hHR⟩ := norm_fastParts_le_local S Z
  -- Bound Term 1
  have hbd1 : ‖∑ i ∈ Finset.range (K + 1),
        iteratedDeriv i (fun ζ : ℂ => additiveBFieldValue T.geometry S upper q₀ R₀ x₀ Z
          (pureTransformedState_local T upper q₀ R₀ x₀ Z + ζ)) 0 *
          mixedTransform T K upper q₀ R₀ x₀
            (fastLeftPart_local S Z) (fastRightPart_local S Z) ^ i / (i.factorial : ℂ)‖ ≤
      ∑ i ∈ Finset.range (K + 1),
        S.field.bound * (2 * mixedMajorantConst T K / S.stateRadius) ^ i := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    let r_st : ℝ := S.stateRadius / 2
    have hr_st : 0 < r_st := half_pos S.stateRadius_positive
    let f_st : ℂ → ℂ := fun ζ => additiveBFieldValue T.geometry S upper q₀ R₀ x₀ Z
      (pureTransformedState_local T upper q₀ R₀ x₀ Z + ζ)
    have hsub_st : closure (Metric.ball (0 : ℂ) r_st) ⊆
        Metric.ball (0 : ℂ) (3 / 4 * S.stateRadius) := by
      rw [closure_ball _ hr_st.ne']
      intro ζ hζ
      have hle : ‖ζ‖ ≤ r_st := by simpa [Metric.mem_closedBall] using hζ
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [r_st] at hle
      linarith [S.stateRadius_positive]
    have hf_diff : DiffContOnCl ℂ f_st (Metric.ball 0 r_st) :=
      ((show DifferentiableOn ℂ f_st (Metric.ball 0 (3 / 4 * S.stateRadius)) from
        fun ζ hζ => ((hf_an (ζ, Z) ⟨hζ, hZ_full⟩).comp_of_eq
          (analyticAt_id.prod analyticAt_const) rfl).differentiableAt.differentiableWithinAt).mono
        hsub_st).diffContOnCl
    have hsphere_st : ∀ ζ ∈ Metric.sphere (0 : ℂ) r_st, ‖f_st ζ‖ ≤ S.field.bound := by
      intro ζ hζ
      apply hf_bd ζ _ Z hZ_full
      apply hsub_st; rw [closure_ball _ hr_st.ne']; exact Metric.sphere_subset_closedBall hζ
    have hcauchy :=
      Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le i hr_st hf_diff hsphere_st
    have hmix_le := mixedTransform_norm_le_const_local T K upper hq₀ hR₀ hx₀
      (lt_of_le_of_lt hEL hZ_lt) (lt_of_le_of_lt hHR hZ_lt)
    have hfac_pos : 0 < (i.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast]
    calc ‖iteratedDeriv i f_st 0‖ *
            ‖mixedTransform T K upper q₀ R₀ x₀
              (fastLeftPart_local S Z) (fastRightPart_local S Z)‖ ^ i / (i.factorial : ℝ)
        ≤ ((i.factorial : ℝ) * S.field.bound / r_st ^ i) *
            (mixedMajorantConst T K) ^ i / (i.factorial : ℝ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul hcauchy (pow_le_pow_left₀ (norm_nonneg _) hmix_le i) (by positivity)
              (div_nonneg (mul_nonneg hfac_pos.le S.field.bound_positive.le)
                (pow_nonneg hr_st.le i)))
            hfac_pos.le
      _ = S.field.bound * (2 * mixedMajorantConst T K / S.stateRadius) ^ i := by
          dsimp [r_st]
          rw [div_pow, div_pow, mul_pow]
          have hS_pow_ne : S.stateRadius ^ i ≠ 0 := pow_ne_zero i S.stateRadius_positive.ne'
          have h2_pow_ne : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
          field_simp [hfac_pos.ne', hS_pow_ne, h2_pow_ne]
  -- Bound Term 2
  have hbd2 : ‖truncatedDrift T K upper q₀ R₀ x₀
      (fastLeftPart_local S Z) (fastRightPart_local S Z)‖ ≤ driftMajorantConst T K :=
    hdrift_bd Z hZ_full
  -- Bound Term 3 (Cauchy on sphere of radius tilt / 128)
  have hbd3 : ‖deriv (fun w => F_w (w, Z)) x₀.1.2.1‖ ≤
      128 * mixedMajorantConst T K / T.geometry.tilt := by
    let r_w2 : ℝ := T.geometry.tilt / 128
    have hr_w2 : 0 < r_w2 := div_pos T.geometry.tilt_positive (by norm_num)
    have hsub_w : closure (Metric.ball x₀.1.2.1 r_w2) ⊆
        Metric.ball x₀.1.2.1 (T.geometry.tilt / 64) := by
      rw [closure_ball _ hr_w2.ne']
      intro w' hw'
      rw [Metric.mem_closedBall] at hw'
      rw [Metric.mem_ball]
      dsimp [r_w2] at hw'
      linarith [T.geometry.tilt_positive]
    have hd_w : DiffContOnCl ℂ (fun w => F_w (w, Z)) (Metric.ball x₀.1.2.1 r_w2) :=
      ((show DifferentiableOn ℂ (fun w => F_w (w, Z)) (Metric.ball x₀.1.2.1 (T.geometry.tilt / 64)) from
        fun w' hw' => ((hFw_an (w', Z) ⟨hw', hZ_full⟩).comp_of_eq
          (analyticAt_id.prod analyticAt_const) rfl).differentiableAt.differentiableWithinAt).mono
        hsub_w).diffContOnCl
    have hsph_w : ∀ w' ∈ Metric.sphere x₀.1.2.1 r_w2, ‖F_w (w', Z)‖ ≤ mixedMajorantConst T K := by
      intro w' hw'
      have hw'_in : w' ∈ Metric.ball x₀.1.2.1 (T.geometry.tilt / 64) := by
        apply hsub_w; rw [closure_ball _ hr_w2.ne']; exact Metric.sphere_subset_closedBall hw'
      exact (truncatedTransform_drift_mixed_coefficients_local T K upper hq₀ hR₀
        (hdom_ball w' (Metric.ball_subset_closedBall hw'_in) x₀.2 hu₀_ball)).2.1 Z hZ_full
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_w2 hd_w hsph_w
    calc ‖deriv (fun w => F_w (w, Z)) x₀.1.2.1‖
        ≤ mixedMajorantConst T K / r_w2 := hc
      _ = 128 * mixedMajorantConst T K / T.geometry.tilt := by
          dsimp [r_w2]
          field_simp [T.geometry.tilt_positive.ne']
  -- Bound Term 4 (Cauchy on sphere of radius T.stateRadius / 4)
  have hbd4 : ‖deriv (fun u => F_u (u, Z)) x₀.2 *
      truncatedDrift T K upper q₀ R₀ x₀
        (fastLeftPart_local S Z) (fastRightPart_local S Z)‖ ≤
      (4 * mixedMajorantConst T K / T.stateRadius) * driftMajorantConst T K := by
    let r_u2 : ℝ := T.stateRadius / 4
    have hr_u2 : 0 < r_u2 := div_pos T.stateRadius_positive (by norm_num)
    have hsub_u : closure (Metric.ball x₀.2 r_u2) ⊆ Metric.ball x₀.2 r_u := by
      rw [closure_ball _ hr_u2.ne']
      intro u' hu'
      rw [Metric.mem_closedBall] at hu'
      rw [Metric.mem_ball]
      dsimp [r_u2, r_u] at hu' ⊢
      linarith [T.stateRadius_positive]
    have hd_u : DiffContOnCl ℂ (fun u => F_u (u, Z)) (Metric.ball x₀.2 r_u2) :=
      ((show DifferentiableOn ℂ (fun u => F_u (u, Z)) (Metric.ball x₀.2 r_u) from
        fun u' hu' => ((hFu_an (u', Z) ⟨hu', hZ_full⟩).comp_of_eq
          (analyticAt_id.prod analyticAt_const) rfl).differentiableAt.differentiableWithinAt).mono
        hsub_u).diffContOnCl
    have hsph_u : ∀ u' ∈ Metric.sphere x₀.2 r_u2, ‖F_u (u', Z)‖ ≤ mixedMajorantConst T K := by
      intro u' hu'
      have hu'_in : u' ∈ Metric.ball x₀.2 r_u := by
        apply hsub_u; rw [closure_ball _ hr_u2.ne']; exact Metric.sphere_subset_closedBall hu'
      have hx_u' : (x₀.1, u') ∈ additiveBParameterDomain T.geometry S T.profileRadius
          T.parameterRadius T.stateRadius upper q₀ R₀ := by
        simpa using hdom_ball x₀.1.2.1 (Metric.mem_closedBall_self hr_w.le) u' (hu_sub u' hu'_in)
      exact (truncatedTransform_drift_mixed_coefficients_local T K upper hq₀ hR₀ hx_u').2.1 Z hZ_full
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_u2 hd_u hsph_u
    have hdu_le : ‖deriv (fun u => F_u (u, Z)) x₀.2‖ ≤
        4 * mixedMajorantConst T K / T.stateRadius := by
      calc ‖deriv (fun u => F_u (u, Z)) x₀.2‖
          ≤ mixedMajorantConst T K / r_u2 := hc
        _ = 4 * mixedMajorantConst T K / T.stateRadius := by
            dsimp [r_u2]; field_simp [T.stateRadius_positive.ne']
    rw [norm_mul]
    exact mul_le_mul hdu_le hbd2 (norm_nonneg _)
      (div_nonneg (mul_nonneg (by norm_num) (mixedMajorantConst_pos T K).le)
        T.stateRadius_positive.le)
  -- Bound Term 5 (Cauchy on sphere of radius lateralFlowStepRadius_local S / 2)
  have hbd5 : ‖deriv (fun s => F_s (s, Z)) 0‖ ≤
      2 * mixedMajorantConst T K / lateralFlowStepRadius_local S := by
    let r_s2 : ℝ := lateralFlowStepRadius_local S / 2
    have hr_s2 : 0 < r_s2 := half_pos (lateralFlowStepRadius_pos_local S)
    have hsub_s : closure (Metric.ball (0 : ℂ) r_s2) ⊆
        Metric.ball (0 : ℂ) (lateralFlowStepRadius_local S) := by
      rw [closure_ball _ hr_s2.ne']
      intro s hs
      rw [Metric.mem_closedBall] at hs
      rw [Metric.mem_ball]
      dsimp [r_s2] at hs
      linarith [lateralFlowStepRadius_pos_local S]
    have hd_s : DiffContOnCl ℂ (fun s => F_s (s, Z)) (Metric.ball 0 r_s2) :=
      ((show DifferentiableOn ℂ (fun s => F_s (s, Z)) (Metric.ball 0 (lateralFlowStepRadius_local S)) from
        fun s hs => ((hFs_an (s, Z) ⟨hs, hZ⟩).comp_of_eq
          (analyticAt_id.prod analyticAt_const) rfl).differentiableAt.differentiableWithinAt).mono
        hsub_s).diffContOnCl
    have hsph_s : ∀ s ∈ Metric.sphere (0 : ℂ) r_s2, ‖F_s (s, Z)‖ ≤ mixedMajorantConst T K := by
      intro s hs
      have hs_in : s ∈ Metric.ball (0 : ℂ) (lateralFlowStepRadius_local S) := by
        apply hsub_s; rw [closure_ball _ hr_s2.ne']; exact Metric.sphere_subset_closedBall hs
      have hZ_lt2 : ‖Z‖ < T.fastRadius / 2 := mem_ball_zero_iff.mp hZ
      have hsc_in : lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ s Z ∈
          Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius :=
        mem_ball_zero_iff.mpr (lt_of_le_of_lt (hscale_le s hs_in Z) (by linarith))
      exact htrunc_bd _ hsc_in
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_s2 hd_s hsph_s
    calc ‖deriv (fun s => F_s (s, Z)) 0‖
        ≤ mixedMajorantConst T K / r_s2 := hc
      _ = 2 * mixedMajorantConst T K / lateralFlowStepRadius_local S := by
          dsimp [r_s2]; field_simp [(lateralFlowStepRadius_pos_local S).ne']
  -- Triangle inequality across all 5 terms
  unfold truncatedResidualB_local truncatedResidualMajorantConst_local
  have htri1 := norm_sub_le
    ((((∑ i ∈ Finset.range (K + 1),
        iteratedDeriv i (fun ζ : ℂ => additiveBFieldValue T.geometry S upper q₀ R₀ x₀ Z
          (pureTransformedState_local T upper q₀ R₀ x₀ Z + ζ)) 0 *
          mixedTransform T K upper q₀ R₀ x₀
            (fastLeftPart_local S Z) (fastRightPart_local S Z) ^ i / (i.factorial : ℂ)) -
      truncatedDrift T K upper q₀ R₀ x₀ (fastLeftPart_local S Z) (fastRightPart_local S Z)) -
      deriv (fun w => F_w (w, Z)) x₀.1.2.1) -
      deriv (fun u => F_u (u, Z)) x₀.2 *
        truncatedDrift T K upper q₀ R₀ x₀ (fastLeftPart_local S Z) (fastRightPart_local S Z))
    (deriv (fun s => F_s (s, Z)) 0)
  have htri2 := norm_sub_le
    (((∑ i ∈ Finset.range (K + 1),
        iteratedDeriv i (fun ζ : ℂ => additiveBFieldValue T.geometry S upper q₀ R₀ x₀ Z
          (pureTransformedState_local T upper q₀ R₀ x₀ Z + ζ)) 0 *
          mixedTransform T K upper q₀ R₀ x₀
            (fastLeftPart_local S Z) (fastRightPart_local S Z) ^ i / (i.factorial : ℂ)) -
      truncatedDrift T K upper q₀ R₀ x₀ (fastLeftPart_local S Z) (fastRightPart_local S Z)) -
      deriv (fun w => F_w (w, Z)) x₀.1.2.1)
    (deriv (fun u => F_u (u, Z)) x₀.2 *
      truncatedDrift T K upper q₀ R₀ x₀ (fastLeftPart_local S Z) (fastRightPart_local S Z))
  have htri3 := norm_sub_le
    ((∑ i ∈ Finset.range (K + 1),
        iteratedDeriv i (fun ζ : ℂ => additiveBFieldValue T.geometry S upper q₀ R₀ x₀ Z
          (pureTransformedState_local T upper q₀ R₀ x₀ Z + ζ)) 0 *
          mixedTransform T K upper q₀ R₀ x₀
            (fastLeftPart_local S Z) (fastRightPart_local S Z) ^ i / (i.factorial : ℂ)) -
      truncatedDrift T K upper q₀ R₀ x₀ (fastLeftPart_local S Z) (fastRightPart_local S Z))
    (deriv (fun w => F_w (w, Z)) x₀.1.2.1)
  have htri4 := norm_sub_le
    (∑ i ∈ Finset.range (K + 1),
        iteratedDeriv i (fun ζ : ℂ => additiveBFieldValue T.geometry S upper q₀ R₀ x₀ Z
          (pureTransformedState_local T upper q₀ R₀ x₀ Z + ζ)) 0 *
          mixedTransform T K upper q₀ R₀ x₀
            (fastLeftPart_local S Z) (fastRightPart_local S Z) ^ i / (i.factorial : ℂ))
    (truncatedDrift T K upper q₀ R₀ x₀ (fastLeftPart_local S Z) (fastRightPart_local S Z))
  dsimp only [F_w, F_u, F_s] at hbd3 hbd4 hbd5 htri1 htri2 htri3
  linarith

private lemma truncatedResidualB_coeff_eq_zero_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K : ℕ) (upper : Bool) {q₀ R₀ : ℝ}
    (hq₀ : T.geometry.threshold < q₀) (hR₀ : 4 * q₀ < R₀) {x₀ : AdditiveBPoint S}
    (hu₀ : ‖x₀.2 - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 2)
    (hw1 : 1 ≤ ‖x₀.1.2.1‖)
    (hdom_ball : ∀ w' ∈ Metric.closedBall x₀.1.2.1 (T.geometry.tilt / 64),
      ∀ u' ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius,
        ((x₀.1.1, w', x₀.1.2.2), u') ∈ additiveBParameterDomain T.geometry S
          T.profileRadius T.parameterRadius T.stateRadius upper q₀ R₀) :
    ∀ μ : AdditiveFastIndex S,
      Hilbert16.OneRateLayers.chargeRetained (dummyLayerSpec_local S) K μ →
      Hilbert16.OneRateLayers.multiTaylorCoefficient
        (truncatedResidualB_local T K upper q₀ R₀ x₀) μ = 0 := by
  have hr_w : 0 < T.geometry.tilt / 64 := div_pos T.geometry.tilt_positive (by norm_num)
  have hu₀_ball : x₀.2 ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith [T.stateRadius_positive]
  have hx₀ : x₀ ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
      T.stateRadius upper q₀ R₀ := by
    simpa using hdom_ball x₀.1.2.1 (Metric.mem_closedBall_self hr_w.le) x₀.2 hu₀_ball
  obtain ⟨ρ_res, hρ_res, hnorm_an, hnorm_co⟩ :=
    normalResidualB_coefficients_local T K upper hq₀ hR₀ hu₀ hw1 hdom_ball
  obtain ⟨htr_an, _⟩ :=
    truncatedResidualB_analytic_and_bound_local T K upper hq₀ hR₀ hu₀ hw1 hdom_ball
  obtain ⟨hlip_H, hlip_E⟩ := mixedTransform_lipschitz_at_zero_local T K upper hq₀ hR₀ hx₀
  let ρ_both : ℝ := min ρ_res (T.fastRadius / 2)
  have hρ_both : 0 < ρ_both := lt_min hρ_res (half_pos T.fastRadius_positive)
  let g_diff : ComplexSpace (S.left.count + S.right.count) → ℂ := fun Z =>
    normalResidualB_local T K upper q₀ R₀ x₀ Z - truncatedResidualB_local T K upper q₀ R₀ x₀ Z
  have hnorm_b : AnalyticOnNhd ℂ (normalResidualB_local T K upper q₀ R₀ x₀)
      (Metric.ball 0 ρ_both) :=
    hnorm_an.mono (Metric.ball_subset_ball (min_le_left _ _))
  have htr_b : AnalyticOnNhd ℂ (truncatedResidualB_local T K upper q₀ R₀ x₀)
      (Metric.ball 0 ρ_both) :=
    htr_an.mono (Metric.ball_subset_ball (min_le_right _ _))
  have hg_an : AnalyticOnNhd ℂ g_diff (Metric.ball 0 ρ_both) := hnorm_b.sub htr_b
  let L_mix : ℝ := 4 * mixedMajorantConst T K / T.fastRadius
  have hL_mix_pos : 0 < L_mix :=
    div_pos (mul_pos (by norm_num) (mixedMajorantConst_pos T K)) T.fastRadius_positive
  let ρ_w : ℝ := min (ρ_both / 2) (min (T.fastRadius / 4) (S.stateRadius / (4 * L_mix)))
  have hρ_w : 0 < ρ_w :=
    lt_min (half_pos hρ_both)
      (lt_min (div_pos T.fastRadius_positive (by norm_num))
        (div_pos S.stateRadius_positive (mul_pos (by norm_num) hL_mix_pos)))
  let C_tay : ℝ := 2 * S.field.bound / (S.stateRadius / 2) ^ (K + 1)
  have hC_tay_nn : 0 ≤ C_tay :=
    div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
      (pow_nonneg (half_pos S.stateRadius_positive).le _)
  intro μ hμ_ret
  have hdiff_co := Hilbert16.OneRateLayers.multiTaylorCoefficient_sub hρ_both hnorm_b htr_b μ
  change Hilbert16.OneRateLayers.multiTaylorCoefficient g_diff μ =
    Hilbert16.OneRateLayers.multiTaylorCoefficient (normalResidualB_local T K upper q₀ R₀ x₀) μ -
      Hilbert16.OneRateLayers.multiTaylorCoefficient (truncatedResidualB_local T K upper q₀ R₀ x₀) μ
    at hdiff_co
  rw [hnorm_co μ hμ_ret, zero_sub] at hdiff_co
  suffices hg0 : Hilbert16.OneRateLayers.multiTaylorCoefficient g_diff μ = 0 by
    rw [hg0] at hdiff_co
    exact neg_eq_zero.mp hdiff_co.symm
  rcases hμ_ret with hL_le | hR_le
  · -- Left charge ≤ K
    let w_L : Fin (S.left.count + S.right.count) → ℕ :=
      Fin.append S.left.weight (fun _ : Fin S.right.count => 0)
    have hw_sum : ∑ k, w_L k * μ k ≤ K := by
      have heq : ∑ k, w_L k * μ k =
          Hilbert16.Blueprint.Elimination.layerLeftCharge (dummyLayerSpec_local S) μ := by
        dsimp [w_L]
        rw [Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right,
          Hilbert16.Blueprint.Elimination.layerLeftCharge, dummyLayerSpec_local]
        rfl
      rwa [heq]
    have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ y : ComplexSpace (S.left.count + S.right.count),
          (∀ k, ‖y k‖ ≤ ε ^ w_L k * ρ_w) →
          y ∈ Metric.ball 0 ρ_both ∧
            ‖g_diff y‖ ≤ (C_tay * (L_mix * ρ_w) ^ (K + 1)) * ε ^ (K + 1) := by
      intro ε hε hε1 y hy
      have hy_norm : ‖y‖ ≤ ρ_w := by
        refine (pi_norm_le_iff_of_nonneg hρ_w.le).mpr fun k => (hy k).trans ?_
        exact mul_le_of_le_one_left hρ_w.le (pow_le_one₀ hε.le hε1)
      have hy_lt_both : ‖y‖ < ρ_both :=
        lt_of_le_of_lt hy_norm (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ_both))
      have hy_lt_fast : ‖y‖ < T.fastRadius :=
        hy_lt_both.trans_le ((min_le_right _ _).trans (half_le_self T.fastRadius_positive.le))
      obtain ⟨_, hHR⟩ := norm_fastParts_le_local S y
      have hE_le : ‖fastLeftPart_local S y‖ ≤ ε * ρ_w := by
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg hε.le hρ_w.le)).mpr fun i => ?_
        have hk := hy (Fin.castAdd S.right.count i)
        have hw_pos : 1 ≤ w_L (Fin.castAdd S.right.count i) := by
          dsimp [w_L]; rw [Fin.append_left]; exact S.left.positive i
        have hpow_le : ε ^ w_L (Fin.castAdd S.right.count i) ≤ ε := by
          calc ε ^ w_L (Fin.castAdd S.right.count i)
              ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le hε1 hw_pos
            _ = ε := pow_one ε
        exact hk.trans (mul_le_mul_of_nonneg_right hpow_le hρ_w.le)
      have hE_f4 : ‖fastLeftPart_local S y‖ ≤ T.fastRadius / 4 := by
        calc ‖fastLeftPart_local S y‖
            ≤ ε * ρ_w := hE_le
          _ ≤ 1 * ρ_w := mul_le_mul_of_nonneg_right hε1 hρ_w.le
          _ = ρ_w := one_mul _
          _ ≤ T.fastRadius / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hmix_le : ‖mixedTransform T K upper q₀ R₀ x₀
          (fastLeftPart_local S y) (fastRightPart_local S y)‖ ≤ L_mix * (ε * ρ_w) :=
        (hlip_E hE_f4 (lt_of_le_of_lt hHR hy_lt_fast)).trans
          (mul_le_mul_of_nonneg_left hE_le hL_mix_pos.le)
      have hmix_st : ‖mixedTransform T K upper q₀ R₀ x₀
          (fastLeftPart_local S y) (fastRightPart_local S y)‖ ≤ S.stateRadius / 4 := by
        have hρ_st : ρ_w ≤ S.stateRadius / (4 * L_mix) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have h1 : L_mix * (ε * ρ_w) ≤ L_mix * ρ_w :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hρ_w.le hε1) hL_mix_pos.le
        have h2 : L_mix * ρ_w ≤ S.stateRadius / 4 := by
          have := mul_le_mul_of_nonneg_left hρ_st hL_mix_pos.le
          have hrew : L_mix * (S.stateRadius / (4 * L_mix)) = S.stateRadius / 4 := by
            field_simp [hL_mix_pos.ne']
          linarith
        exact hmix_le.trans (h1.trans h2)
      refine ⟨mem_ball_zero_iff.mpr hy_lt_both, ?_⟩
      have hsub_bd :=
        normalResidualB_sub_truncated_bound_local T K upper hq₀ hR₀ hx₀ hu₀ hy_lt_fast hmix_st
      calc ‖g_diff y‖
          ≤ C_tay * ‖mixedTransform T K upper q₀ R₀ x₀
              (fastLeftPart_local S y) (fastRightPart_local S y)‖ ^ (K + 1) := hsub_bd
        _ ≤ C_tay * (L_mix * (ε * ρ_w)) ^ (K + 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hmix_le _) hC_tay_nn
        _ = (C_tay * (L_mix * ρ_w) ^ (K + 1)) * ε ^ (K + 1) := by
            rw [show L_mix * (ε * ρ_w) = (L_mix * ρ_w) * ε by ring, mul_pow]
            ring
    exact Hilbert16.OneRateLayers.multiTaylorCoefficient_eq_zero_of_weighted
      hg_an w_L K hρ_w hbound hw_sum
  · -- Right charge ≤ K
    let w_R : Fin (S.left.count + S.right.count) → ℕ :=
      Fin.append (fun _ : Fin S.left.count => 0) S.right.weight
    have hw_sum : ∑ k, w_R k * μ k ≤ K := by
      have heq : ∑ k, w_R k * μ k =
          Hilbert16.Blueprint.Elimination.layerRightCharge (dummyLayerSpec_local S) μ := by
        dsimp [w_R]
        rw [Fin.sum_univ_add]
        simp [Fin.append_left, Fin.append_right,
          Hilbert16.Blueprint.Elimination.layerRightCharge, dummyLayerSpec_local]
        rfl
      rwa [heq]
    have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
        ∀ y : ComplexSpace (S.left.count + S.right.count),
          (∀ k, ‖y k‖ ≤ ε ^ w_R k * ρ_w) →
          y ∈ Metric.ball 0 ρ_both ∧
            ‖g_diff y‖ ≤ (C_tay * (L_mix * ρ_w) ^ (K + 1)) * ε ^ (K + 1) := by
      intro ε hε hε1 y hy
      have hy_norm : ‖y‖ ≤ ρ_w := by
        refine (pi_norm_le_iff_of_nonneg hρ_w.le).mpr fun k => (hy k).trans ?_
        exact mul_le_of_le_one_left hρ_w.le (pow_le_one₀ hε.le hε1)
      have hy_lt_both : ‖y‖ < ρ_both :=
        lt_of_le_of_lt hy_norm (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ_both))
      have hy_lt_fast : ‖y‖ < T.fastRadius :=
        hy_lt_both.trans_le ((min_le_right _ _).trans (half_le_self T.fastRadius_positive.le))
      obtain ⟨hEL, _⟩ := norm_fastParts_le_local S y
      have hH_le : ‖fastRightPart_local S y‖ ≤ ε * ρ_w := by
        refine (pi_norm_le_iff_of_nonneg (mul_nonneg hε.le hρ_w.le)).mpr fun j => ?_
        have hk := hy (Fin.natAdd S.left.count j)
        have hw_pos : 1 ≤ w_R (Fin.natAdd S.left.count j) := by
          dsimp [w_R]; rw [Fin.append_right]; exact S.right.positive j
        have hpow_le : ε ^ w_R (Fin.natAdd S.left.count j) ≤ ε := by
          calc ε ^ w_R (Fin.natAdd S.left.count j)
              ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le hε1 hw_pos
            _ = ε := pow_one ε
        exact hk.trans (mul_le_mul_of_nonneg_right hpow_le hρ_w.le)
      have hH_f4 : ‖fastRightPart_local S y‖ ≤ T.fastRadius / 4 := by
        calc ‖fastRightPart_local S y‖
            ≤ ε * ρ_w := hH_le
          _ ≤ 1 * ρ_w := mul_le_mul_of_nonneg_right hε1 hρ_w.le
          _ = ρ_w := one_mul _
          _ ≤ T.fastRadius / 4 := (min_le_right _ _).trans (min_le_left _ _)
      have hmix_le : ‖mixedTransform T K upper q₀ R₀ x₀
          (fastLeftPart_local S y) (fastRightPart_local S y)‖ ≤ L_mix * (ε * ρ_w) :=
        (hlip_H (lt_of_le_of_lt hEL hy_lt_fast) hH_f4).trans
          (mul_le_mul_of_nonneg_left hH_le hL_mix_pos.le)
      have hmix_st : ‖mixedTransform T K upper q₀ R₀ x₀
          (fastLeftPart_local S y) (fastRightPart_local S y)‖ ≤ S.stateRadius / 4 := by
        have hρ_st : ρ_w ≤ S.stateRadius / (4 * L_mix) :=
          (min_le_right _ _).trans (min_le_right _ _)
        have h1 : L_mix * (ε * ρ_w) ≤ L_mix * ρ_w :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hρ_w.le hε1) hL_mix_pos.le
        have h2 : L_mix * ρ_w ≤ S.stateRadius / 4 := by
          have := mul_le_mul_of_nonneg_left hρ_st hL_mix_pos.le
          have hrew : L_mix * (S.stateRadius / (4 * L_mix)) = S.stateRadius / 4 := by
            field_simp [hL_mix_pos.ne']
          linarith
        exact hmix_le.trans (h1.trans h2)
      refine ⟨mem_ball_zero_iff.mpr hy_lt_both, ?_⟩
      have hsub_bd :=
        normalResidualB_sub_truncated_bound_local T K upper hq₀ hR₀ hx₀ hu₀ hy_lt_fast hmix_st
      calc ‖g_diff y‖
          ≤ C_tay * ‖mixedTransform T K upper q₀ R₀ x₀
              (fastLeftPart_local S y) (fastRightPart_local S y)‖ ^ (K + 1) := hsub_bd
        _ ≤ C_tay * (L_mix * (ε * ρ_w)) ^ (K + 1) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hmix_le _) hC_tay_nn
        _ = (C_tay * (L_mix * ρ_w) ^ (K + 1)) * ε ^ (K + 1) := by
            rw [show L_mix * (ε * ρ_w) = (L_mix * ρ_w) * ε by ring, mul_pow]
            ring
    exact Hilbert16.OneRateLayers.multiTaylorCoefficient_eq_zero_of_weighted
      hg_an w_R K hρ_w hbound hw_sum

private lemma isOpen_additivePolygon_local (factor slope obstacle tilt q R : ℝ) (upper : Bool) :
    IsOpen (additivePolygon factor slope obstacle tilt q R upper) := by
  unfold additivePolygon
  have h1 : IsOpen {w : ℂ | -factor * R < w.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have h2 : IsOpen {w : ℂ | w.re < factor * R} :=
    isOpen_lt Complex.continuous_re continuous_const
  have h3 : IsOpen {w : ℂ | |w.im| < slope * (factor * R - |w.re|)} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im)
      (continuous_const.mul (continuous_const.sub (continuous_abs.comp Complex.continuous_re)))
  have h4 : IsOpen {w : ℂ | obstacle * q - tilt * |w.re| < (if upper then w.im else -w.im)} := by
    have hc_rhs : Continuous (fun w : ℂ => if upper then w.im else -w.im) := by
      cases upper <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact Complex.continuous_im.neg
      · exact Complex.continuous_im
    exact isOpen_lt
      (continuous_const.sub (continuous_const.mul (continuous_abs.comp Complex.continuous_re)))
      hc_rhs
  exact h1.inter (h2.inter (h3.inter h4))

private lemma closedBall_passagePath_subset_polygon_local (G : AdditiveLateralGeometry)
    {θ₀ s₀ α₀ M_path R : ℝ}
    (hθ3 : 3 ≤ θ₀) (hM_pos : 0 < M_path) (hs₀ : 2 * M_path + 1 ≤ s₀)
    (hα_pos : 0 < α₀) (hα_tilt : 2 * α₀ ≤ G.tilt / 64) (hα_sm : 2 * α₀ ≤ 1 / 512)
    (upper : Bool) {q Q δ : ℂ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper)
    (hQ_cut : passagePathThreshold_local M_path α₀ < ‖Q‖)
    (hδ_sm : ‖δ‖ < 1 / 1024) (hδ_tilt : ‖δ‖ < G.tilt / 1000)
    (hQR : ‖Q‖ ≤ 8 * R) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∀ w' ∈ Metric.closedBall (additiveBPassagePath M_path q δ Q τ) (G.tilt / 64),
      w' ∈ additivePolygon G.factor G.slope G.obstacle G.tilt ‖q‖ (16 * R) upper := by
  obtain ⟨_, hact⟩ :=
    actionPath_cone_and_room_local hθ3 hM_pos hs₀ hα_pos hα_sm upper hqQ hQ_cut hδ_sm
  have hq_re_pos : 0 < q.re := lt_trans (by linarith) hqQ.1
  have hq_gt3 : 3 < ‖q‖ := lt_of_lt_of_le (lt_of_le_of_lt hθ3 hqQ.1) (Complex.re_le_norm q)
  have hQ_gt9 : 9 < ‖Q‖ := by linarith [hqQ.2.1]
  have hR_gt1 : 1 < R := by linarith
  have h16R_pos : 0 < 16 * R := by linarith
  obtain ⟨hA_re, hA_cone, hA_lo, hA_hi, hroom, _⟩ := hact τ hτ
  let A := additiveBActionPath M_path q Q τ
  let w := additiveBPassagePath M_path q δ Q τ
  obtain ⟨heq, hnear16, _⟩ := Hilbert16.AdditiveA.inverseAction_spec.2 (q, δ, A) hroom
  change w + δ * q * Complex.log (w / q) = A at heq
  change ‖w - A‖ ≤ 16 * ‖δ‖ * ‖A‖ at hnear16
  have hnear : ‖w - A‖ ≤ ‖A‖ / 64 := by
    have : 16 * ‖δ‖ * ‖A‖ ≤ 16 * (1 / 1024) * ‖A‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg A)
    linarith
  have hq_cone2 : -(2 * α₀ * q.re) < Hilbert16.AdditiveA.sideIm upper q := by
    have : -(2 * α₀ * q.re) < -(α₀ * q.re) := by linarith [mul_pos hα_pos hq_re_pos]
    exact this.trans hqQ.2.2.2.1
  have hδ_im : |δ.im| < G.tilt / 1000 := lt_of_le_of_lt (Complex.abs_im_le_norm δ) hδ_tilt
  obtain ⟨hsec_obs, _⟩ :=
    Hilbert16.AdditiveA.passage_sector G.tilt_positive G.tilt_small
      (by positivity : 0 < 2 * α₀) hα_tilt le_rfl upper hq_re_pos hq_cone2 hA_re hA_cone hA_lo
      hδ_sm hδ_im hδ_tilt.le heq hnear
  have hw_hi : ‖w‖ ≤ 2 * ‖Q‖ := by
    have htri : ‖w‖ - ‖A‖ ≤ ‖w - A‖ := norm_sub_norm_le w A
    linarith [norm_nonneg Q]
  intro w' hw'
  have hdist : ‖w' - w‖ ≤ G.tilt / 64 := by simpa [Metric.mem_closedBall, dist_eq_norm, w] using hw'
  have ht_pos : 0 < G.tilt := G.tilt_positive
  have ht_sm : G.tilt < 1 / 8 := G.tilt_small
  have hw'_mod : ‖w'‖ ≤ 2 * (16 * R) := by
    have htri : ‖w'‖ ≤ ‖w' - w‖ + ‖w‖ := by
      simpa [sub_add_cancel] using norm_add_le (w' - w) w
    linarith
  have hre_diff : |w.re| - |w'.re| ≤ G.tilt / 64 := by
    have h1 : |w.re| - |w'.re| ≤ |w.re - w'.re| := abs_sub_abs_le_abs_sub w.re w'.re
    have h2 : |w.re - w'.re| = |(w' - w).re| := by
      simp only [Complex.sub_re]
      rw [← abs_neg, neg_sub]
    have h3 : |(w' - w).re| ≤ ‖w' - w‖ := Complex.abs_re_le_norm (w' - w)
    linarith
  have him_diff : Hilbert16.AdditiveA.sideIm upper w -
      (if upper then w'.im else -w'.im) ≤ G.tilt / 64 := by
    have him_le : |w'.im - w.im| ≤ ‖w' - w‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w' - w)
    obtain ⟨him_lo, him_hi⟩ := abs_le.mp him_le
    cases upper <;> simp only [Hilbert16.AdditiveA.sideIm, ↓reduceIte, Bool.false_eq_true] <;>
      linarith
  have hobs_lt : G.obstacle * ‖q‖ < (G.tilt / 4) * ‖q‖ :=
    mul_lt_mul_of_pos_right G.obstacle_small (by linarith)
  have htilt_re : G.tilt * (|w.re| - |w'.re|) ≤ G.tilt / 64 := by
    nlinarith
  have hobs' : G.obstacle * ‖q‖ - G.tilt * |w'.re| < (if upper then w'.im else -w'.im) := by
    nlinarith
  exact Hilbert16.AdditiveA.mem_additivePolygon_of_obstacle G.factor_large G.slope_large
    h16R_pos hw'_mod hobs'

private def liftTruncatedState_local {S : AdditiveBSpec}
    (T : AdditiveBResidualTransformation S) (K_budget : ℕ) (upper : Bool) (q₀ R₀ : ℝ)
    (q Q : ℂ) (y : AdditiveBBoundedPoint S) (p : ℂ × ℂ × ℂ) : ℂ :=
  p.2.2 + truncatedTransform T K_budget upper q₀ R₀
    (passageLateralPoint S q Q p.1 y p.2.2)
    (logLeftProfiles_local S q y.1 p.2.1 y.2.2.1)
    (logRightProfiles_local S q Q y.1 p.2.1 y.2.2.2.1)

private lemma fderiv_liftTruncatedState_eq_local
    {S : AdditiveBSpec} (T : AdditiveBResidualTransformation S)
    (K_budget : ℕ) (upper : Bool) {q₀ R₀ : ℝ}
    (hq_thresh : T.geometry.threshold < q₀) (h4qR : 4 * q₀ < R₀)
    {q Q w₀ u₀ w₀' : ℂ} {y : AdditiveBBoundedPoint S}
    (hq_ne : q ≠ 0) (hw₀_ne : w₀ ≠ 0)
    (hlog_q : T.geometry.logarithm upper q₀ R₀ q = Complex.log q)
    (hlog_w₀ : T.geometry.logarithm upper q₀ R₀ w₀ = Complex.log w₀)
    (hEL_eq : logLeftProfiles_local S q y.1 (Complex.log w₀) y.2.2.1 =
      passageLeftProfiles S q y.1 w₀ y.2.2.1)
    (hHR_eq : logRightProfiles_local S q Q y.1 (Complex.log w₀) y.2.2.2.1 =
      passageRightProfiles S q Q y.1 w₀ y.2.2.2.1)
    (hx_dom : passageLateralPoint S q Q w₀ y u₀ ∈
      additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
        T.stateRadius upper q₀ R₀)
    (hE₀_lt : ‖passageLeftProfiles S q y.1 w₀ y.2.2.1‖ < T.fastRadius)
    (hH₀_lt : ‖passageRightProfiles S q Q y.1 w₀ y.2.2.2.1‖ < T.fastRadius)
    (hΨ_diff : DifferentiableAt ℂ
      (liftTruncatedState_local T K_budget upper q₀ R₀ q Q y)
      (w₀, Complex.log w₀, u₀)) :
    fderiv ℂ (liftTruncatedState_local T K_budget upper q₀ R₀ q Q y)
      (w₀, Complex.log w₀, u₀)
      (w₀', w₀⁻¹ * w₀', w₀' * passageTruncatedDrift T K_budget upper q₀ R₀ q Q w₀ y u₀) =
      w₀' * passageEquation S q Q y w₀
        (u₀ + passageTruncatedTransform T K_budget upper q₀ R₀ q Q w₀ y u₀) +
        (-w₀' * normalResidualB_local T K_budget upper q₀ R₀
          (passageLateralPoint S q Q w₀ y u₀)
          (Fin.append (passageLeftProfiles S q y.1 w₀ y.2.2.1)
            (passageRightProfiles S q Q y.1 w₀ y.2.2.2.1))) := by
  let Ψ := liftTruncatedState_local T K_budget upper q₀ R₀ q Q y
  let ζ₀ := Complex.log w₀
  let x₀ := passageLateralPoint S q Q w₀ y u₀
  let E₀ := passageLeftProfiles S q y.1 w₀ y.2.2.1
  let H₀ := passageRightProfiles S q Q y.1 w₀ y.2.2.2.1
  let Z₀ := Fin.append E₀ H₀
  let u_flow' := w₀' * passageTruncatedDrift T K_budget upper q₀ R₀ q Q w₀ y u₀
  have hexp_ζ₀ : Complex.exp ζ₀ = w₀ := Complex.exp_log hw₀_ne
  -- Decompose fderiv ℂ Ψ (w₀, ζ₀, u₀) along the 3 coordinate axes
  have hvec_eq : (w₀', w₀⁻¹ * w₀', u_flow') =
      w₀' • ((1 : ℂ), (0 : ℂ), (0 : ℂ)) +
      (w₀⁻¹ * w₀') • ((0 : ℂ), (1 : ℂ), (0 : ℂ)) +
      u_flow' • ((0 : ℂ), (0 : ℂ), (1 : ℂ)) := by
    ext <;> simp
  have hfderiv_split : fderiv ℂ Ψ (w₀, ζ₀, u₀) (w₀', w₀⁻¹ * w₀', u_flow') =
      w₀' * fderiv ℂ Ψ (w₀, ζ₀, u₀) (1, 0, 0) +
      (w₀⁻¹ * w₀') * fderiv ℂ Ψ (w₀, ζ₀, u₀) (0, 1, 0) +
      u_flow' * fderiv ℂ Ψ (w₀, ζ₀, u₀) (0, 0, 1) := by
    rw [hvec_eq, map_add, map_add, map_smul, map_smul, map_smul]
    simp [smul_eq_mul]
  -- 1. Partial derivative in w_pt direction (1, 0, 0)
  have hpart_w : fderiv ℂ Ψ (w₀, ζ₀, u₀) (1, 0, 0) =
      deriv (fun w_pt => truncatedTransform T K_budget upper q₀ R₀
        ((x₀.1.1, w_pt, x₀.1.2.2), x₀.2) E₀ H₀) x₀.1.2.1 := by
    have hmap : HasDerivAt (fun w_pt : ℂ => (w_pt, ζ₀, u₀)) (1, 0, 0) w₀ :=
      (hasDerivAt_id w₀).prodMk ((hasDerivAt_const w₀ ζ₀).prodMk (hasDerivAt_const w₀ u₀))
    have h1 := (hΨ_diff.hasFDerivAt.comp_hasDerivAt w₀ hmap).deriv.symm
    rw [h1]
    have hfun : (Ψ ∘ fun w_pt : ℂ => (w_pt, ζ₀, u₀)) =
        fun w_pt : ℂ => u₀ + truncatedTransform T K_budget upper q₀ R₀
          ((x₀.1.1, w_pt, x₀.1.2.2), x₀.2) E₀ H₀ := by
      funext w_pt
      dsimp [Function.comp, Ψ, liftTruncatedState_local, ζ₀, E₀, H₀, x₀, passageLateralPoint]
      rw [hEL_eq, hHR_eq]
    change deriv (Ψ ∘ fun w_pt : ℂ => (w_pt, ζ₀, u₀)) w₀ = _
    rw [hfun, deriv_const_add]
    rfl
  -- 2. Partial derivative in u direction (0, 0, 1)
  have hpart_u : fderiv ℂ Ψ (w₀, ζ₀, u₀) (0, 0, 1) =
      1 + deriv (fun u => truncatedTransform T K_budget upper q₀ R₀
        (x₀.1, u) E₀ H₀) x₀.2 := by
    have hmap : HasDerivAt (fun u : ℂ => (w₀, ζ₀, u)) (0, 0, 1) u₀ :=
      (hasDerivAt_const u₀ w₀).prodMk ((hasDerivAt_const u₀ ζ₀).prodMk (hasDerivAt_id u₀))
    have h1 := (hΨ_diff.hasFDerivAt.comp_hasDerivAt u₀ hmap).deriv.symm
    rw [h1]
    have hfun : (Ψ ∘ fun u : ℂ => (w₀, ζ₀, u)) =
        fun u : ℂ => u + truncatedTransform T K_budget upper q₀ R₀ (x₀.1, u) E₀ H₀ := by
      funext u
      dsimp [Function.comp, Ψ, liftTruncatedState_local, ζ₀, E₀, H₀, x₀, passageLateralPoint]
      rw [hEL_eq, hHR_eq]
    let g_u : ℂ → AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count :=
      fun u => ((x₀.1, u), E₀, H₀)
    have hg_u : AnalyticAt ℂ g_u u₀ :=
      (analyticAt_const.prod analyticAt_id).prod analyticAt_const
    have htr_diff : DifferentiableAt ℂ
        (fun u : ℂ => truncatedTransform T K_budget upper q₀ R₀ (x₀.1, u) E₀ H₀) u₀ :=
      ((truncatedTransform_analytic T K_budget upper hq_thresh h4qR (g_u u₀)
        ⟨hx_dom, hE₀_lt, hH₀_lt⟩).comp hg_u).differentiableAt
    have hid_f : (fun u : ℂ => u + truncatedTransform T K_budget upper q₀ R₀ (x₀.1, u) E₀ H₀) =
        id + fun u : ℂ => truncatedTransform T K_budget upper q₀ R₀ (x₀.1, u) E₀ H₀ := rfl
    change deriv (Ψ ∘ fun u : ℂ => (w₀, ζ₀, u)) u₀ = _
    rw [hfun, hid_f]
    exact ((hasDerivAt_id u₀).add htr_diff.hasDerivAt).deriv
  -- 3. Partial derivative in ζ direction (0, 1, 0) equals w₀ * lateralFlowScale derivative
  have hL_last_eq :
      lateralSlowProfiles T.geometry S.slow upper q₀ R₀ x₀.1 (Fin.last S.slow.count) =
        y.1 * q / w₀ := by
    unfold lateralSlowProfiles
    have hw_wt : additiveSlowWeight S.slow (Fin.last S.slow.count) = -1 := by
      have : Fin.last S.slow.count = Fin.natAdd S.slow.count (0 : Fin 1) := by ext; simp
      rw [this]; simp [additiveSlowWeight, Fin.append_right]
    have hnot_pos : ¬ (0 : ℚ) < -1 := by norm_num
    have hslot : x₀.1.2.2 (Fin.castAdd S.ordinaryDimension (Fin.last S.slow.count)) = y.1 := by
      have : Fin.last S.slow.count = Fin.natAdd S.slow.count (0 : Fin 1) := by ext; simp
      rw [this]; simp [x₀, passageLateralPoint, Fin.append_left, Fin.append_right]
    dsimp only [x₀, passageLateralPoint] at hslot ⊢
    rw [hslot, hw_wt, hlog_w₀, hlog_q]
    simp only [hnot_pos, ↓reduceIte]
    have hexp_neg : Complex.exp (((-1 : ℚ) : ℂ) * (Complex.log w₀ - Complex.log q)) = q / w₀ := by
      push_cast
      rw [show (-1 : ℂ) * (Complex.log w₀ - Complex.log q) =
          Complex.log q - Complex.log w₀ by ring,
        Complex.exp_sub, Complex.exp_log hq_ne, Complex.exp_log hw₀_ne]
    rw [hexp_neg, mul_div_assoc]
  have hpart_ζ : fderiv ℂ Ψ (w₀, ζ₀, u₀) (0, 1, 0) =
      w₀ * deriv (fun s => truncatedTransform T K_budget upper q₀ R₀ x₀
        (fastLeftPart_local S (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ s Z₀))
        (fastRightPart_local S (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ s Z₀))) 0 := by
    let Φ_fast : ComplexSpace (S.left.count + S.right.count) → ℂ := fun Z =>
      truncatedTransform T K_budget upper q₀ R₀ x₀
        (fastLeftPart_local S Z) (fastRightPart_local S Z)
    have hEL_Z₀ : fastLeftPart_local S Z₀ = E₀ := by funext i; simp [Z₀, fastLeftPart_local]
    have hHR_Z₀ : fastRightPart_local S Z₀ = H₀ := by funext j; simp [Z₀, fastRightPart_local]
    have hZ₀_mem : Z₀ ∈ Metric.ball (0 : ComplexSpace (S.left.count + S.right.count)) T.fastRadius := by
      rw [mem_ball_zero_iff, pi_norm_lt_iff T.fastRadius_positive]
      intro k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Z₀, Fin.append_left]; exact lt_of_le_of_lt (norm_le_pi_norm E₀ i) hE₀_lt
      · simp only [Z₀, Fin.append_right]; exact lt_of_le_of_lt (norm_le_pi_norm H₀ j) hH₀_lt
    have hΦ_diff : DifferentiableAt ℂ Φ_fast Z₀ :=
      (analyticOnNhd_truncatedTransform_parts_local T K_budget upper hq_thresh h4qR hx_dom
        Z₀ hZ₀_mem).differentiableAt
    let v₁ : ComplexSpace (S.left.count + S.right.count) := fun k =>
      lateralFlowRate_local T.geometry S upper q₀ R₀ x₀ k * Z₀ k
    let g₁ : ℂ → ComplexSpace (S.left.count + S.right.count) := fun s =>
      lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ s Z₀
    let g₂ : ℂ → ComplexSpace (S.left.count + S.right.count) := fun ζ =>
      Fin.append (logLeftProfiles_local S q y.1 ζ y.2.2.1)
        (logRightProfiles_local S q Q y.1 ζ y.2.2.2.1)
    have hg₁_0 : g₁ 0 = Z₀ := by funext k; simp [g₁, lateralFlowScale_local]
    have hg₂_ζ₀ : g₂ ζ₀ = Z₀ := by
      dsimp [g₂, Z₀, ζ₀]; rw [hEL_eq, hHR_eq]
    have hg₁_d : HasDerivAt g₁ v₁ 0 := by
      rw [hasDerivAt_pi]
      intro k
      dsimp [g₁, lateralFlowScale_local, v₁]
      have h1 : HasDerivAt
          (fun s : ℂ => lateralFlowRate_local T.geometry S upper q₀ R₀ x₀ k * s)
          (lateralFlowRate_local T.geometry S upper q₀ R₀ x₀ k) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).const_mul _
      simpa using h1.cexp.mul_const (Z₀ k)
    have hg₂_d : HasDerivAt g₂ (w₀ • v₁) ζ₀ := by
      rw [hasDerivAt_pi]
      intro k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [g₂, Fin.append_left, Pi.smul_apply, smul_eq_mul, v₁, Z₀]
        have hrate_i : lateralFlowRate_local T.geometry S upper q₀ R₀ x₀
            (Fin.castAdd S.right.count i) =
            ((S.leftPower i : ℚ) : ℂ) / w₀ - (S.left.weight i : ℂ) * (1 + y.1 * q / w₀) := by
          unfold lateralFlowRate_local
          rw [Fin.append_left, hL_last_eq]
          rfl
        rw [hrate_i]
        unfold logLeftProfiles_local
        have hd_a : HasDerivAt
            (fun ζ : ℂ => ((S.leftPower i : ℚ) : ℂ) * (ζ - Complex.log q))
            ((S.leftPower i : ℚ) : ℂ) ζ₀ := by
          simpa using ((hasDerivAt_id ζ₀).sub_const (Complex.log q)).const_mul
            ((S.leftPower i : ℚ) : ℂ)
        have hd_b : HasDerivAt
            (fun ζ : ℂ => -(S.left.weight i : ℂ) *
              (Complex.exp ζ + y.1 * q * (ζ - Complex.log q) - q))
            (-(S.left.weight i : ℂ) * (w₀ + y.1 * q)) ζ₀ := by
          have hact_d : HasDerivAt
              (fun ζ : ℂ => Complex.exp ζ + y.1 * q * (ζ - Complex.log q) - q)
              (w₀ + y.1 * q) ζ₀ := by
            have h1 := Complex.hasDerivAt_exp ζ₀
            rw [hexp_ζ₀] at h1
            have h2 : HasDerivAt (fun ζ : ℂ => y.1 * q * (ζ - Complex.log q)) (y.1 * q) ζ₀ := by
              simpa using ((hasDerivAt_id ζ₀).sub_const (Complex.log q)).const_mul (y.1 * q)
            simpa using (h1.add h2).sub_const q
          simpa using hact_d.const_mul (-(S.left.weight i : ℂ))
        have hprod := ((hd_a.cexp.const_mul (y.2.2.1 i)).mul hd_b.cexp)
        refine hprod.congr_deriv ?_
        have hE_coord : y.2.2.1 i *
            Complex.exp (((S.leftPower i : ℚ) : ℂ) * (ζ₀ - Complex.log q)) *
            Complex.exp (-(S.left.weight i : ℂ) *
              (Complex.exp ζ₀ + y.1 * q * (ζ₀ - Complex.log q) - q)) = E₀ i := by
          have := congrFun hEL_eq i
          simpa [logLeftProfiles_local, ζ₀] using this
        have h1 : (y.2.2.1 i *
            (Complex.exp (((S.leftPower i : ℚ) : ℂ) * (ζ₀ - Complex.log q)) *
              ((S.leftPower i : ℚ) : ℂ))) *
            Complex.exp (-(S.left.weight i : ℂ) *
              (Complex.exp ζ₀ + y.1 * q * (ζ₀ - Complex.log q) - q)) +
            (y.2.2.1 i * Complex.exp (((S.leftPower i : ℚ) : ℂ) * (ζ₀ - Complex.log q))) *
            (Complex.exp (-(S.left.weight i : ℂ) *
              (Complex.exp ζ₀ + y.1 * q * (ζ₀ - Complex.log q) - q)) *
              (-(S.left.weight i : ℂ) * (w₀ + y.1 * q))) =
            (((S.leftPower i : ℚ) : ℂ) - (S.left.weight i : ℂ) * (w₀ + y.1 * q)) * E₀ i := by
          rw [← hE_coord]; ring
        rw [h1]
        field_simp [hw₀_ne]
      · simp only [g₂, Fin.append_right, Pi.smul_apply, smul_eq_mul, v₁, Z₀]
        have hrate_j : lateralFlowRate_local T.geometry S upper q₀ R₀ x₀
            (Fin.natAdd S.left.count j) =
            ((S.rightPower j : ℚ) : ℂ) / w₀ + (S.right.weight j : ℂ) * (1 + y.1 * q / w₀) := by
          unfold lateralFlowRate_local
          rw [Fin.append_right, hL_last_eq]
          rfl
        rw [hrate_j]
        unfold logRightProfiles_local
        have hd_a : HasDerivAt
            (fun ζ : ℂ => ((S.rightPower j : ℚ) : ℂ) * (ζ - Complex.log Q))
            ((S.rightPower j : ℚ) : ℂ) ζ₀ := by
          simpa using ((hasDerivAt_id ζ₀).sub_const (Complex.log Q)).const_mul
            ((S.rightPower j : ℚ) : ℂ)
        have hd_b : HasDerivAt
            (fun ζ : ℂ => -(S.right.weight j : ℂ) *
              (Q - (Complex.exp ζ + y.1 * q * (ζ - Complex.log q))))
            ((S.right.weight j : ℂ) * (w₀ + y.1 * q)) ζ₀ := by
          have hact_d : HasDerivAt
              (fun ζ : ℂ => Q - (Complex.exp ζ + y.1 * q * (ζ - Complex.log q)))
              (-(w₀ + y.1 * q)) ζ₀ := by
            have h1 := Complex.hasDerivAt_exp ζ₀
            rw [hexp_ζ₀] at h1
            have h2 : HasDerivAt (fun ζ : ℂ => y.1 * q * (ζ - Complex.log q)) (y.1 * q) ζ₀ := by
              simpa using ((hasDerivAt_id ζ₀).sub_const (Complex.log q)).const_mul (y.1 * q)
            exact (h1.add h2).const_sub Q
          exact (hact_d.const_mul (-(S.right.weight j : ℂ))).congr_deriv (by ring)
        have hprod := ((hd_a.cexp.const_mul (y.2.2.2.1 j)).mul hd_b.cexp)
        refine hprod.congr_deriv ?_
        have hH_coord : y.2.2.2.1 j *
            Complex.exp (((S.rightPower j : ℚ) : ℂ) * (ζ₀ - Complex.log Q)) *
            Complex.exp (-(S.right.weight j : ℂ) *
              (Q - (Complex.exp ζ₀ + y.1 * q * (ζ₀ - Complex.log q)))) = H₀ j := by
          have := congrFun hHR_eq j
          simpa [logRightProfiles_local, ζ₀] using this
        have h1 : (y.2.2.2.1 j *
            (Complex.exp (((S.rightPower j : ℚ) : ℂ) * (ζ₀ - Complex.log Q)) *
              ((S.rightPower j : ℚ) : ℂ))) *
            Complex.exp (-(S.right.weight j : ℂ) *
              (Q - (Complex.exp ζ₀ + y.1 * q * (ζ₀ - Complex.log q)))) +
            (y.2.2.2.1 j * Complex.exp (((S.rightPower j : ℚ) : ℂ) * (ζ₀ - Complex.log Q))) *
            (Complex.exp (-(S.right.weight j : ℂ) *
              (Q - (Complex.exp ζ₀ + y.1 * q * (ζ₀ - Complex.log q)))) *
              ((S.right.weight j : ℂ) * (w₀ + y.1 * q))) =
            (((S.rightPower j : ℚ) : ℂ) + (S.right.weight j : ℂ) * (w₀ + y.1 * q)) * H₀ j := by
          rw [← hH_coord]; ring
        rw [h1]
        field_simp [hw₀_ne]
    have hmap_ζ : HasDerivAt (fun ζ : ℂ => (w₀, ζ, u₀)) (0, 1, 0) ζ₀ :=
      (hasDerivAt_const ζ₀ w₀).prodMk ((hasDerivAt_id ζ₀).prodMk (hasDerivAt_const ζ₀ u₀))
    have hlhs_eq := (hΨ_diff.hasFDerivAt.comp_hasDerivAt ζ₀ hmap_ζ).deriv.symm
    have hΨ_g₂ : (Ψ ∘ fun ζ : ℂ => (w₀, ζ, u₀)) = fun ζ => u₀ + Φ_fast (g₂ ζ) := by
      funext ζ
      dsimp [Function.comp, Ψ, liftTruncatedState_local, Φ_fast, g₂, x₀]
      have hL_g : fastLeftPart_local S (Fin.append (logLeftProfiles_local S q y.1 ζ y.2.2.1)
          (logRightProfiles_local S q Q y.1 ζ y.2.2.2.1)) =
          logLeftProfiles_local S q y.1 ζ y.2.2.1 := by
        funext i; simp [fastLeftPart_local]
      have hR_g : fastRightPart_local S (Fin.append (logLeftProfiles_local S q y.1 ζ y.2.2.1)
          (logRightProfiles_local S q Q y.1 ζ y.2.2.2.1)) =
          logRightProfiles_local S q Q y.1 ζ y.2.2.2.1 := by
        funext j; simp [fastRightPart_local]
      rw [hL_g, hR_g]
    have hd_Φg₁ : deriv (fun s => Φ_fast (g₁ s)) 0 = fderiv ℂ Φ_fast Z₀ v₁ := by
      have hf : HasFDerivAt Φ_fast (fderiv ℂ Φ_fast Z₀) (g₁ 0) := by
        rw [hg₁_0]; exact hΦ_diff.hasFDerivAt
      exact (hf.comp_hasDerivAt 0 hg₁_d).deriv
    have hd_Φg₂ : deriv (fun ζ => Φ_fast (g₂ ζ)) ζ₀ = w₀ * fderiv ℂ Φ_fast Z₀ v₁ := by
      have hf : HasFDerivAt Φ_fast (fderiv ℂ Φ_fast Z₀) (g₂ ζ₀) := by
        rw [hg₂_ζ₀]; exact hΦ_diff.hasFDerivAt
      have hc := (hf.comp_hasDerivAt ζ₀ hg₂_d).deriv
      rw [map_smul, smul_eq_mul] at hc
      exact hc
    rw [hlhs_eq]
    change deriv (Ψ ∘ fun ζ : ℂ => (w₀, ζ, u₀)) ζ₀ = _
    rw [hΨ_g₂, deriv_const_add]
    change deriv (fun ζ => Φ_fast (g₂ ζ)) ζ₀ = w₀ * deriv (fun s => Φ_fast (g₁ s)) 0
    rw [hd_Φg₂, hd_Φg₁]
  -- Assemble fderiv ℂ Ψ
  change fderiv ℂ Ψ (w₀, ζ₀, u₀) (w₀', w₀⁻¹ * w₀', u_flow') = _
  rw [hfderiv_split, hpart_w, hpart_u, hpart_ζ]
  have hcancel_w : (w₀⁻¹ * w₀') *
      (w₀ * deriv (fun s => truncatedTransform T K_budget upper q₀ R₀ x₀
        (fastLeftPart_local S (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ s Z₀))
        (fastRightPart_local S (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ s Z₀))) 0) =
      w₀' * deriv (fun s => truncatedTransform T K_budget upper q₀ R₀ x₀
        (fastLeftPart_local S (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ s Z₀))
        (fastRightPart_local S (lateralFlowScale_local T.geometry S upper q₀ R₀ x₀ s Z₀))) 0 := by
    field_simp [hw₀_ne]
  rw [hcancel_w]
  have hfield_eq := additiveBFieldValue_passageLateralPoint_eq_passageEquation
    T.geometry S upper q₀ R₀ q Q w₀ y u₀
    (u₀ + passageTruncatedTransform T K_budget upper q₀ R₀ q Q w₀ y u₀)
    hlog_q hlog_w₀
  have hEL_Z₀ : fastLeftPart_local S Z₀ = E₀ := by funext i; simp [Z₀, fastLeftPart_local]
  have hHR_Z₀ : fastRightPart_local S Z₀ = H₀ := by funext j; simp [Z₀, fastRightPart_local]
  dsimp only [u_flow', passageTruncatedDrift, passageTruncatedTransform] at hfield_eq ⊢
  unfold normalResidualB_local
  dsimp only [x₀, E₀, H₀, Z₀] at hfield_eq hEL_Z₀ hHR_Z₀ ⊢
  rw [hEL_Z₀, hHR_Z₀, ← hfield_eq, show (passageLateralPoint S q Q w₀ y u₀).2 = u₀ from rfl]
  ring

set_option maxHeartbeats 400000 in
private lemma hasDerivWithinAt_z_trunc_local
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) (K_budget : ℕ)
    {q Q : ℂ} {y : AdditiveBBoundedPoint S} {R : ℝ}
    (hqQ : (q, Q) ∈ additiveWideClockRoom
      (additiveBChargeTheta0 Pc) (additiveBChargeSlope0 S Pc) (additiveBChargeAngle0 Pc) upper)
    (hQ_M : passagePathThreshold_local (passageMargin (additiveBRoomData S))
      (additiveBChargeAngle0 Pc) < ‖Q‖)
    (hy : y ∈ additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius)))
    (hQR : ‖Q‖ ≤ 8 * R) (hR_up : R ≤ 8 * ‖Q‖)
    {u_flow : ℝ → ℂ}
    (hu_flow : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖u_flow τ - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 2 ∧
      HasDerivWithinAt u_flow
        (additiveBPassagePathDeriv (passageMargin (additiveBRoomData S)) q y.1 Q τ *
          passageTruncatedDrift T K_budget upper ‖q‖ (16 * R) q Q
            (additiveBPassagePath (passageMargin (additiveBRoomData S)) q y.1 Q τ) y (u_flow τ))
        (Icc (0 : ℝ) 1) τ) :
    let M := passageMargin (additiveBRoomData S)
    let w_M := additiveBPassagePath M q y.1 Q
    let w_M' := additiveBPassagePathDeriv M q y.1 Q
    let z_trunc : ℝ → ℂ := fun τ =>
      u_flow τ + passageTruncatedTransform T K_budget upper ‖q‖ (16 * R) q Q (w_M τ) y (u_flow τ)
    let g_err : ℝ → ℂ := fun τ =>
      - w_M' τ * normalResidualB_local T K_budget upper ‖q‖ (16 * R)
          (passageLateralPoint S q Q (w_M τ) y (u_flow τ))
          (Fin.append (passageLeftProfiles S q y.1 (w_M τ) y.2.2.1)
            (passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1))
    ∃ z_trunc_deriv : ℝ → ℂ,
      ContinuousOn z_trunc_deriv (Icc (0 : ℝ) 1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt z_trunc (z_trunc_deriv τ) (Icc (0 : ℝ) 1) τ) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        z_trunc_deriv τ = w_M' τ * passageEquation S q Q y (w_M τ) (z_trunc τ) + g_err τ) := by
  intro M w_M w_M' z_trunc g_err
  let D := additiveBRoomData S
  let θ₀ := additiveBChargeTheta0 Pc
  let s₀ := additiveBChargeSlope0 S Pc
  let α₀ := additiveBChargeAngle0 Pc
  have hθ3 : 3 ≤ θ₀ := three_le_additiveBChargeTheta0 Pc
  have hM_pos : 0 < M := by
    unfold M passageMargin
    have h1 : 0 ≤ ∑ j, |((D.leftPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ j, |((D.rightPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hs₀_M : 2 * M + 1 ≤ s₀ := margin_le_additiveBChargeSlope0 Pc
  have hα_pos : 0 < α₀ := additiveBChargeAngle0_pos Pc
  have hα_tilt : 2 * α₀ ≤ T.geometry.tilt / 64 := two_mul_additiveBChargeAngle0_le_tilt Pc
  have hα_sm : 2 * α₀ ≤ 1 / 512 := two_mul_additiveBChargeAngle0_le_inv512 Pc
  obtain ⟨hδ_sm, hδ_tilt, _, _, _, _⟩ := boundedBox_radii_bounds_local P hc' hcc hy
  obtain ⟨_, _, _, _, hw_cont, hw'_cont, hw_pt⟩ :=
    passagePath_polygon_and_deriv_local T.geometry hθ3 hM_pos hs₀_M hα_pos hα_tilt hα_sm
      upper hqQ hQ_M hδ_sm hδ_tilt hQR
  have hlogdiv :=
    passagePath_log_div_eq_sub_local T.geometry hθ3 hM_pos hs₀_M hα_pos hα_tilt hα_sm
      upper hqQ hQ_M hδ_sm hδ_tilt
  have hprof_path :=
    (passageProfile_bounds_and_integral_local S T.geometry hθ3 hs₀_M hα_pos hα_tilt hα_sm
      upper hqQ hQ_M hδ_sm hδ_tilt y.2.1 y.2.2.1 y.2.2.2.1).1
  have hθG : T.geometry.threshold < θ₀ :=
    lt_of_le_of_lt (le_max_right 1 T.geometry.threshold)
      (lt_of_lt_of_le Pc.threshold_large (threshold_le_additiveBChargeTheta0 Pc))
  have hq_in : q ∈ additiveInnerRoom θ₀ α₀ upper := ⟨hqQ.1, hqQ.2.2.2.1⟩
  have hqR : ‖q‖ < 4 * R := by linarith [hqQ.2.1]
  have hq_gt3 : 3 < ‖q‖ := lt_of_lt_of_le (lt_of_le_of_lt hθ3 hqQ.1) (Complex.re_le_norm q)
  have hq_ne : q ≠ 0 := norm_pos_iff.mp (by linarith only [hq_gt3])
  have hw_ne_all : ∀ τ ∈ Icc (0 : ℝ) 1, w_M τ ≠ 0 := fun τ hτ =>
    norm_pos_iff.mp (lt_of_lt_of_le (by linarith only [hq_gt3]) (hw_pt τ hτ).2.2.2.1)
  have hQ_pos : 0 < ‖Q‖ := by linarith only [hq_gt3, hqQ.2.1]
  obtain ⟨hq_thresh, h4qR, _, hlog_q⟩ :=
    innerClock_mem_innerRoom_local T.geometry upper hθG hθ3
      (by linarith only [hα_pos, hα_tilt] : α₀ ≤ T.geometry.tilt / 64)
      (by linarith only [hα_pos, hα_sm] : α₀ ≤ 1 / 512) hq_in hqR
  -- Fast profile path bound < T.fastRadius
  obtain ⟨_, _, _, hfast2⟩ := commonRadii_inside_transformation_local P
  obtain ⟨_, _, _, hf4⟩ := roomFactors_pos D
  have hc'_fast : c' * roomFastPathFactor D ≤ 1 / 2048 :=
    (roomFraction_mul_le_local hc' hcc).2.1
  have hm_fast : min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt ≤
      A.formal.fastRadius := (min_le_left _ _).trans (min_le_right _ _)
  have he_path_lt : roomFastPathFactor D * ‖y.2.2.1‖ < T.fastRadius := by
    have hye : ‖y.2.2.1‖ < 7 / 4 * c' * A.formal.fastRadius :=
      lt_of_lt_of_le (by simpa [mul_assoc] using hy.2.2.1)
        (mul_le_mul_of_nonneg_left hm_fast (by positivity))
    have h1 : roomFastPathFactor D * ‖y.2.2.1‖ ≤
        (7 / 4 * A.formal.fastRadius) * (c' * roomFastPathFactor D) := by
      nlinarith only [hye, hf4, hc']
    have h2 : (7 / 4 * A.formal.fastRadius) * (c' * roomFastPathFactor D) ≤
        (7 / 4 * A.formal.fastRadius) * (1 / 2048) :=
      mul_le_mul_of_nonneg_left hc'_fast (mul_nonneg (by norm_num) A.formal.fastRadius_positive.le)
    have hfA := A.formal.fastRadius_positive
    linarith only [h1, h2, hfast2, hfA]
  have hd_path_lt : roomFastPathFactor D * ‖y.2.2.2.1‖ < T.fastRadius := by
    have hyd : ‖y.2.2.2.1‖ < 7 / 4 * c' * A.formal.fastRadius :=
      lt_of_lt_of_le (by simpa [mul_assoc] using hy.2.2.2.1)
        (mul_le_mul_of_nonneg_left hm_fast (by positivity))
    have h1 : roomFastPathFactor D * ‖y.2.2.2.1‖ ≤
        (7 / 4 * A.formal.fastRadius) * (c' * roomFastPathFactor D) := by
      nlinarith only [hyd, hf4, hc']
    have h2 : (7 / 4 * A.formal.fastRadius) * (c' * roomFastPathFactor D) ≤
        (7 / 4 * A.formal.fastRadius) * (1 / 2048) :=
      mul_le_mul_of_nonneg_left hc'_fast (mul_nonneg (by norm_num) A.formal.fastRadius_positive.le)
    have hfA := A.formal.fastRadius_positive
    linarith only [h1, h2, hfast2, hfA]
  -- Open neighborhood U_Ψ in ℂ × ℂ × ℂ and holomorphic lift Ψ
  let W_poly := additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
    T.geometry.tilt ‖q‖ (16 * R) upper
  let U_Ψ : Set (ℂ × ℂ × ℂ) :=
    {p | p.1 ∈ W_poly ∧
      ‖logLeftProfiles_local S q y.1 p.2.1 y.2.2.1‖ < T.fastRadius ∧
      ‖logRightProfiles_local S q Q y.1 p.2.1 y.2.2.2.1‖ < T.fastRadius ∧
      ‖p.2.2 - (S.stateCenter : ℂ)‖ < T.stateRadius}
  have hU_Ψ_open : IsOpen U_Ψ := by
    have h1 : IsOpen {p : ℂ × ℂ × ℂ | p.1 ∈ W_poly} :=
      (isOpen_additivePolygon_local _ _ _ _ _ _ _).preimage continuous_fst
    have hcL : Continuous (fun p : ℂ × ℂ × ℂ => logLeftProfiles_local S q y.1 p.2.1 y.2.2.1) := by
      rw [continuous_pi_iff]; intro j; unfold logLeftProfiles_local; fun_prop
    have hcR : Continuous (fun p : ℂ × ℂ × ℂ => logRightProfiles_local S q Q y.1 p.2.1 y.2.2.2.1) := by
      rw [continuous_pi_iff]; intro j; unfold logRightProfiles_local; fun_prop
    have h2 : IsOpen {p : ℂ × ℂ × ℂ |
        ‖logLeftProfiles_local S q y.1 p.2.1 y.2.2.1‖ < T.fastRadius} :=
      isOpen_lt (continuous_norm.comp hcL) continuous_const
    have h3 : IsOpen {p : ℂ × ℂ × ℂ |
        ‖logRightProfiles_local S q Q y.1 p.2.1 y.2.2.2.1‖ < T.fastRadius} :=
      isOpen_lt (continuous_norm.comp hcR) continuous_const
    have h4 : IsOpen {p : ℂ × ℂ × ℂ | ‖p.2.2 - (S.stateCenter : ℂ)‖ < T.stateRadius} :=
      isOpen_lt (continuous_norm.comp ((continuous_snd.comp continuous_snd).sub continuous_const))
        continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  let Ψ := liftTruncatedState_local T K_budget upper ‖q‖ (16 * R) q Q y
  have hΨ_an : AnalyticOnNhd ℂ Ψ U_Ψ := by
    intro p₀ ⟨hp_poly, hp_L, hp_R, hp_u⟩
    have hx_dom : passageLateralPoint S q Q p₀.1 y p₀.2.2 ∈
        additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
          T.stateRadius upper ‖q‖ (16 * R) :=
      passageLateralPoint_mem_parameterDomain_local P hc' hcc Pc upper hq_in hqR hQ_pos hR_up
        hy hp_poly hp_u
    have hw_an : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.1) p₀ := analyticAt_fst
    have hζ_an : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.1) p₀ :=
      analyticAt_fst.comp analyticAt_snd
    have hu_an : AnalyticAt ℂ (fun p : ℂ × ℂ × ℂ => p.2.2) p₀ :=
      analyticAt_snd.comp analyticAt_snd
    have hlat_an : AnalyticAt ℂ
        (fun p : ℂ × ℂ × ℂ => passageLateralPoint S q Q p.1 y p.2.2) p₀ := by
      unfold passageLateralPoint
      exact ((analyticAt_const.prod (hw_an.prod analyticAt_const)).prod hu_an)
    have hL_an : AnalyticAt ℂ
        (fun p : ℂ × ℂ × ℂ => logLeftProfiles_local S q y.1 p.2.1 y.2.2.1) p₀ := by
      apply AnalyticAt.pi; intro j; unfold logLeftProfiles_local
      exact (analyticAt_const.mul ((analyticAt_const.mul (hζ_an.sub analyticAt_const)).cexp)).mul
        ((analyticAt_const.mul ((hζ_an.cexp.add
          (analyticAt_const.mul (hζ_an.sub analyticAt_const))).sub analyticAt_const)).cexp)
    have hR_an : AnalyticAt ℂ
        (fun p : ℂ × ℂ × ℂ => logRightProfiles_local S q Q y.1 p.2.1 y.2.2.2.1) p₀ := by
      apply AnalyticAt.pi; intro j; unfold logRightProfiles_local
      exact (analyticAt_const.mul ((analyticAt_const.mul (hζ_an.sub analyticAt_const)).cexp)).mul
        ((analyticAt_const.mul (analyticAt_const.sub (hζ_an.cexp.add
          (analyticAt_const.mul (hζ_an.sub analyticAt_const))))).cexp)
    let arg_Ψ : ℂ × ℂ × ℂ →
        AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count :=
      fun p => (passageLateralPoint S q Q p.1 y p.2.2,
        logLeftProfiles_local S q y.1 p.2.1 y.2.2.1,
        logRightProfiles_local S q Q y.1 p.2.1 y.2.2.2.1)
    have harg_an : AnalyticAt ℂ arg_Ψ p₀ := hlat_an.prod (hL_an.prod hR_an)
    have htr_an : AnalyticAt ℂ
        (fun p : ℂ × ℂ × ℂ => truncatedTransform T K_budget upper ‖q‖ (16 * R)
          (passageLateralPoint S q Q p.1 y p.2.2)
          (logLeftProfiles_local S q y.1 p.2.1 y.2.2.1)
          (logRightProfiles_local S q Q y.1 p.2.1 y.2.2.2.1)) p₀ :=
      (truncatedTransform_analytic T K_budget upper hq_thresh h4qR (arg_Ψ p₀)
        ⟨hx_dom, hp_L, hp_R⟩).comp harg_an
    dsimp only [Ψ]
    unfold liftTruncatedState_local
    exact hu_an.add htr_an
  -- Curve γ(τ) := (w_M τ, log(w_M τ), u_flow τ)
  let γ : ℝ → ℂ × ℂ × ℂ := fun τ => (w_M τ, Complex.log (w_M τ), u_flow τ)
  have hprof_log_eq : ∀ τ ∈ Icc (0 : ℝ) 1,
      logLeftProfiles_local S q y.1 (Complex.log (w_M τ)) y.2.2.1 =
        passageLeftProfiles S q y.1 (w_M τ) y.2.2.1 ∧
      logRightProfiles_local S q Q y.1 (Complex.log (w_M τ)) y.2.2.2.1 =
        passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1 := by
    intro τ hτ
    have hexp : Complex.exp (Complex.log (w_M τ)) = w_M τ := Complex.exp_log (hw_ne_all τ hτ)
    have hld := (hlogdiv τ hτ).2
    have hact_eq : Complex.exp (Complex.log (w_M τ)) +
        y.1 * q * (Complex.log (w_M τ) - Complex.log q) =
        AdditiveA.complexAction q y.1 (w_M τ) := by
      unfold AdditiveA.complexAction
      rw [hexp, ← hld]
    refine ⟨?_, ?_⟩
    · funext j; unfold logLeftProfiles_local passageLeftProfiles; rw [hact_eq]
    · funext j; unfold logRightProfiles_local passageRightProfiles; rw [hact_eq]
  have hγ_mem : ∀ τ ∈ Icc (0 : ℝ) 1, γ τ ∈ U_Ψ := by
    intro τ hτ
    obtain ⟨hEL_eq, hHR_eq⟩ := hprof_log_eq τ hτ
    obtain ⟨_, hE_bd, hH_bd⟩ := hprof_path τ hτ
    have hu_bd := (hu_flow τ hτ).1
    have hTs := T.stateRadius_positive
    refine ⟨(hw_pt τ hτ).1, ?_, ?_, ?_⟩
    · dsimp [γ]; rw [hEL_eq]; exact lt_of_le_of_lt hE_bd he_path_lt
    · dsimp [γ]; rw [hHR_eq]; exact lt_of_le_of_lt hH_bd hd_path_lt
    · dsimp [γ]; linarith only [hu_bd, hTs]
  have hΨ_γ : ∀ τ ∈ Icc (0 : ℝ) 1, Ψ (γ τ) = z_trunc τ := by
    intro τ hτ
    obtain ⟨hEL_eq, hHR_eq⟩ := hprof_log_eq τ hτ
    dsimp [Ψ, liftTruncatedState_local, γ, z_trunc, passageTruncatedTransform]
    rw [hEL_eq, hHR_eq]
  let u_flow' : ℝ → ℂ := fun τ =>
    w_M' τ * passageTruncatedDrift T K_budget upper ‖q‖ (16 * R) q Q (w_M τ) y (u_flow τ)
  let γ' : ℝ → ℂ × ℂ × ℂ := fun τ => (w_M' τ, (w_M τ)⁻¹ * w_M' τ, u_flow' τ)
  let z_trunc_deriv : ℝ → ℂ := fun τ => fderiv ℂ Ψ (γ τ) (γ' τ)
  -- Continuity of z_trunc_deriv on Icc 0 1
  have hu_cont : ContinuousOn u_flow (Icc (0 : ℝ) 1) :=
    fun τ hτ => (hu_flow τ hτ).2.continuousWithinAt
  have hlog_w_cont : ContinuousOn (fun τ : ℝ => Complex.log (w_M τ)) (Icc (0 : ℝ) 1) :=
    fun τ hτ => (Complex.hasDerivAt_log (hw_pt τ hτ).2.1).continuousAt.comp_continuousWithinAt
      (hw_cont τ hτ)
  have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) :=
    hw_cont.prodMk (hlog_w_cont.prodMk hu_cont)
  have hu'_cont : ContinuousOn u_flow' (Icc (0 : ℝ) 1) := by
    have hdr_an_all : ∀ τ ∈ Icc (0 : ℝ) 1,
        (passageLateralPoint S q Q (w_M τ) y (u_flow τ),
          passageLeftProfiles S q y.1 (w_M τ) y.2.2.1,
          passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1) ∈
          {z : AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count |
            z.1 ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
              T.stateRadius upper ‖q‖ (16 * R) ∧
            ‖z.2.1‖ < T.fastRadius ∧ ‖z.2.2‖ < T.fastRadius} := by
      intro τ hτ
      obtain ⟨_, hL, hR, hu⟩ := hγ_mem τ hτ
      obtain ⟨hEL_eq, hHR_eq⟩ := hprof_log_eq τ hτ
      dsimp [γ] at hL hR hu
      rw [hEL_eq] at hL; rw [hHR_eq] at hR
      exact ⟨passageLateralPoint_mem_parameterDomain_local P hc' hcc Pc upper hq_in hqR hQ_pos hR_up
        hy (hw_pt τ hτ).1 hu, hL, hR⟩
    have hlat_c : ContinuousOn (fun τ : ℝ => passageLateralPoint S q Q (w_M τ) y (u_flow τ))
        (Icc (0 : ℝ) 1) :=
      (continuousOn_const.prodMk (hw_cont.prodMk continuousOn_const)).prodMk hu_cont
    have hE_c : ContinuousOn (fun τ : ℝ => passageLeftProfiles S q y.1 (w_M τ) y.2.2.1)
        (Icc (0 : ℝ) 1) := by
      refine ContinuousOn.congr ?_ fun τ hτ => (hprof_log_eq τ hτ).1.symm
      rw [continuousOn_pi]; intro j; unfold logLeftProfiles_local
      exact (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hlog_w_cont.sub continuousOn_const)))).mul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (((Complex.continuous_exp.comp_continuousOn hlog_w_cont).add
            (continuousOn_const.mul (hlog_w_cont.sub continuousOn_const))).sub continuousOn_const)))
    have hH_c : ContinuousOn (fun τ : ℝ => passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1)
        (Icc (0 : ℝ) 1) := by
      refine ContinuousOn.congr ?_ fun τ hτ => (hprof_log_eq τ hτ).2.symm
      rw [continuousOn_pi]; intro j; unfold logRightProfiles_local
      exact (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hlog_w_cont.sub continuousOn_const)))).mul
        (Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (continuousOn_const.sub ((Complex.continuous_exp.comp_continuousOn hlog_w_cont).add
            (continuousOn_const.mul (hlog_w_cont.sub continuousOn_const))))))
    have hdr_comp_c : ContinuousOn
        (fun τ : ℝ => truncatedDrift T K_budget upper ‖q‖ (16 * R)
          (passageLateralPoint S q Q (w_M τ) y (u_flow τ))
          (passageLeftProfiles S q y.1 (w_M τ) y.2.2.1)
          (passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1))
        (Icc (0 : ℝ) 1) := by
      show ContinuousOn
        ((fun z : AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count =>
            truncatedDrift T K_budget upper ‖q‖ (16 * R) z.1 z.2.1 z.2.2) ∘
          (fun τ : ℝ => (passageLateralPoint S q Q (w_M τ) y (u_flow τ),
            passageLeftProfiles S q y.1 (w_M τ) y.2.2.1,
            passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1)))
        (Icc (0 : ℝ) 1)
      exact (truncatedDrift_analytic T K_budget upper hq_thresh h4qR).continuousOn.comp
        (hlat_c.prodMk (hE_c.prodMk hH_c)) (fun τ hτ => hdr_an_all τ hτ)
    exact hw'_cont.mul hdr_comp_c
  have hγ'_cont : ContinuousOn γ' (Icc (0 : ℝ) 1) :=
    hw'_cont.prodMk (((hw_cont.inv₀ hw_ne_all).mul hw'_cont).prodMk hu'_cont)
  have hfΨ_c : ContinuousOn (fun τ : ℝ => fderiv ℂ Ψ (γ τ)) (Icc (0 : ℝ) 1) := by
    show ContinuousOn ((fderiv ℂ Ψ) ∘ γ) (Icc (0 : ℝ) 1)
    exact (hΨ_an.fderiv_of_isOpen hU_Ψ_open).continuousOn.comp hγ_cont (fun τ hτ => hγ_mem τ hτ)
  have hz'_cont : ContinuousOn z_trunc_deriv (Icc (0 : ℝ) 1) :=
    hfΨ_c.clm_apply hγ'_cont
  -- HasDerivWithinAt of z_trunc along Icc 0 1
  have hz_deriv : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt z_trunc (z_trunc_deriv τ) (Icc (0 : ℝ) 1) τ := by
    intro τ hτ
    have hlog_d : HasDerivWithinAt (fun s : ℝ => Complex.log (w_M s))
        ((w_M τ)⁻¹ * w_M' τ) (Icc (0 : ℝ) 1) τ :=
      (Complex.hasDerivAt_log (hw_pt τ hτ).2.1).comp_hasDerivWithinAt τ
        (hw_pt τ hτ).2.2.2.2.2.2
    have hγ_d : HasDerivWithinAt γ (γ' τ) (Icc (0 : ℝ) 1) τ :=
      (hw_pt τ hτ).2.2.2.2.2.2.prodMk (hlog_d.prodMk (hu_flow τ hτ).2)
    have hΨ_d : HasFDerivAt Ψ ((fderiv ℂ Ψ (γ τ)).restrictScalars ℝ) (γ τ) :=
      (hΨ_an (γ τ) (hγ_mem τ hτ)).differentiableAt.hasFDerivAt.restrictScalars ℝ
    have hcomp : HasDerivWithinAt (fun s : ℝ => Ψ (γ s)) (z_trunc_deriv τ) (Icc (0 : ℝ) 1) τ := by
      simpa [Function.comp_def, z_trunc_deriv] using
        HasFDerivAt.comp_hasDerivWithinAt (x := τ) hΨ_d hγ_d
    exact hcomp.congr (fun s hs => (hΨ_γ s hs).symm) (hΨ_γ τ hτ).symm
  -- Identify z_trunc_deriv τ via fderiv_liftTruncatedState_eq_local
  refine ⟨z_trunc_deriv, hz'_cont, hz_deriv, fun τ hτ => ?_⟩
  obtain ⟨hEL_eq, hHR_eq⟩ := hprof_log_eq τ hτ
  have hp₀_mem : γ τ ∈ U_Ψ := hγ_mem τ hτ
  have hlog_w₀ : T.geometry.logarithm upper ‖q‖ (16 * R) (w_M τ) = Complex.log (w_M τ) :=
    Hilbert16.AdditiveA.lateral_logarithm_eq_log T.geometry upper hq_thresh h4qR
      (hw_pt τ hτ).1 (hw_pt τ hτ).2.2.1
  have hx_dom : passageLateralPoint S q Q (w_M τ) y (u_flow τ) ∈
      additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
        T.stateRadius upper ‖q‖ (16 * R) :=
    passageLateralPoint_mem_parameterDomain_local P hc' hcc Pc upper hq_in hqR hQ_pos hR_up
      hy hp₀_mem.1 hp₀_mem.2.2.2
  have hE₀_lt : ‖passageLeftProfiles S q y.1 (w_M τ) y.2.2.1‖ < T.fastRadius := by
    rw [← hEL_eq]; exact hp₀_mem.2.1
  have hH₀_lt : ‖passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1‖ < T.fastRadius := by
    rw [← hHR_eq]; exact hp₀_mem.2.2.1
  exact fderiv_liftTruncatedState_eq_local T K_budget upper hq_thresh h4qR hq_ne
    (hw_ne_all τ hτ) hlog_q hlog_w₀ hEL_eq hHR_eq hx_dom hE₀_lt hH₀_lt
    (hΨ_an _ hp₀_mem).differentiableAt

private lemma passageFastProfiles_chargeFactorization_local
    (S : AdditiveBSpec) {s₀ r_fast : ℝ}
    (hs₀_M : 2 * passageMargin (additiveBRoomData S) + 1 ≤ s₀)
    {q Q δ w_pt A_pt : ℂ}
    (hq_gt3 : 3 < ‖q‖) (hQ_gt4 : 4 < ‖Q‖)
    (hgap_s₀ : s₀ * Real.log ‖Q‖ < (Q - q).re)
    (hw_lo : ‖q‖ / 2 ≤ ‖w_pt‖) (hw_hi : ‖w_pt‖ ≤ 2 * ‖Q‖)
    (hact_eq : AdditiveA.complexAction q δ w_pt = A_pt)
    {e_in : ComplexSpace S.left.count} {d_in : ComplexSpace S.right.count}
    (he_sup : ‖passageLeftProfiles S q δ w_pt e_in‖ < r_fast)
    (hd_sup : ‖passageRightProfiles S q Q δ w_pt d_in‖ < r_fast)
    (he_in : ‖e_in‖ < r_fast) (hd_in : ‖d_in‖ < r_fast) :
    ∃ (e_τ : ComplexSpace S.left.count) (d_τ : ComplexSpace S.right.count) (X_τ Y_τ : ℂ),
      ‖e_τ‖ < r_fast ∧
      ‖d_τ‖ < r_fast ∧
      ‖X_τ‖ ≤ 1 ∧
      ‖Y_τ‖ ≤ 1 ∧
      ‖X_τ * Y_τ‖ ≤ 1 / ‖Q‖ ∧
      ‖X_τ * Y_τ‖ ≤ (1 + ‖Q‖) ^ (2 * passageMargin (additiveBRoomData S)) *
        ‖Complex.exp (-(Q - q))‖ ∧
      Fin.append (fun i => e_τ i * X_τ ^ S.left.weight i)
        (fun j => d_τ j * Y_τ ^ S.right.weight j) =
        Fin.append (passageLeftProfiles S q δ w_pt e_in)
          (passageRightProfiles S q Q δ w_pt d_in) := by
  let M := passageMargin (additiveBRoomData S)
  let β_sum : ℝ := ∑ i : Fin S.left.count, |((S.leftPower i : ℚ) : ℝ)|
  let ν_sum : ℝ := ∑ j : Fin S.right.count, |((S.rightPower j : ℚ) : ℝ)|
  have hβ_nn : 0 ≤ β_sum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hν_nn : 0 ≤ ν_sum := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM_pos : 0 < M := by
    change 0 < 2 + β_sum + ν_sum
    linarith only [hβ_nn, hν_nn]
  have hQ_pos : 0 < ‖Q‖ := by linarith only [hQ_gt4]
  have hw_pos : 0 < ‖w_pt‖ := by linarith only [hq_gt3, hw_lo]
  let B_L : ℝ := (4 * ‖Q‖) ^ β_sum
  let B_R : ℝ := (4 * ‖Q‖) ^ ν_sum
  have h4Q_gt1 : 1 < 4 * ‖Q‖ := by linarith only [hQ_gt4]
  have hBL_ge1 : 1 ≤ B_L := Real.one_le_rpow h4Q_gt1.le hβ_nn
  have hBR_ge1 : 1 ≤ B_R := Real.one_le_rpow h4Q_gt1.le hν_nn
  have hBL_pos : 0 < B_L := lt_of_lt_of_le zero_lt_one hBL_ge1
  have hBR_pos : 0 < B_R := lt_of_lt_of_le zero_lt_one hBR_ge1
  have hBLR_prod : B_L * B_R = (4 * ‖Q‖) ^ (β_sum + ν_sum) :=
    (Real.rpow_add (by linarith only [hQ_gt4]) β_sum ν_sum).symm
  have hβν_le_M : β_sum + ν_sum ≤ M := by
    change β_sum + ν_sum ≤ 2 + β_sum + ν_sum
    linarith
  have hBLR_le_Q2M : B_L * B_R ≤ ‖Q‖ ^ (2 * M) := by
    calc B_L * B_R = (4 * ‖Q‖) ^ (β_sum + ν_sum) := hBLR_prod
      _ ≤ (4 * ‖Q‖) ^ M := Real.rpow_le_rpow_of_exponent_le h4Q_gt1.le hβν_le_M
      _ ≤ (‖Q‖ ^ (2 : ℕ)) ^ M :=
          Real.rpow_le_rpow (by positivity) (by nlinarith only [hQ_gt4]) hM_pos.le
      _ = ‖Q‖ ^ (2 * M) := by
          rw [← Real.rpow_natCast ‖Q‖ 2, ← Real.rpow_mul hQ_pos.le]; norm_num
  have hBLR_le_1Q : B_L * B_R ≤ (1 + ‖Q‖) ^ (2 * M) := by
    calc B_L * B_R = (4 * ‖Q‖) ^ (β_sum + ν_sum) := hBLR_prod
      _ ≤ (4 * ‖Q‖) ^ M := Real.rpow_le_rpow_of_exponent_le h4Q_gt1.le hβν_le_M
      _ ≤ ((1 + ‖Q‖) ^ (2 : ℕ)) ^ M :=
          Real.rpow_le_rpow (by positivity) (by nlinarith only [hQ_gt4]) hM_pos.le
      _ = (1 + ‖Q‖) ^ (2 * M) := by
          rw [← Real.rpow_natCast (1 + ‖Q‖) 2, ← Real.rpow_mul (by linarith only [hQ_pos])]; norm_num
  have hprod_le_invQ : (B_L * B_R) * ‖Complex.exp (-(Q - q))‖ ≤ 1 / ‖Q‖ := by
    rw [Complex.norm_exp, Complex.neg_re]
    have hlog_pos : 0 < Real.log ‖Q‖ := Real.log_pos (by linarith only [hQ_gt4])
    have hgap : (2 * M + 1) * Real.log ‖Q‖ < (Q - q).re :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs₀_M hlog_pos.le) hgap_s₀
    calc (B_L * B_R) * Real.exp (-(Q - q).re)
        ≤ ‖Q‖ ^ (2 * M) * Real.exp (-((2 * M + 1) * Real.log ‖Q‖)) :=
          mul_le_mul hBLR_le_Q2M (Real.exp_le_exp.mpr (by linarith only [hgap]))
            (Real.exp_pos _).le (Real.rpow_nonneg hQ_pos.le _)
      _ = Real.exp (Real.log ‖Q‖ * (2 * M)) * Real.exp (-((2 * M + 1) * Real.log ‖Q‖)) := by
          rw [Real.rpow_def_of_pos hQ_pos]
      _ = Real.exp (-Real.log ‖Q‖) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = 1 / ‖Q‖ := by
          rw [Real.exp_neg, Real.exp_log hQ_pos, one_div]
  -- Left factor (e_τ, X_τ)
  have hL_fac : ∃ (e_τ : ComplexSpace S.left.count) (X_τ : ℂ),
      ‖e_τ‖ < r_fast ∧ ‖X_τ‖ ≤ 1 ∧
      ‖X_τ‖ ≤ B_L * Real.exp (-(A_pt - q).re) ∧
      (∀ i, e_τ i * X_τ ^ S.left.weight i = passageLeftProfiles S q δ w_pt e_in i) := by
    by_cases hL_case : 1 < B_L * Real.exp (-(A_pt - q).re)
    · refine ⟨passageLeftProfiles S q δ w_pt e_in, 1, he_sup,
        by rw [norm_one], by rw [norm_one]; exact hL_case.le, fun i => by simp⟩
    · have hL_le : B_L * Real.exp (-(A_pt - q).re) ≤ 1 := not_lt.mp hL_case
      let X_τ : ℂ := (B_L : ℂ) * Complex.exp (-(A_pt - q))
      let e_τ : ComplexSpace S.left.count := fun i =>
        e_in i *
          Complex.exp (((S.leftPower i : ℚ) : ℂ) * (Complex.log w_pt - Complex.log q)) /
          (B_L : ℂ) ^ S.left.weight i
      have hX_norm : ‖X_τ‖ = B_L * Real.exp (-(A_pt - q).re) := by
        dsimp only [X_τ]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hBL_pos.le,
          Complex.norm_exp, Complex.neg_re]
      have he_le : ‖e_τ‖ ≤ ‖e_in‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg e_in)).mpr fun i => ?_
        dsimp only [e_τ]
        rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hBL_pos.le]
        have hlog1 : Real.log ‖w_pt‖ - Real.log ‖q‖ ≤ Real.log (4 * ‖Q‖) := by
          have hle : ‖w_pt‖ ≤ 4 * ‖Q‖ * ‖q‖ := by nlinarith only [hq_gt3, hQ_gt4, hw_hi]
          have hl := Real.log_le_log hw_pos hle
          rw [Real.log_mul (by positivity) (by linarith only [hq_gt3])] at hl
          linarith only [hl]
        have hlog2 : Real.log ‖q‖ - Real.log ‖w_pt‖ ≤ Real.log (4 * ‖Q‖) := by
          have hle : ‖q‖ ≤ 4 * ‖Q‖ * ‖w_pt‖ := by nlinarith only [hq_gt3, hQ_gt4, hw_lo]
          have hl := Real.log_le_log (by linarith only [hq_gt3]) hle
          rw [Real.log_mul (by positivity) hw_pos.ne'] at hl
          linarith only [hl]
        have habs_log : |Real.log ‖w_pt‖ - Real.log ‖q‖| ≤ Real.log (4 * ‖Q‖) :=
          abs_le.mpr ⟨by linarith only [hlog2], hlog1⟩
        have hexp_le : ‖Complex.exp (((S.leftPower i : ℚ) : ℂ) *
            (Complex.log w_pt - Complex.log q))‖ ≤ B_L := by
          rw [Complex.norm_exp]
          have hre : (((S.leftPower i : ℚ) : ℂ) * (Complex.log w_pt - Complex.log q)).re =
              ((S.leftPower i : ℚ) : ℝ) * (Real.log ‖w_pt‖ - Real.log ‖q‖) := by
            simp [Complex.mul_re, Complex.sub_re, Complex.log_re]
          rw [hre]
          have hi_le : |((S.leftPower i : ℚ) : ℝ)| ≤ β_sum :=
            Finset.single_le_sum
              (f := fun l : Fin S.left.count => |((S.leftPower l : ℚ) : ℝ)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
          have hprod : ((S.leftPower i : ℚ) : ℝ) * (Real.log ‖w_pt‖ - Real.log ‖q‖) ≤
              Real.log (4 * ‖Q‖) * β_sum := by
            calc ((S.leftPower i : ℚ) : ℝ) * (Real.log ‖w_pt‖ - Real.log ‖q‖)
                ≤ |((S.leftPower i : ℚ) : ℝ) * (Real.log ‖w_pt‖ - Real.log ‖q‖)| := le_abs_self _
              _ = |((S.leftPower i : ℚ) : ℝ)| * |Real.log ‖w_pt‖ - Real.log ‖q‖| := abs_mul _ _
              _ ≤ β_sum * Real.log (4 * ‖Q‖) :=
                  mul_le_mul hi_le habs_log (abs_nonneg _) hβ_nn
              _ = Real.log (4 * ‖Q‖) * β_sum := mul_comm _ _
          exact (Real.exp_le_exp.mpr hprod).trans_eq
            (Real.rpow_def_of_pos (by positivity) β_sum).symm
        have hpow_ge : B_L ≤ B_L ^ S.left.weight i := by
          calc B_L = B_L ^ 1 := (pow_one B_L).symm
            _ ≤ B_L ^ S.left.weight i := pow_le_pow_right₀ hBL_ge1 (S.left.positive i)
        rw [div_le_iff₀ (pow_pos hBL_pos _)]
        calc ‖e_in i‖ * ‖Complex.exp _‖
            ≤ ‖e_in‖ * B_L :=
              mul_le_mul (norm_le_pi_norm e_in i) hexp_le (norm_nonneg _) (norm_nonneg _)
          _ ≤ ‖e_in‖ * B_L ^ S.left.weight i :=
              mul_le_mul_of_nonneg_left hpow_ge (norm_nonneg _)
      refine ⟨e_τ, X_τ, lt_of_le_of_lt he_le he_in, hX_norm ▸ hL_le, hX_norm.le, fun i => ?_⟩
      dsimp only [e_τ, X_τ]
      unfold passageLeftProfiles
      have hBL_c_ne : ((B_L : ℂ) ^ S.left.weight i) ≠ 0 :=
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hBL_pos.ne')
      rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ hBL_c_ne,
        ← Complex.exp_nat_mul, hact_eq]
      congr 2
      ring
  -- Right factor (d_τ, Y_τ)
  have hR_fac : ∃ (d_τ : ComplexSpace S.right.count) (Y_τ : ℂ),
      ‖d_τ‖ < r_fast ∧ ‖Y_τ‖ ≤ 1 ∧
      ‖Y_τ‖ ≤ B_R * Real.exp (-(Q - A_pt).re) ∧
      (∀ j, d_τ j * Y_τ ^ S.right.weight j = passageRightProfiles S q Q δ w_pt d_in j) := by
    by_cases hR_case : 1 < B_R * Real.exp (-(Q - A_pt).re)
    · refine ⟨passageRightProfiles S q Q δ w_pt d_in, 1, hd_sup,
        by rw [norm_one], by rw [norm_one]; exact hR_case.le, fun j => by simp⟩
    · have hR_le : B_R * Real.exp (-(Q - A_pt).re) ≤ 1 := not_lt.mp hR_case
      let Y_τ : ℂ := (B_R : ℂ) * Complex.exp (-(Q - A_pt))
      let d_τ : ComplexSpace S.right.count := fun j =>
        d_in j *
          Complex.exp (((S.rightPower j : ℚ) : ℂ) * (Complex.log w_pt - Complex.log Q)) /
          (B_R : ℂ) ^ S.right.weight j
      have hY_norm : ‖Y_τ‖ = B_R * Real.exp (-(Q - A_pt).re) := by
        dsimp only [Y_τ]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hBR_pos.le,
          Complex.norm_exp, Complex.neg_re]
      have hd_le : ‖d_τ‖ ≤ ‖d_in‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg d_in)).mpr fun j => ?_
        dsimp only [d_τ]
        rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hBR_pos.le]
        have hlog1 : Real.log ‖w_pt‖ - Real.log ‖Q‖ ≤ Real.log (4 * ‖Q‖) := by
          have hle : ‖w_pt‖ ≤ 4 * ‖Q‖ * ‖Q‖ := by nlinarith only [hQ_gt4, hw_hi]
          have hl := Real.log_le_log hw_pos hle
          rw [Real.log_mul (by positivity) hQ_pos.ne'] at hl
          linarith only [hl]
        have hlog2 : Real.log ‖Q‖ - Real.log ‖w_pt‖ ≤ Real.log (4 * ‖Q‖) := by
          have hle : ‖Q‖ ≤ 4 * ‖Q‖ * ‖w_pt‖ := by nlinarith only [hq_gt3, hQ_gt4, hw_lo]
          have hl := Real.log_le_log hQ_pos hle
          rw [Real.log_mul (by positivity) hw_pos.ne'] at hl
          linarith only [hl]
        have habs_log : |Real.log ‖w_pt‖ - Real.log ‖Q‖| ≤ Real.log (4 * ‖Q‖) :=
          abs_le.mpr ⟨by linarith only [hlog2], hlog1⟩
        have hexp_le : ‖Complex.exp (((S.rightPower j : ℚ) : ℂ) *
            (Complex.log w_pt - Complex.log Q))‖ ≤ B_R := by
          rw [Complex.norm_exp]
          have hre : (((S.rightPower j : ℚ) : ℂ) * (Complex.log w_pt - Complex.log Q)).re =
              ((S.rightPower j : ℚ) : ℝ) * (Real.log ‖w_pt‖ - Real.log ‖Q‖) := by
            simp [Complex.mul_re, Complex.sub_re, Complex.log_re]
          rw [hre]
          have hj_le : |((S.rightPower j : ℚ) : ℝ)| ≤ ν_sum :=
            Finset.single_le_sum
              (f := fun l : Fin S.right.count => |((S.rightPower l : ℚ) : ℝ)|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
          have hprod : ((S.rightPower j : ℚ) : ℝ) * (Real.log ‖w_pt‖ - Real.log ‖Q‖) ≤
              Real.log (4 * ‖Q‖) * ν_sum := by
            calc ((S.rightPower j : ℚ) : ℝ) * (Real.log ‖w_pt‖ - Real.log ‖Q‖)
                ≤ |((S.rightPower j : ℚ) : ℝ) * (Real.log ‖w_pt‖ - Real.log ‖Q‖)| := le_abs_self _
              _ = |((S.rightPower j : ℚ) : ℝ)| * |Real.log ‖w_pt‖ - Real.log ‖Q‖| := abs_mul _ _
              _ ≤ ν_sum * Real.log (4 * ‖Q‖) :=
                  mul_le_mul hj_le habs_log (abs_nonneg _) hν_nn
              _ = Real.log (4 * ‖Q‖) * ν_sum := mul_comm _ _
          exact (Real.exp_le_exp.mpr hprod).trans_eq
            (Real.rpow_def_of_pos (by positivity) ν_sum).symm
        have hpow_ge : B_R ≤ B_R ^ S.right.weight j := by
          calc B_R = B_R ^ 1 := (pow_one B_R).symm
            _ ≤ B_R ^ S.right.weight j := pow_le_pow_right₀ hBR_ge1 (S.right.positive j)
        rw [div_le_iff₀ (pow_pos hBR_pos _)]
        calc ‖d_in j‖ * ‖Complex.exp _‖
            ≤ ‖d_in‖ * B_R :=
              mul_le_mul (norm_le_pi_norm d_in j) hexp_le (norm_nonneg _) (norm_nonneg _)
          _ ≤ ‖d_in‖ * B_R ^ S.right.weight j :=
              mul_le_mul_of_nonneg_left hpow_ge (norm_nonneg _)
      refine ⟨d_τ, Y_τ, lt_of_le_of_lt hd_le hd_in, hY_norm ▸ hR_le, hY_norm.le, fun j => ?_⟩
      dsimp only [d_τ, Y_τ]
      unfold passageRightProfiles
      have hBR_c_ne : ((B_R : ℂ) ^ S.right.weight j) ≠ 0 :=
        pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hBR_pos.ne')
      rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ hBR_c_ne,
        ← Complex.exp_nat_mul, hact_eq]
      congr 2
      ring
  obtain ⟨e_τ, X_τ, he_τ, hX1, hX_bd, heX_eq⟩ := hL_fac
  obtain ⟨d_τ, Y_τ, hd_τ, hY1, hY_bd, hdY_eq⟩ := hR_fac
  have hXY_prod : ‖X_τ * Y_τ‖ ≤ (B_L * B_R) * ‖Complex.exp (-(Q - q))‖ := by
    rw [norm_mul, Complex.norm_exp, Complex.neg_re]
    calc ‖X_τ‖ * ‖Y_τ‖
        ≤ (B_L * Real.exp (-(A_pt - q).re)) * (B_R * Real.exp (-(Q - A_pt).re)) :=
          mul_le_mul hX_bd hY_bd (norm_nonneg _) (by positivity)
      _ = (B_L * B_R) * (Real.exp (-(A_pt - q).re) * Real.exp (-(Q - A_pt).re)) := by ring
      _ = (B_L * B_R) * Real.exp (-(Q - q).re) := by
          rw [← Real.exp_add]
          congr 2
          simp [Complex.sub_re]
  refine ⟨e_τ, d_τ, X_τ, Y_τ, he_τ, hd_τ, hX1, hY1,
    hXY_prod.trans hprod_le_invQ,
    hXY_prod.trans (mul_le_mul_of_nonneg_right hBLR_le_1Q (norm_nonneg _)), ?_⟩
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [Fin.append_left]; exact heX_eq i
  · simp only [Fin.append_right]; exact hdY_eq j

set_option maxHeartbeats 400000 in
/-- Step (d): Residual Taylor/balance cancellation and Gronwall approximation between `Pc.output`
and the outer transformed endpoint of any trajectory `u_flow` solving the truncated residual
passage problem through charge budget `K_budget` at internal polygon anchor `16 * R`.
Source: `06-additive.tex:1120–1145`. -/
private lemma additiveB_truncated_flow_gronwall_bound
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) (K_budget : ℕ) :
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let M := passageMargin (additiveBRoomData S)
    let box := additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∃ (T_cut constant : ℝ), 0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T_cut < ‖Q‖ →
        ∀ y ∈ box, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
          ∀ u_flow : ℝ → ℂ,
            u_flow 0 +
                passageTruncatedTransform T K_budget upper ‖q‖ (16 * R) q Q q y (u_flow 0) =
              y.2.2.2.2.1 →
            (∀ τ ∈ Icc (0 : ℝ) 1,
              ‖u_flow τ - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 2 ∧
              HasDerivWithinAt u_flow
                (additiveBPassagePathDeriv M q y.1 Q τ *
                  passageTruncatedDrift T K_budget upper ‖q‖ (16 * R) q Q
                    (additiveBPassagePath M q y.1 Q τ) y (u_flow τ))
                (Icc 0 1) τ) →
            ‖Pc.output q Q y -
                (u_flow 1 +
                  passageTruncatedTransform T K_budget upper ‖q‖ (16 * R) q Q
                    (inverseAction (q, y.1, Q)) y (u_flow 1))‖ ≤
              (constant / 2) * (1 + ‖Q‖) ^ constant *
                ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) := by
  intro θ₀ s₀ α₀ M box
  let D := additiveBRoomData S
  have hM_pos : 0 < M := by
    unfold M passageMargin
    have h1 : 0 ≤ ∑ j, |((D.leftPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ j, |((D.rightPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith only [h1, h2]
  let T_cut : ℝ :=
    max (max (passagePathThreshold_local M α₀) (passagePathThreshold_local Pc.margin α₀))
      (max 4 (8 * mixedMajorantConst T K_budget / T.stateRadius))
  let C_tay : ℝ := 2 * S.field.bound / (S.stateRadius / 2) ^ (K_budget + 1)
  let C_res : ℝ :=
    C_tay * (mixedMajorantConst T K_budget) ^ (K_budget + 1) +
      truncatedResidualMajorantConst_local T K_budget
  let C_err : ℝ := 72 * C_res
  let P_exp : ℝ := 1 + 2 * M * (K_budget + 1)
  let constant : ℝ := max (2 * C_err) P_exp
  have hC_tay_nn : 0 ≤ C_tay :=
    div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
      (pow_nonneg (half_pos S.stateRadius_positive).le _)
  have hC_res_pos : 0 < C_res :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg hC_tay_nn (pow_nonneg (mixedMajorantConst_pos T K_budget).le _))
      (truncatedResidualMajorantConst_pos_local T K_budget)
  have hC_err_pos : 0 < C_err := mul_pos (by norm_num) hC_res_pos
  have hconst_pos : 0 < constant :=
    lt_of_lt_of_le (mul_pos (by norm_num) hC_err_pos) (le_max_left _ _)
  refine ⟨T_cut, constant, hconst_pos, ?_⟩
  intro q Q hqQ hQ_cut y hy R hQR_raw hR_up_raw u_flow hu0 hu_flow
  have hQR : ‖Q‖ ≤ 8 * R := by linarith only [hQR_raw]
  have hR_up : R ≤ 8 * ‖Q‖ := by linarith only [hR_up_raw]
  have hQ_M : passagePathThreshold_local M α₀ < ‖Q‖ :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) hQ_cut
  have hQ_Pc : passagePathThreshold_local Pc.margin α₀ < ‖Q‖ :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) hQ_cut
  have hQ_gt4 : 4 < ‖Q‖ :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hQ_cut
  have hQ_mix : 8 * mixedMajorantConst T K_budget / T.stateRadius < ‖Q‖ :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hQ_cut
  have hθ3 : 3 ≤ θ₀ := three_le_additiveBChargeTheta0 Pc
  have hs₀_M : 2 * M + 1 ≤ s₀ := margin_le_additiveBChargeSlope0 Pc
  have hα_pos : 0 < α₀ := additiveBChargeAngle0_pos Pc
  have hα_tilt : 2 * α₀ ≤ T.geometry.tilt / 64 := two_mul_additiveBChargeAngle0_le_tilt Pc
  have hα_sm : 2 * α₀ ≤ 1 / 512 := two_mul_additiveBChargeAngle0_le_inv512 Pc
  obtain ⟨hδ_sm, hδ_tilt, _, _, _, _⟩ := boundedBox_radii_bounds_local P hc' hcc hy
  obtain ⟨z_M, hzM0, hzM1, hzM_room, hzM_deriv⟩ :=
    passageOutput_eq_marginVolterra_local P hc' hcc Pc upper hqQ hQ_M hQ_Pc hy
  obtain ⟨hw0, hw1, _, _, hw_cont, hw'_cont, hw_pt⟩ :=
    passagePath_polygon_and_deriv_local T.geometry hθ3 hM_pos hs₀_M hα_pos hα_tilt hα_sm
      upper hqQ hQ_M hδ_sm hδ_tilt hQR
  have hlogdiv :=
    passagePath_log_div_eq_sub_local T.geometry hθ3 hM_pos hs₀_M hα_pos hα_tilt hα_sm
      upper hqQ hQ_M hδ_sm hδ_tilt
  obtain ⟨hprof_sup, hint_int, hint_total⟩ :=
    passageProfile_bounds_and_integral_local S T.geometry hθ3 hs₀_M hα_pos hα_tilt hα_sm
      upper hqQ hQ_M hδ_sm hδ_tilt y.2.1 y.2.2.1 y.2.2.2.1
  obtain ⟨z_trunc_deriv, hz'_cont, hz_deriv, hz'_eq⟩ :=
    hasDerivWithinAt_z_trunc_local P hc' hcc Pc upper K_budget hqQ hQ_M hy hQR hR_up hu_flow
  let w_M := additiveBPassagePath M q y.1 Q
  let w_M' := additiveBPassagePathDeriv M q y.1 Q
  let z_trunc : ℝ → ℂ := fun τ =>
    u_flow τ + passageTruncatedTransform T K_budget upper ‖q‖ (16 * R) q Q (w_M τ) y (u_flow τ)
  let g_err : ℝ → ℂ := fun τ =>
    - w_M' τ * normalResidualB_local T K_budget upper ‖q‖ (16 * R)
        (passageLateralPoint S q Q (w_M τ) y (u_flow τ))
        (Fin.append (passageLeftProfiles S q y.1 (w_M τ) y.2.2.1)
          (passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1))
  -- Clock & room bounds
  have hθG : T.geometry.threshold < θ₀ :=
    lt_of_le_of_lt (le_max_right 1 T.geometry.threshold)
      (lt_of_lt_of_le Pc.threshold_large (threshold_le_additiveBChargeTheta0 Pc))
  have hq_in : q ∈ additiveInnerRoom θ₀ α₀ upper := ⟨hqQ.1, hqQ.2.2.2.1⟩
  have hq_gt3 : 3 < ‖q‖ := lt_of_lt_of_le (lt_of_le_of_lt hθ3 hqQ.1) (Complex.re_le_norm q)
  have hQ_pos : 0 < ‖Q‖ := by linarith only [hQ_gt4]
  have hqR : ‖q‖ < 4 * R := by
    have hqQ2 := hqQ.2.1
    linarith only [hqQ2, hQR, hq_gt3]
  obtain ⟨hq_thresh, h4qR, _, _⟩ :=
    innerClock_mem_innerRoom_local T.geometry upper hθG hθ3
      (by linarith only [hα_pos, hα_tilt] : α₀ ≤ T.geometry.tilt / 64)
      (by linarith only [hα_pos, hα_sm] : α₀ ≤ 1 / 512) hq_in hqR
  obtain ⟨hprof64, hpar64, _, hfast2⟩ := commonRadii_inside_transformation_local P
  obtain ⟨hf1, _, _, hf4⟩ := roomFactors_pos D
  obtain ⟨hc'_slow, hc'_fast, hc'_lip⟩ := roomFraction_mul_le_local hc' hcc
  have hm_fast : min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt ≤
      A.formal.fastRadius := (min_le_left _ _).trans (min_le_right _ _)
  have hm_prof : min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt ≤
      P.profileRadius := (min_le_left _ _).trans (min_le_left _ _)
  have he_fast8 : roomFastPathFactor D * ‖y.2.2.1‖ < T.fastRadius / 8 := by
    have hye : ‖y.2.2.1‖ < 7 / 4 * c' * A.formal.fastRadius :=
      lt_of_lt_of_le (by simpa [mul_assoc] using hy.2.2.1)
        (mul_le_mul_of_nonneg_left hm_fast (by positivity))
    have h1 : roomFastPathFactor D * ‖y.2.2.1‖ ≤
        (7 / 4 * A.formal.fastRadius) * (c' * roomFastPathFactor D) := by
      nlinarith only [hye, hf4, hc']
    have h2 : (7 / 4 * A.formal.fastRadius) * (c' * roomFastPathFactor D) ≤
        (7 / 4 * A.formal.fastRadius) * (1 / 2048) :=
      mul_le_mul_of_nonneg_left hc'_fast (mul_nonneg (by norm_num) A.formal.fastRadius_positive.le)
    have hfA := A.formal.fastRadius_positive
    linarith only [h1, h2, hfast2, hfA]
  have hd_fast8 : roomFastPathFactor D * ‖y.2.2.2.1‖ < T.fastRadius / 8 := by
    have hyd : ‖y.2.2.2.1‖ < 7 / 4 * c' * A.formal.fastRadius :=
      lt_of_lt_of_le (by simpa [mul_assoc] using hy.2.2.2.1)
        (mul_le_mul_of_nonneg_left hm_fast (by positivity))
    have h1 : roomFastPathFactor D * ‖y.2.2.2.1‖ ≤
        (7 / 4 * A.formal.fastRadius) * (c' * roomFastPathFactor D) := by
      nlinarith only [hyd, hf4, hc']
    have h2 : (7 / 4 * A.formal.fastRadius) * (c' * roomFastPathFactor D) ≤
        (7 / 4 * A.formal.fastRadius) * (1 / 2048) :=
      mul_le_mul_of_nonneg_left hc'_fast (mul_nonneg (by norm_num) A.formal.fastRadius_positive.le)
    have hfA := A.formal.fastRadius_positive
    linarith only [h1, h2, hfast2, hfA]
  have hye_fast8 : ‖y.2.2.1‖ < T.fastRadius / 8 := by
    have hnn := norm_nonneg y.2.2.1
    exact lt_of_le_of_lt (by nlinarith only [hf4, hnn]) he_fast8
  have hyd_fast8 : ‖y.2.2.2.1‖ < T.fastRadius / 8 := by
    have hnn := norm_nonneg y.2.2.2.1
    exact lt_of_le_of_lt (by nlinarith only [hf4, hnn]) hd_fast8
  -- Pointwise bounds on mixedTransform, z_trunc τ ∈ Ω, and g_err τ
  let Ω : Set ℂ := Metric.closedBall (S.stateCenter : ℂ) (S.stateRadius / 2)
  have h4A_eq : 4 * (T.fastRadius / 8) = T.fastRadius / 2 := by ring
  let B_gronwall : ℝ :=
    (C_err / 2) * (1 + ‖Q‖) ^ P_exp * ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1)
  have hB_nn : 0 ≤ B_gronwall := by
    dsimp [B_gronwall]
    exact mul_nonneg (mul_nonneg (half_pos hC_err_pos).le
      (Real.rpow_nonneg (by linarith only [hQ_pos]) _))
      (pow_nonneg (norm_nonneg _) _)
  have hpointwise : ∀ τ ∈ Icc (0 : ℝ) 1,
      z_trunc τ ∈ Ω ∧ ‖g_err τ‖ ≤ B_gronwall := by
    intro τ hτ
    obtain ⟨e_τ, d_τ, X_τ, Y_τ, he_τ, hd_τ, hX1, hY1, hXY_invQ, hXY_1Q, happ_eq⟩ :=
      passageFastProfiles_chargeFactorization_local S hs₀_M hq_gt3 hQ_gt4 hqQ.2.2.1
        (hw_pt τ hτ).2.2.2.1 (hw_pt τ hτ).2.2.2.2.1 (hlogdiv τ hτ).1
        (lt_of_le_of_lt (hprof_sup τ hτ).2.1 he_fast8)
        (lt_of_le_of_lt (hprof_sup τ hτ).2.2 hd_fast8)
        hye_fast8 hyd_fast8
    let x_τ := passageLateralPoint S q Q (w_M τ) y (u_flow τ)
    let Z_τ := Fin.append (passageLeftProfiles S q y.1 (w_M τ) y.2.2.1)
      (passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1)
    have hu_τ := (hu_flow τ hτ).1
    have hw_mod1 : 1 ≤ ‖w_M τ‖ := by
      have hw_lo := (hw_pt τ hτ).2.2.2.1
      linarith only [hq_gt3, hw_lo]
    have hdom_ball : ∀ w' ∈ Metric.closedBall x_τ.1.2.1 (T.geometry.tilt / 64),
        ∀ u' ∈ Metric.ball (S.stateCenter : ℂ) T.stateRadius,
          ((x_τ.1.1, w', x_τ.1.2.2), u') ∈ additiveBParameterDomain T.geometry S
            T.profileRadius T.parameterRadius T.stateRadius upper ‖q‖ (16 * R) := by
      intro w' hw' u' hu'
      have hw'_poly := closedBall_passagePath_subset_polygon_local T.geometry hθ3 hM_pos hs₀_M
        hα_pos hα_tilt hα_sm upper hqQ hQ_M hδ_sm hδ_tilt hQR hτ w' hw'
      have hu'_lt : ‖u' - (S.stateCenter : ℂ)‖ < T.stateRadius := by
        simpa [Metric.mem_ball, dist_eq_norm] using hu'
      exact passageLateralPoint_mem_parameterDomain_local P hc' hcc Pc upper hq_in hqR hQ_pos hR_up
        hy hw'_poly hu'_lt
    have hx_τ : x_τ ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
        T.stateRadius upper ‖q‖ (16 * R) := by
      refine hdom_ball (w_M τ) (Metric.mem_closedBall_self (by positivity [T.geometry.tilt_positive]))
        (u_flow τ) ?_
      rw [Metric.mem_ball, dist_eq_norm]
      have hTs := T.stateRadius_positive
      linarith only [hu_τ, hTs]
    -- Apply charge_vanishing_bound at K = 0 to mixedTransform
    let φ_mix : ComplexSpace (S.left.count + S.right.count) → ℂ := fun Z =>
      mixedTransform T K_budget upper ‖q‖ (16 * R) x_τ
        (fastLeftPart_local S Z) (fastRightPart_local S Z)
    have hφ_mix_an : AnalyticOnNhd ℂ φ_mix (Metric.ball 0 (4 * (T.fastRadius / 8))) := by
      rw [h4A_eq]
      have hfun : φ_mix = fun Z =>
          truncatedTransform T K_budget upper ‖q‖ (16 * R) x_τ
            (fastLeftPart_local S Z) (fastRightPart_local S Z) -
          truncatedTransform T 0 upper ‖q‖ (16 * R) x_τ
            (fastLeftPart_local S Z) (fastRightPart_local S Z) :=
        funext fun Z => mixedTransform_eq_sub_zero T K_budget upper ‖q‖ (16 * R) x_τ _ _
      rw [hfun]
      have hsub_half : Metric.ball (0 : ComplexSpace (S.left.count + S.right.count))
          (T.fastRadius / 2) ⊆ Metric.ball 0 T.fastRadius :=
        Metric.ball_subset_ball (half_le_self T.fastRadius_positive.le)
      exact ((analyticOnNhd_truncatedTransform_parts_local T K_budget upper hq_thresh h4qR
        hx_τ).mono hsub_half).sub
        ((analyticOnNhd_truncatedTransform_parts_local T 0 upper hq_thresh h4qR
          hx_τ).mono hsub_half)
    have hφ_mix_bd : ∀ Z ∈ Metric.ball
        (0 : ComplexSpace (S.left.count + S.right.count)) (4 * (T.fastRadius / 8)),
        ‖φ_mix Z‖ ≤ mixedMajorantConst T K_budget := by
      intro Z hZ
      rw [h4A_eq] at hZ
      have hZ_lt : ‖Z‖ < T.fastRadius :=
        (mem_ball_zero_iff.mp hZ).trans (half_lt_self T.fastRadius_positive)
      obtain ⟨hEL, hHR⟩ := norm_fastParts_le_local S Z
      exact mixedTransform_norm_le_const_local T K_budget upper hq_thresh h4qR hx_τ
        (lt_of_le_of_lt hEL hZ_lt) (lt_of_le_of_lt hHR hZ_lt)
    have hφ_mix_co :=
      (truncatedTransform_drift_mixed_coefficients_local T K_budget upper hq_thresh h4qR hx_τ).2.2.2.2.1
    have hcv_mix := Hilbert16.OneRateLayers.charge_vanishing_bound (dummyLayerSpec_local S) 0
      (div_pos T.fastRadius_positive (by norm_num)) hφ_mix_an hφ_mix_bd hφ_mix_co
      he_τ hd_τ hX1 hY1
    change ‖φ_mix (Fin.append (fun i => e_τ i * X_τ ^ S.left.weight i)
      (fun j => d_τ j * Y_τ ^ S.right.weight j))‖ ≤
      mixedMajorantConst T K_budget * ‖X_τ * Y_τ‖ ^ 1 at hcv_mix
    rw [happ_eq, pow_one] at hcv_mix
    have hmix_T8 : ‖φ_mix Z_τ‖ ≤ T.stateRadius / 8 := by
      have h1 : mixedMajorantConst T K_budget * ‖X_τ * Y_τ‖ ≤
          mixedMajorantConst T K_budget * (1 / ‖Q‖) :=
        mul_le_mul_of_nonneg_left hXY_invQ (mixedMajorantConst_pos T K_budget).le
      have h2 : mixedMajorantConst T K_budget * (1 / ‖Q‖) ≤ T.stateRadius / 8 := by
        rw [mul_one_div, div_le_iff₀ hQ_pos]
        have hqm := (div_lt_iff₀ T.stateRadius_positive).mp hQ_mix
        linarith only [hqm]
      exact hcv_mix.trans (h1.trans h2)
    have hEL_Z : fastLeftPart_local S Z_τ = passageLeftProfiles S q y.1 (w_M τ) y.2.2.1 := by
      funext i; simp [Z_τ, fastLeftPart_local]
    have hHR_Z : fastRightPart_local S Z_τ = passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1 := by
      funext j; simp [Z_τ, fastRightPart_local]
    have hTf := T.fastRadius_positive
    have hE_lt : ‖passageLeftProfiles S q y.1 (w_M τ) y.2.2.1‖ < T.fastRadius :=
      lt_of_le_of_lt (hprof_sup τ hτ).2.1 (he_fast8.trans (by linarith only [hTf]))
    have hH_lt : ‖passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1‖ < T.fastRadius :=
      lt_of_le_of_lt (hprof_sup τ hτ).2.2 (hd_fast8.trans (by linarith only [hTf]))
    have hZ_lt : ‖Z_τ‖ < T.fastRadius := by
      rw [pi_norm_lt_iff T.fastRadius_positive]
      intro k
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · simp only [Z_τ, Fin.append_left]
        exact lt_of_le_of_lt (norm_le_pi_norm _ i) hE_lt
      · simp only [Z_τ, Fin.append_right]
        exact lt_of_le_of_lt (norm_le_pi_norm _ j) hH_lt
    -- z_trunc τ ∈ Ω
    have hz_in_Ω : z_trunc τ ∈ Ω := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hpure_le := (pure_transforms_small T upper hq_thresh h4qR hx_τ hE_lt hH_lt).2.2.1
      let A_st : ℂ := u_flow τ - (S.stateCenter : ℂ)
      let B_st : ℂ := pureLeftTransform T upper ‖q‖ (16 * R) x_τ
          (passageLeftProfiles S q y.1 (w_M τ) y.2.2.1) +
        pureRightTransform T upper ‖q‖ (16 * R) x_τ
          (passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1)
      have hrew : z_trunc τ - (S.stateCenter : ℂ) = A_st + B_st + φ_mix Z_τ := by
        dsimp [z_trunc, passageTruncatedTransform, φ_mix, A_st, B_st]
        rw [hEL_Z, hHR_Z, truncatedTransform_eq_pure_add_mixed]
        ring
      rw [hrew]
      have htri : ‖A_st + B_st + φ_mix Z_τ‖ ≤ ‖A_st‖ + ‖B_st‖ + ‖φ_mix Z_τ‖ :=
        (norm_add_le (A_st + B_st) (φ_mix Z_τ)).trans (add_le_add (norm_add_le A_st B_st) le_rfl)
      have hA_st : ‖A_st‖ ≤ T.stateRadius / 2 := hu_τ
      have hB_st : ‖B_st‖ ≤ T.stateRadius / 4 := hpure_le
      have hTs_sm := T.stateRadius_small
      have hTs_pos := T.stateRadius_positive
      have hSs_pos := S.stateRadius_positive
      linarith only [htri, hA_st, hB_st, hmix_T8, hTs_sm, hTs_pos, hSs_pos]
    -- Apply charge_vanishing_bound at K = K_budget to truncatedResidualB_local
    obtain ⟨htr_an_raw, htr_bd_raw⟩ :=
      truncatedResidualB_analytic_and_bound_local T K_budget upper hq_thresh h4qR
        hu_τ hw_mod1 hdom_ball
    have htr_co :=
      truncatedResidualB_coeff_eq_zero_local T K_budget upper hq_thresh h4qR
        hu_τ hw_mod1 hdom_ball
    have htr_an : AnalyticOnNhd ℂ
        (truncatedResidualB_local T K_budget upper ‖q‖ (16 * R) x_τ)
        (Metric.ball 0 (4 * (T.fastRadius / 8))) := by
      rwa [h4A_eq]
    have htr_bd : ∀ Z ∈ Metric.ball
        (0 : ComplexSpace (S.left.count + S.right.count)) (4 * (T.fastRadius / 8)),
        ‖truncatedResidualB_local T K_budget upper ‖q‖ (16 * R) x_τ Z‖ ≤
          truncatedResidualMajorantConst_local T K_budget := by
      intro Z hZ; rw [h4A_eq] at hZ; exact htr_bd_raw Z hZ
    have hcv_res := Hilbert16.OneRateLayers.charge_vanishing_bound (dummyLayerSpec_local S) K_budget
      (div_pos T.fastRadius_positive (by norm_num)) htr_an htr_bd htr_co
      he_τ hd_τ hX1 hY1
    change ‖truncatedResidualB_local T K_budget upper ‖q‖ (16 * R) x_τ
      (Fin.append (fun i => e_τ i * X_τ ^ S.left.weight i)
        (fun j => d_τ j * Y_τ ^ S.right.weight j))‖ ≤
      truncatedResidualMajorantConst_local T K_budget * ‖X_τ * Y_τ‖ ^ (K_budget + 1) at hcv_res
    rw [happ_eq] at hcv_res
    -- Combine Taylor remainder of field + truncatedResidualB_local bound
    have hmix_S4 : ‖mixedTransform T K_budget upper ‖q‖ (16 * R) x_τ
        (fastLeftPart_local S Z_τ) (fastRightPart_local S Z_τ)‖ ≤ S.stateRadius / 4 := by
      change ‖φ_mix Z_τ‖ ≤ S.stateRadius / 4
      have hTs_sm := T.stateRadius_small
      have hTs_pos := T.stateRadius_positive
      have hSs_pos := S.stateRadius_positive
      linarith only [hmix_T8, hTs_sm, hTs_pos, hSs_pos]
    have hsub_res := normalResidualB_sub_truncated_bound_local T K_budget upper hq_thresh h4qR
      hx_τ hu_τ hZ_lt hmix_S4
    have hnorm_res_bd : ‖normalResidualB_local T K_budget upper ‖q‖ (16 * R) x_τ Z_τ‖ ≤
        C_res * ‖X_τ * Y_τ‖ ^ (K_budget + 1) := by
      have htri : ‖normalResidualB_local T K_budget upper ‖q‖ (16 * R) x_τ Z_τ‖ ≤
          ‖normalResidualB_local T K_budget upper ‖q‖ (16 * R) x_τ Z_τ -
            truncatedResidualB_local T K_budget upper ‖q‖ (16 * R) x_τ Z_τ‖ +
          ‖truncatedResidualB_local T K_budget upper ‖q‖ (16 * R) x_τ Z_τ‖ := by
        simpa [sub_add_cancel] using norm_add_le
          (normalResidualB_local T K_budget upper ‖q‖ (16 * R) x_τ Z_τ -
            truncatedResidualB_local T K_budget upper ‖q‖ (16 * R) x_τ Z_τ)
          (truncatedResidualB_local T K_budget upper ‖q‖ (16 * R) x_τ Z_τ)
      have hpow_mix : ‖φ_mix Z_τ‖ ^ (K_budget + 1) ≤
          (mixedMajorantConst T K_budget) ^ (K_budget + 1) * ‖X_τ * Y_τ‖ ^ (K_budget + 1) := by
        calc ‖φ_mix Z_τ‖ ^ (K_budget + 1)
            ≤ (mixedMajorantConst T K_budget * ‖X_τ * Y_τ‖) ^ (K_budget + 1) :=
              pow_le_pow_left₀ (norm_nonneg _) hcv_mix _
          _ = (mixedMajorantConst T K_budget) ^ (K_budget + 1) * ‖X_τ * Y_τ‖ ^ (K_budget + 1) :=
              mul_pow _ _ _
      calc ‖normalResidualB_local T K_budget upper ‖q‖ (16 * R) x_τ Z_τ‖
          ≤ C_tay * ‖φ_mix Z_τ‖ ^ (K_budget + 1) +
              truncatedResidualMajorantConst_local T K_budget * ‖X_τ * Y_τ‖ ^ (K_budget + 1) :=
            htri.trans (add_le_add hsub_res hcv_res)
        _ ≤ C_tay * ((mixedMajorantConst T K_budget) ^ (K_budget + 1) *
              ‖X_τ * Y_τ‖ ^ (K_budget + 1)) +
            truncatedResidualMajorantConst_local T K_budget * ‖X_τ * Y_τ‖ ^ (K_budget + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left hpow_mix hC_tay_nn) le_rfl
        _ = C_res * ‖X_τ * Y_τ‖ ^ (K_budget + 1) := by dsimp [C_res]; ring
    have hXY_pow_bd : ‖X_τ * Y_τ‖ ^ (K_budget + 1) ≤
        (1 + ‖Q‖) ^ (2 * M * (K_budget + 1)) *
          ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) := by
      calc ‖X_τ * Y_τ‖ ^ (K_budget + 1)
          ≤ ((1 + ‖Q‖) ^ (2 * M) * ‖Complex.exp (-(Q - q))‖) ^ (K_budget + 1) :=
            pow_le_pow_left₀ (norm_nonneg _) hXY_1Q _
        _ = ((1 + ‖Q‖) ^ (2 * M)) ^ (K_budget + 1) *
              ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) := mul_pow _ _ _
        _ = (1 + ‖Q‖) ^ (2 * M * (K_budget + 1)) *
              ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) := by
            rw [← Real.rpow_natCast ((1 + ‖Q‖) ^ (2 * M)) (K_budget + 1),
              ← Real.rpow_mul (by linarith only [hQ_pos])]
            push_cast; rfl
    have hg_bd : ‖g_err τ‖ ≤ B_gronwall := by
      dsimp [g_err]
      rw [norm_mul, norm_neg]
      have hsp := (hw_pt τ hτ).2.2.2.2.2.1
      calc ‖w_M' τ‖ * ‖normalResidualB_local T K_budget upper ‖q‖ (16 * R) x_τ Z_τ‖
          ≤ (36 * (1 + ‖Q‖)) * (C_res * ‖X_τ * Y_τ‖ ^ (K_budget + 1)) :=
            mul_le_mul hsp hnorm_res_bd (norm_nonneg _) (by linarith only [hQ_pos])
        _ = (C_err / 2) * (1 + ‖Q‖) * ‖X_τ * Y_τ‖ ^ (K_budget + 1) := by
            dsimp [C_err]; ring
        _ ≤ (C_err / 2) * (1 + ‖Q‖) *
              ((1 + ‖Q‖) ^ (2 * M * (K_budget + 1)) *
                ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1)) :=
            mul_le_mul_of_nonneg_left hXY_pow_bd
              (mul_nonneg (half_pos hC_err_pos).le (by linarith only [hQ_pos]))
        _ = (C_err / 2) *
              ((1 + ‖Q‖) ^ (1 : ℝ) * (1 + ‖Q‖) ^ (2 * M * (K_budget + 1))) *
              ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) := by
            rw [Real.rpow_one]; ring
        _ = B_gronwall := by
            dsimp [B_gronwall, P_exp]
            rw [← Real.rpow_add (by linarith only [hQ_pos])]
    exact ⟨hz_in_Ω, hg_bd⟩
  -- Apply volterra_gronwall_within_local on Ω := closedBall S.stateCenter (S.stateRadius / 2)
  let G_ode : ℝ → ℂ → ℂ := fun τ z => w_M' τ * passageEquation S q Q y (w_M τ) z
  have hX_room : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖passageSlowProfiles S q Q (w_M τ) y.2.1‖ ≤ S.profileRadius / 2 := by
    intro τ hτ
    have hy_χ : ‖y.2.1‖ < 7 / 4 * c' * P.profileRadius :=
      lt_of_lt_of_le (by simpa [mul_assoc] using hy.2.1)
        (mul_le_mul_of_nonneg_left hm_prof (by positivity))
    have h1 : roomSlowPathFactor D * ‖y.2.1‖ ≤
        (7 / 4 * P.profileRadius) * (c' * roomSlowPathFactor D) := by
      nlinarith only [hy_χ, hf1, hc']
    have h2 : (7 / 4 * P.profileRadius) * (c' * roomSlowPathFactor D) ≤
        (7 / 4 * P.profileRadius) * (1 / 2048) :=
      mul_le_mul_of_nonneg_left hc'_slow (mul_nonneg (by norm_num) P.profileRadius_positive.le)
    have h3 := (hprof_sup τ hτ).1
    have hprof_S := T.profileRadius_small.trans_le (min_le_left _ _)
    have hpP := P.profileRadius_positive
    linarith only [h1, h2, h3, hprof64, hprof_S, hpP]
  have hE_room : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖passageLeftProfiles S q y.1 (w_M τ) y.2.2.1‖ ≤ S.profileRadius / 4 := fun τ hτ => by
    have h1 := (hprof_sup τ hτ).2.1
    have h2 := T.fastRadius_small
    have h3 := T.fastRadius_positive
    linarith only [h1, he_fast8, h2, h3]
  have hH_room : ∀ τ ∈ Icc (0 : ℝ) 1,
      ‖passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1‖ ≤ S.profileRadius / 4 := fun τ hτ => by
    have h1 := (hprof_sup τ hτ).2.2
    have h2 := T.fastRadius_small
    have h3 := T.fastRadius_positive
    linarith only [h1, hd_fast8, h2, h3]
  have hη_room : ‖y.2.2.2.2.2 - complexify S.parameterCenter‖ ≤ S.parameterRadius / 2 := by
    have hy_η := hy.2.2.2.2.2
    have hc_sm := hcc.trans (additiveBChargeRoomFraction_le_inv4096 _)
    have h1 : 7 / 4 * c' ≤ 7 / 4 * (1 / 4096) := by linarith only [hc_sm]
    have h2 := mul_le_mul_of_nonneg_right h1 P.ordinaryRadius_positive.le
    have htp := T.parameterRadius_small
    have hpo := P.ordinaryRadius_positive
    linarith only [hy_η, h2, hpar64, htp, hpo]
  have hG_cont : ContinuousOn (fun x : ℝ × ℂ => G_ode x.1 x.2) (Icc (0 : ℝ) 1 ×ˢ Ω) := by
    have hlog_c : ContinuousOn (fun τ : ℝ => Complex.log (w_M τ)) (Icc (0 : ℝ) 1) :=
      fun τ hτ => (Complex.hasDerivAt_log (hw_pt τ hτ).2.1).continuousAt.comp_continuousWithinAt
        (hw_cont τ hτ)
    have hact_c : ContinuousOn (fun τ : ℝ => AdditiveA.complexAction q y.1 (w_M τ))
        (Icc (0 : ℝ) 1) := by
      have hact_aux : ContinuousOn
          (fun τ : ℝ => w_M τ + y.1 * q * (Complex.log (w_M τ) - Complex.log q))
          (Icc (0 : ℝ) 1) :=
        hw_cont.add (continuousOn_const.mul (hlog_c.sub continuousOn_const))
      refine hact_aux.congr fun τ hτ => ?_
      dsimp only [AdditiveA.complexAction]
      rw [(hlogdiv τ hτ).2]
    have hX_c : ContinuousOn (fun τ : ℝ => passageSlowProfiles S q Q (w_M τ) y.2.1)
        (Icc (0 : ℝ) 1) := by
      rw [continuousOn_pi]; intro j; unfold passageSlowProfiles
      exact continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hlog_c.sub continuousOn_const)))
    have hE_c : ContinuousOn (fun τ : ℝ => passageLeftProfiles S q y.1 (w_M τ) y.2.2.1)
        (Icc (0 : ℝ) 1) := by
      rw [continuousOn_pi]; intro j; unfold passageLeftProfiles
      exact (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hlog_c.sub continuousOn_const)))).mul
        (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (hact_c.sub continuousOn_const)))
    have hH_c : ContinuousOn (fun τ : ℝ => passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1)
        (Icc (0 : ℝ) 1) := by
      rw [continuousOn_pi]; intro j; unfold passageRightProfiles
      exact (continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hlog_c.sub continuousOn_const)))).mul
        (Complex.continuous_exp.comp_continuousOn
          (continuousOn_const.mul (continuousOn_const.sub hact_c)))
    have harg_c : ContinuousOn
        (fun x : ℝ × ℂ => passageArguments S q Q y (w_M x.1) x.2)
        (Icc (0 : ℝ) 1 ×ˢ Ω) := by
      rw [continuousOn_pi]
      intro k
      unfold passageArguments
      refine Fin.addCases (fun k₁ => ?_) (fun k₂ => by
        simp only [Fin.append_right]; exact continuousOn_const) k
      simp only [Fin.append_left]
      refine Fin.addCases (fun k₃ => ?_) (fun _ => by
        simp only [Fin.append_right]; exact continuous_snd.continuousOn) k₁
      simp only [Fin.append_left]
      refine Fin.addCases (fun k₄ => ?_) (fun j => ?_) k₃
      · simp only [Fin.append_left]
        refine Fin.addCases (fun i => ?_) (fun i => ?_) k₄
        · simp only [Fin.append_left]
          exact ((continuousOn_pi.mp hX_c) i).comp continuous_fst.continuousOn fun x hx => hx.1
        · simp only [Fin.append_right]
          exact ((continuousOn_pi.mp hE_c) i).comp continuous_fst.continuousOn fun x hx => hx.1
      · simp only [Fin.append_right]
        exact ((continuousOn_pi.mp hH_c) j).comp continuous_fst.continuousOn fun x hx => hx.1
    have harg_mem : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Ω,
        passageArguments S q Q y (w_M x.1) x.2 ∈ S.field.domain := by
      intro ⟨τ, z⟩ ⟨hτ, hz⟩
      have hz_lt : ‖z - (S.stateCenter : ℂ)‖ < S.stateRadius := by
        have hle : ‖z - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 2 := by
          simpa [Ω, Metric.mem_closedBall, dist_eq_norm] using hz
        have hSs := S.stateRadius_positive
        linarith only [hle, hSs]
      have hSp := S.profileRadius_positive
      exact S.larger_room _ _ _ z _
        (lt_of_le_of_lt (hX_room τ hτ) (half_lt_self hSp))
        (lt_of_le_of_lt (hE_room τ hτ) (by linarith only [hSp]))
        (lt_of_le_of_lt (hH_room τ hτ) (by linarith only [hSp]))
        hz_lt
        (lt_of_le_of_lt hη_room (half_lt_self S.parameterRadius_positive))
    have hw'_fst_c : ContinuousOn (fun x : ℝ × ℂ => w_M' x.1) (Icc (0 : ℝ) 1 ×ˢ Ω) := by
      show ContinuousOn (w_M' ∘ Prod.fst) (Icc (0 : ℝ) 1 ×ˢ Ω)
      exact hw'_cont.comp continuous_fst.continuousOn fun x hx => hx.1
    have hpe_c : ContinuousOn (fun x : ℝ × ℂ => passageEquation S q Q y (w_M x.1) x.2)
        (Icc (0 : ℝ) 1 ×ˢ Ω) := by
      show ContinuousOn (S.field.value ∘ (fun x : ℝ × ℂ => passageArguments S q Q y (w_M x.1) x.2))
        (Icc (0 : ℝ) 1 ×ˢ Ω)
      exact S.field.analytic.continuousOn.comp harg_c (fun x hx => harg_mem x hx)
    exact hw'_fst_c.mul hpe_c
  have hz_trunc_cont : ContinuousOn z_trunc (Icc (0 : ℝ) 1) :=
    fun τ hτ => (hz_deriv τ hτ).continuousWithinAt
  have hg_cont : ContinuousOn g_err (Icc (0 : ℝ) 1) := by
    have hG_z_c : ContinuousOn (fun τ : ℝ => G_ode τ (z_trunc τ)) (Icc (0 : ℝ) 1) := by
      show ContinuousOn ((fun x : ℝ × ℂ => G_ode x.1 x.2) ∘ (fun τ : ℝ => (τ, z_trunc τ)))
        (Icc (0 : ℝ) 1)
      exact hG_cont.comp (continuousOn_id.prodMk hz_trunc_cont)
        (fun τ hτ => ⟨hτ, (hpointwise τ hτ).1⟩)
    refine (hz'_cont.sub hG_z_c).congr fun τ hτ => ?_
    simp only [Pi.sub_apply]
    rw [hz'_eq τ hτ]
    dsimp only [G_ode, g_err, z_trunc, w_M, w_M', M]
    ring
  let C_lip : ℝ := 32 * S.field.bound / (S.profileRadius * S.stateRadius)
  have hC_lip_nn : 0 ≤ C_lip :=
    div_nonneg (mul_nonneg (by norm_num) S.field.bound_positive.le)
      (mul_nonneg S.profileRadius_positive.le S.stateRadius_positive.le)
  let L_fn : ℝ → ℝ := fun τ =>
    C_lip * ((‖passageLeftProfiles S q y.1 (w_M τ) y.2.2.1‖ +
      ‖passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1‖) * ‖w_M' τ‖)
  have hL_nn : ∀ τ ∈ Icc (0 : ℝ) 1, 0 ≤ L_fn τ := fun τ _ =>
    mul_nonneg hC_lip_nn (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _))
  have hL_int : IntervalIntegrable L_fn MeasureTheory.volume 0 1 :=
    hint_int.const_mul C_lip
  have hL_half : ∫ τ in (0 : ℝ)..1, L_fn τ ≤ 1 / 2 := by
    rw [intervalIntegral.integral_const_mul]
    have he_prof : ‖y.2.2.1‖ ≤ 7 / 4 * c' * P.profileRadius :=
      le_of_lt (lt_of_lt_of_le (by simpa [mul_assoc] using hy.2.2.1)
        (mul_le_mul_of_nonneg_left hm_prof (by positivity)))
    have hd_prof : ‖y.2.2.2.1‖ ≤ 7 / 4 * c' * P.profileRadius :=
      le_of_lt (lt_of_lt_of_le (by simpa [mul_assoc] using hy.2.2.2.1)
        (mul_le_mul_of_nonneg_left hm_prof (by positivity)))
    have hP_lt_S : 64 * P.profileRadius ≤ S.profileRadius := by
      have hts := T.profileRadius_small.trans_le (min_le_left _ _)
      linarith only [hprof64, hts]
    have hed_S : ‖y.2.2.1‖ + ‖y.2.2.2.1‖ ≤ c' * S.profileRadius := by
      have hpP := P.profileRadius_positive
      nlinarith only [he_prof, hd_prof, hP_lt_S, hc', hpP]
    have hed_div : (‖y.2.2.1‖ + ‖y.2.2.2.1‖) / S.profileRadius ≤ c' :=
      (div_le_iff₀ S.profileRadius_positive).mpr hed_S
    have hbr_le : S.field.bound / S.stateRadius ≤ 1 + max 0 D.boundRatio := by
      change D.boundRatio ≤ 1 + max 0 D.boundRatio
      linarith [le_max_right (0 : ℝ) D.boundRatio]
    calc C_lip * ∫ τ in (0 : ℝ)..1,
            (‖passageLeftProfiles S q y.1 (w_M τ) y.2.2.1‖ +
              ‖passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1‖) * ‖w_M' τ‖
        ≤ C_lip * (roomFastPathFactor D * (‖y.2.2.1‖ + ‖y.2.2.2.1‖)) :=
          mul_le_mul_of_nonneg_left hint_total hC_lip_nn
      _ = 32 * (S.field.bound / S.stateRadius) * roomFastPathFactor D *
            ((‖y.2.2.1‖ + ‖y.2.2.2.1‖) / S.profileRadius) := by
          dsimp [C_lip]; ring
      _ ≤ 32 * (1 + max 0 D.boundRatio) * roomFastPathFactor D * c' := by
          have h1 : 32 * (S.field.bound / S.stateRadius) * roomFastPathFactor D ≤
              32 * (1 + max 0 D.boundRatio) * roomFastPathFactor D :=
            mul_le_mul_of_nonneg_right (by linarith only [hbr_le]) (by linarith only [hf4])
          exact mul_le_mul h1 hed_div
            (div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) S.profileRadius_positive.le)
            (by positivity)
      _ ≤ 1 / 2 := hc'_lip
  have hLip : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ u ∈ Ω, ∀ v ∈ Ω,
      ‖G_ode τ u - G_ode τ v‖ ≤ L_fn τ * ‖u - v‖ := by
    intro τ hτ u hu v hv
    dsimp [G_ode]
    rw [← mul_sub, norm_mul]
    have hu_r : ‖u - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 2 := by
      simpa [Ω, Metric.mem_closedBall, dist_eq_norm] using hu
    have hv_r : ‖v - (S.stateCenter : ℂ)‖ ≤ S.stateRadius / 2 := by
      simpa [Ω, Metric.mem_closedBall, dist_eq_norm] using hv
    have hfl := passage_field_state_lipschitz_local S (hX_room τ hτ) (hE_room τ hτ)
      (hH_room τ hτ) hη_room hu_r hv_r
    calc ‖w_M' τ‖ * ‖passageEquation S q Q y (w_M τ) u - passageEquation S q Q y (w_M τ) v‖
        ≤ ‖w_M' τ‖ * (C_lip * (‖passageLeftProfiles S q y.1 (w_M τ) y.2.2.1‖ +
            ‖passageRightProfiles S q Q y.1 (w_M τ) y.2.2.2.1‖) * ‖u - v‖) :=
          mul_le_mul_of_nonneg_left hfl (norm_nonneg _)
      _ = L_fn τ * ‖u - v‖ := by dsimp [L_fn]; ring
  have hz0_eq : z_M 0 = z_trunc 0 := by
    rw [hzM0]
    dsimp [z_trunc, w_M]
    rw [hw0, hu0]
  have hzM_in_Ω : ∀ τ ∈ Icc (0 : ℝ) 1, z_M τ ∈ Ω ∧ z_trunc τ ∈ Ω := by
    intro τ hτ
    refine ⟨?_, (hpointwise τ hτ).1⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hzMr := hzM_room τ hτ
    have hSs := S.stateRadius_positive
    linarith only [hzMr, hSs]
  have hz_trunc_ode : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt z_trunc (G_ode τ (z_trunc τ) + g_err τ) (Icc (0 : ℝ) 1) τ := by
    intro τ hτ
    exact (hz_deriv τ hτ).congr_deriv (hz'_eq τ hτ)
  have hgronwall := volterra_gronwall_within_local hz0_eq hzM_in_Ω hG_cont hg_cont
    hzM_deriv hz_trunc_ode hL_nn hL_int hL_half hLip hB_nn
    (fun τ hτ => (hpointwise τ hτ).2) 1 ⟨zero_le_one, le_rfl⟩
  rw [hzM1] at hgronwall
  have hz1_eq : z_trunc 1 = u_flow 1 +
      passageTruncatedTransform T K_budget upper ‖q‖ (16 * R) q Q
        (inverseAction (q, y.1, Q)) y (u_flow 1) := by
    dsimp [z_trunc, w_M]
    rw [hw1]
  rw [hz1_eq] at hgronwall
  have hCerr_le : C_err ≤ constant / 2 := by
    have hle : 2 * C_err ≤ constant := le_max_left _ _
    linarith only [hle]
  have hPexp_le : (1 + ‖Q‖) ^ P_exp ≤ (1 + ‖Q‖) ^ constant :=
    Real.rpow_le_rpow_of_exponent_le (by linarith only [hQ_pos]) (le_max_right _ _)
  calc ‖Pc.output q Q y -
          (u_flow 1 + passageTruncatedTransform T K_budget upper ‖q‖ (16 * R) q Q
            (inverseAction (q, y.1, Q)) y (u_flow 1))‖
      ≤ 2 * B_gronwall := hgronwall
    _ = C_err * ((1 + ‖Q‖) ^ P_exp) * ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) := by
        dsimp [B_gronwall]; ring
    _ ≤ (constant / 2) * ((1 + ‖Q‖) ^ constant) *
          ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _)
        exact mul_le_mul hCerr_le hPexp_le (Real.rpow_nonneg (by linarith only [hQ_pos]) _)
          (half_pos hconst_pos).le

/-- Steps (b)–(d): Dummy-`P` truncated residual passage flow on `ball 0 (2 * dummyRadius T K_budget Q)`
together with the Gronwall approximation of `Pc.output` whenever `Complex.exp (-(Q - q))` lies in
that dummy-`P` disk. Source: `06-additive.tex:1102–1145`. -/
private lemma exists_additiveB_truncated_flow_approx
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) (K_budget : ℕ) :
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let box := additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∃ (T_cut constant : ℝ) (u_dummy : ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ),
      0 < constant ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T_cut < ‖Q‖ →
        ∀ y ∈ box, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
          IsDummyTruncatedFlow T K_budget upper R q Q y (u_dummy R q Q y) ∧
          (Complex.exp (-(Q - q)) ∈ Metric.ball (0 : ℂ) (2 * dummyRadius T K_budget Q) →
            ‖Pc.output q Q y -
                (u_dummy R q Q y (Complex.exp (-(Q - q))) 1 +
                  passageTruncatedTransform T K_budget upper ‖q‖ (16 * R) q Q
                    (inverseAction (q, y.1, Q)) y
                    (u_dummy R q Q y (Complex.exp (-(Q - q))) 1))‖ ≤
              (constant / 2) * (1 + ‖Q‖) ^ constant *
                ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1)) := by
  obtain ⟨T_cut₁, u_dummy, hdummy⟩ :=
    exists_additiveB_dummy_truncated_flow P hc' hcc Pc upper K_budget
  obtain ⟨T_cut₂, constant, hconst, hgronwall⟩ :=
    additiveB_truncated_flow_gronwall_bound P hc' hcc Pc upper K_budget
  refine ⟨max T_cut₁ T_cut₂, constant, u_dummy, hconst, ?_⟩
  intro q Q hqQ hQ y hy R hR1 hR2
  have hQ₁ : T_cut₁ < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQ
  have hQ₂ : T_cut₂ < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hQ
  have hdf := hdummy q Q hqQ hQ₁ y hy R hR1 hR2
  refine ⟨hdf, fun hP_ball => ?_⟩
  have hq_ne : q ≠ 0 := q_ne_zero_of_mem_wideClockRoom (one_le_additiveBChargeTheta0 Pc) hqQ
  obtain ⟨hinit, hderiv⟩ := hdf.2.2 (Complex.exp (-(Q - q))) hP_ball
  refine hgronwall q Q hqQ hQ₂ y hy R hR1 hR2
    (u_dummy R q Q y (Complex.exp (-(Q - q)))) ?_ ?_
  · rw [← dummyInnerTruncatedTransform_eq_passageTruncatedTransform
      T K_budget upper ‖q‖ (16 * R) hq_ne Q y (u_dummy R q Q y (Complex.exp (-(Q - q))) 0)]
    exact hinit
  · intro τ hτ
    obtain ⟨hstate, hd⟩ := hderiv τ hτ
    refine ⟨hstate, ?_⟩
    rw [← dummyTruncatedDrift_eq_passageTruncatedDrift
      T K_budget upper ‖q‖ (16 * R) q Q
      (additiveBPassagePath (passageMargin (additiveBRoomData S)) q y.1 Q τ) y
      (u_dummy R q Q y (Complex.exp (-(Q - q))) τ)]
    exact hd

set_option maxHeartbeats 400000 in
/-- Step (e): Analytic dummy-`P` extension of the transformed outer endpoint `dummyEndpointValue`
on `ball 0 (2 * dummyRadius T K_budget Q)`, uniform bound on that disk, `DiffContOnCl` on
`ball 0 (dummyRadius T K_budget Q)`, and specialization at `Complex.exp (-(Q - q))` whenever it
lies in `ball 0 (2 * dummyRadius T K_budget Q)`.
Source: `06-additive.tex:1147–1160`. -/
private lemma exists_additiveB_dummy_endpoint_extension
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) (K_budget : ℕ)
    (T_cut₁ : ℝ) (u_dummy : ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ)
    (hdummy :
      let θ₀ := additiveBChargeTheta0 Pc
      let s₀ := additiveBChargeSlope0 S Pc
      let α₀ := additiveBChargeAngle0 Pc
      let box := additiveBBoundedBox S
        (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
        (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T_cut₁ < ‖Q‖ →
        ∀ y ∈ box, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
          IsDummyTruncatedFlow T K_budget upper R q Q y (u_dummy R q Q y)) :
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let box := additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∃ T_cut₂ : ℝ, T_cut₁ ≤ T_cut₂ ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T_cut₂ < ‖Q‖ →
        ∀ y ∈ box, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
          let ρ := dummyRadius T K_budget Q
          let z_dummy := dummyEndpointValue T K_budget upper R q Q y (u_dummy R q Q y)
          0 < ρ ∧
          AnalyticOnNhd ℂ z_dummy (Metric.ball (0 : ℂ) (2 * ρ)) ∧
          DiffContOnCl ℂ z_dummy (Metric.ball (0 : ℂ) ρ) ∧
          (∀ w ∈ Metric.ball (0 : ℂ) (2 * ρ),
            ‖z_dummy w‖ ≤ ‖(S.stateCenter : ℂ)‖ + T.stateRadius) ∧
          (Complex.exp (-(Q - q)) ∈ Metric.ball (0 : ℂ) (2 * ρ) →
            z_dummy (Complex.exp (-(Q - q))) =
              u_dummy R q Q y (Complex.exp (-(Q - q))) 1 +
                passageTruncatedTransform T K_budget upper ‖q‖ (16 * R) q Q
                  (inverseAction (q, y.1, Q)) y
                  (u_dummy R q Q y (Complex.exp (-(Q - q))) 1)) := by
  let M := passageMargin (additiveBRoomData S)
  let α₀ := additiveBChargeAngle0 Pc
  have hM_pos : 0 < M := by
    dsimp [M]
    unfold passageMargin additiveBRoomData
    dsimp only
    have h1 : 0 ≤ ∑ j, |((S.leftPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ j, |((S.rightPower j : ℚ) : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  refine ⟨max T_cut₁ (passagePathThreshold_local M α₀), le_max_left _ _, ?_⟩
  intro q Q hqQ hQ y hy R hR1 hR2
  have hQ₁ : T_cut₁ < ‖Q‖ := lt_of_le_of_lt (le_max_left _ _) hQ
  have hQ_path : passagePathThreshold_local M α₀ < ‖Q‖ := lt_of_le_of_lt (le_max_right _ _) hQ
  obtain ⟨hδ_sm, hδ_tilt, he, hd, hd_out, _⟩ := boundedBox_radii_bounds_local P hc' hcc hy
  obtain ⟨_, hw1, hp_act, hp_near, _, _, hpath⟩ :=
    passagePath_polygon_and_deriv_local T.geometry
      (three_le_additiveBChargeTheta0 Pc) hM_pos (margin_le_additiveBChargeSlope0 Pc)
      (additiveBChargeAngle0_pos Pc) (two_mul_additiveBChargeAngle0_le_tilt Pc)
      (two_mul_additiveBChargeAngle0_le_inv512 Pc) upper hqQ hQ_path hδ_sm hδ_tilt
      (by linarith : ‖Q‖ ≤ 8 * R)
  have hθ3 := three_le_additiveBChargeTheta0 Pc
  have hq3 : 3 < ‖q‖ := lt_of_lt_of_le (lt_of_le_of_lt hθ3 hqQ.1) (Complex.re_le_norm q)
  have hqQ_ratio : 3 * ‖q‖ < ‖Q‖ := hqQ.2.1
  have hQ_pos : 0 < ‖Q‖ := by linarith
  have hqR : ‖q‖ < 4 * R := by linarith
  have hq_inner : q ∈ additiveInnerRoom (additiveBChargeTheta0 Pc) α₀ upper := ⟨hqQ.1, hqQ.2.2.2.1⟩
  have hq_th : T.geometry.threshold < ‖q‖ :=
    lt_of_lt_of_le (lt_trans (geom_threshold_lt_additiveBChargeTheta0 Pc) hqQ.1)
      (Complex.re_le_norm q)
  have h4qR : 4 * ‖q‖ < 16 * R := by linarith
  let p := inverseAction (q, y.1, Q)
  have hp_poly : p ∈ additivePolygon T.geometry.factor T.geometry.slope T.geometry.obstacle
      T.geometry.tilt ‖q‖ (16 * R) upper := by
    dsimp [p]
    rw [← hw1]
    exact (hpath 1 ⟨zero_le_one, le_rfl⟩).1
  have hp_lo : ‖q‖ / 2 ≤ ‖p‖ := by
    dsimp [p]; rw [← hw1]; exact (hpath 1 ⟨zero_le_one, le_rfl⟩).2.2.2.1
  have hp_hi : ‖p‖ ≤ 2 * ‖Q‖ := by
    dsimp [p]; rw [← hw1]; exact (hpath 1 ⟨zero_le_one, le_rfl⟩).2.2.2.2.1
  let x_p := (passageLateralPoint S q Q p y 0).1
  have hx_p_eq : ∀ u : ℂ, (x_p, u) = passageLateralPoint S q Q p y u := fun _ => rfl
  have hx_p_dom : ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
      (x_p, u) ∈ additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
        T.stateRadius upper ‖q‖ (16 * R) := by
    intro u hu
    rw [hx_p_eq]
    exact passageLateralPoint_mem_parameterDomain_local P hc' hcc Pc upper hq_inner hqR hQ_pos
      (by linarith : R ≤ 8 * ‖Q‖) hy hp_poly hu
  obtain ⟨_, han_out, _, hR_end, hprof_ball⟩ :=
    dummyFastProfiles_bounds_local T K_budget hq3 hqQ_ratio hp_lo hp_hi hp_near he hd hd_out
  let ρ := dummyRadius T K_budget Q
  let U := Metric.ball (0 : ℂ) (2 * ρ)
  have hρ_pos : 0 < ρ := dummyRadius_pos T K_budget Q
  have hdf := hdummy q Q hqQ hQ₁ y hy R hR1 hR2
  have hu₁_an : AnalyticOnNhd ℂ (fun w => u_dummy R q Q y w 1) U :=
    hdf.2.1 1 ⟨zero_le_one, le_rfl⟩
  have hu₁_bd : ∀ w ∈ U, ‖u_dummy R q Q y w 1 - (S.stateCenter : ℂ)‖ ≤ T.stateRadius / 2 :=
    fun w hw => ((hdf.2.2 w hw).2 1 ⟨zero_le_one, le_rfl⟩).1
  let z_dummy := dummyEndpointValue T K_budget upper R q Q y (u_dummy R q Q y)
  have hz_an : AnalyticOnNhd ℂ z_dummy U := by
    intro w hw
    have hu_lt : ‖u_dummy R q Q y w 1 - (S.stateCenter : ℂ)‖ < T.stateRadius := by
      linarith [hu₁_bd w hw, T.stateRadius_positive]
    have hE_lt : ‖dummyOuterLeftProfiles S q p y.2.2.1 w‖ < T.fastRadius := by
      linarith [(hprof_ball w hw).2.2.2.1, T.fastRadius_positive]
    have hlat_an : AnalyticAt ℂ
        (fun z : ℂ => passageLateralPoint S q Q p y (u_dummy R q Q y z 1)) w := by
      unfold passageLateralPoint
      exact analyticAt_const.prod (hu₁_an w hw)
    let arg_out : ℂ → AdditiveBPoint S × ComplexSpace S.left.count × ComplexSpace S.right.count :=
      fun z => (passageLateralPoint S q Q p y (u_dummy R q Q y z 1),
        dummyOuterLeftProfiles S q p y.2.2.1 z,
        dummyOuterRightProfiles S Q p y.2.2.2.1)
    have harg_an : AnalyticAt ℂ arg_out w :=
      hlat_an.prod ((han_out w (Set.mem_univ w)).prod analyticAt_const)
    have hout_an : AnalyticAt ℂ
        (fun z : ℂ => dummyOuterTruncatedTransform T K_budget upper ‖q‖ (16 * R) q Q p y z
          (u_dummy R q Q y z 1)) w := by
      have hpt_dom : (arg_out w).1 ∈
          additiveBParameterDomain T.geometry S T.profileRadius T.parameterRadius
            T.stateRadius upper ‖q‖ (16 * R) := by
        dsimp only [arg_out]
        rw [← hx_p_eq]; exact hx_p_dom _ hu_lt
      exact (truncatedTransform_analytic T K_budget upper hq_th h4qR (arg_out w)
        ⟨hpt_dom, hE_lt, hR_end⟩).comp harg_an
    dsimp only [z_dummy, dummyEndpointValue]
    exact (hu₁_an w hw).add hout_an
  have hz_diff : DiffContOnCl ℂ z_dummy (Metric.ball (0 : ℂ) ρ) := by
    have hsub : closure (Metric.ball (0 : ℂ) ρ) ⊆ U := by
      rw [closure_ball _ hρ_pos.ne']
      exact Metric.closedBall_subset_ball (by linarith)
    exact (hz_an.differentiableOn.mono hsub).diffContOnCl
  have hz_bd : ∀ w ∈ U, ‖z_dummy w‖ ≤ ‖(S.stateCenter : ℂ)‖ + T.stateRadius := by
    intro w hw
    have hE_lt : ‖dummyOuterLeftProfiles S q p y.2.2.1 w‖ < T.fastRadius := by
      linarith [(hprof_ball w hw).2.2.2.1, T.fastRadius_positive]
    have hmix_out : ∀ u : ℂ, ‖u - (S.stateCenter : ℂ)‖ < T.stateRadius →
        ‖mixedTransform T K_budget upper ‖q‖ (16 * R) (x_p, u)
            (dummyOuterLeftProfiles S q p y.2.2.1 w)
            (dummyOuterRightProfiles S Q p y.2.2.2.1)‖ ≤ T.stateRadius / 16 := by
      intro u hu
      have hlip := (mixedTransform_lipschitz_at_zero_local T K_budget upper hq_th h4qR
        (hx_p_dom u hu)).2 (hprof_ball w hw).2.2.2.1 hR_end
      exact hlip.trans (hprof_ball w hw).2.2.2.2
    have htrunc_bd := (truncatedTransform_state_lipschitz T K_budget upper hq_th h4qR
      hx_p_dom hE_lt hR_end hmix_out).1 (u_dummy R q Q y w 1)
      (by linarith [hu₁_bd w hw, T.stateRadius_positive])
    have hu_norm : ‖u_dummy R q Q y w 1‖ ≤ ‖(S.stateCenter : ℂ)‖ + T.stateRadius / 2 := by
      have htri : ‖u_dummy R q Q y w 1‖ ≤
          ‖(S.stateCenter : ℂ)‖ + ‖u_dummy R q Q y w 1 - (S.stateCenter : ℂ)‖ := by
        simpa using norm_add_le (S.stateCenter : ℂ) (u_dummy R q Q y w 1 - (S.stateCenter : ℂ))
      linarith [hu₁_bd w hw]
    dsimp [z_dummy, dummyEndpointValue, dummyOuterTruncatedTransform]
    rw [← hx_p_eq]
    calc ‖u_dummy R q Q y w 1 +
            truncatedTransform T K_budget upper ‖q‖ (16 * R) (x_p, u_dummy R q Q y w 1)
              (dummyOuterLeftProfiles S q p y.2.2.1 w)
              (dummyOuterRightProfiles S Q p y.2.2.2.1)‖
        ≤ ‖u_dummy R q Q y w 1‖ +
            ‖truncatedTransform T K_budget upper ‖q‖ (16 * R) (x_p, u_dummy R q Q y w 1)
              (dummyOuterLeftProfiles S q p y.2.2.1 w)
              (dummyOuterRightProfiles S Q p y.2.2.2.1)‖ := norm_add_le _ _
      _ ≤ (‖(S.stateCenter : ℂ)‖ + T.stateRadius / 2) + 5 / 16 * T.stateRadius :=
          add_le_add hu_norm htrunc_bd
      _ ≤ ‖(S.stateCenter : ℂ)‖ + T.stateRadius := by linarith [T.stateRadius_positive]
  refine ⟨hρ_pos, hz_an, hz_diff, hz_bd, fun _ => ?_⟩
  dsimp [z_dummy, dummyEndpointValue]
  rw [dummyOuterTruncatedTransform_eq_passageTruncatedTransform
    T K_budget upper ‖q‖ (16 * R) hp_act]

/-- Step (e): Combining the Cauchy Taylor expansion of `dummyEndpointValue` on
`C(0, dummyRadius T K_budget Q)` with the Step (d) Gronwall approximation (when
`‖Complex.exp (-(Q - q))‖ ≤ ρ Q / 2`) and the direct Cauchy coefficient bound + state-room bound on
`Pc.output` (when `ρ Q / 2 < ‖Complex.exp (-(Q - q))‖`) yields a degree-`K_budget` polynomial in
`Complex.exp (-(Q - q))` approximating `Pc.output q Q y` across the entire wide clock room.
Source: `06-additive.tex:1147–1160`. -/
theorem exists_additiveB_cauchy_charge_expansion
    {S : AdditiveBSpec} {T : AdditiveBResidualTransformation S}
    {A : AdditiveBSlowCoefficientLibrary T} (P : AdditiveBCommonPrimitives A) {c' θ : ℝ}
    (hc' : 0 < c') (hcc : c' ≤ additiveBChargeRoomFraction (additiveBRoomData S))
    (Pc : AdditiveBComplexPassage P c' θ) (upper : Bool) (K_budget : ℕ) :
    let θ₀ := additiveBChargeTheta0 Pc
    let s₀ := additiveBChargeSlope0 S Pc
    let α₀ := additiveBChargeAngle0 Pc
    let box := additiveBBoundedBox S
      (7 / 4 * (c' * min (min P.profileRadius A.formal.fastRadius) T.geometry.tilt))
      (7 / 4 * (c' * P.ordinaryRadius)) (7 / 4 * (c' * P.ordinaryRadius))
    ∃ (T_cut constant : ℝ) (u_dummy : ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ → ℝ → ℂ)
      (coeff : ℕ → ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ),
      0 < constant ∧
      (∀ n R q Q y,
        coeff n R q Q y =
          cauchyTaylorCoeff (dummyRadius T K_budget Q)
            (dummyEndpointValue T K_budget upper R q Q y (u_dummy R q Q y)) n) ∧
      ∀ q Q : ℂ, (q, Q) ∈ additiveWideClockRoom θ₀ s₀ α₀ upper → T_cut < ‖Q‖ →
        ∀ y ∈ box, ∀ R : ℝ, ‖Q‖ ≤ 4 * 2 * R → R ≤ 4 * 2 * ‖Q‖ →
          IsDummyTruncatedFlow T K_budget upper R q Q y (u_dummy R q Q y) ∧
          ‖Pc.output q Q y -
              ∑ n ∈ Finset.range (K_budget + 1),
                Complex.exp (-(n : ℂ) * (Q - q)) * coeff n R q Q y‖ ≤
            (constant / 2) * (1 + ‖Q‖) ^ constant *
              ‖Complex.exp (-(Q - q))‖ ^ (K_budget + 1) := by
  obtain ⟨T_cut₁, C₁, u_dummy, hC₁, hflow⟩ :=
    exists_additiveB_truncated_flow_approx P hc' hcc Pc upper K_budget
  obtain ⟨T_cut₂, hT_le, hdummy_ext⟩ :=
    exists_additiveB_dummy_endpoint_extension P hc' hcc Pc upper K_budget T_cut₁ u_dummy
      (fun q Q hqQ hQ y hy R hR1 hR2 => (hflow q Q hqQ hQ y hy R hR1 hR2).1)
  let B₀ : ℝ := ‖(S.stateCenter : ℂ)‖ + T.stateRadius
  have hB₀_pos : 0 < B₀ := by dsimp [B₀]; linarith [norm_nonneg (S.stateCenter : ℂ), T.stateRadius_positive]
  let B_out : ℝ := ‖(S.stateCenter : ℂ)‖ + S.stateRadius / 2 + 1
  have hB_out_pos : 0 < B_out := by
    have hs_pos : 0 < S.stateRadius := lt_trans (by positivity [T.stateRadius_positive])
      (lt_of_lt_of_le T.stateRadius_small (by linarith [T.stateRadius_positive, T.stateRadius_small]))
    dsimp [B_out]
    linarith [norm_nonneg (S.stateCenter : ℂ)]
  let c_ρ : ℝ := dummyRadiusConst T K_budget
  have hc_ρ_pos : 0 < c_ρ := dummyRadiusConst_pos T K_budget
  let E_ρ : ℕ := dummyRadiusExp S K_budget
  let M_amp : ℝ := 2 * (B_out + ((K_budget + 1 : ℕ) : ℝ) * B₀) + 1
  have hM_amp_pos : 0 < M_amp := by dsimp [M_amp]; positivity
  let C₂ : ℝ := max (2 * (M_amp * (2 / c_ρ) ^ (K_budget + 1))) (((E_ρ * (K_budget + 1) : ℕ) : ℝ) + 1)
  have hC₂_pos : 0 < C₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let constant : ℝ := C₁ + C₂
  have hconst_pos : 0 < constant := add_pos hC₁ hC₂_pos
  let coeff : ℕ → ℝ → ℂ → ℂ → AdditiveBBoundedPoint S → ℂ :=
    fun n R q Q y =>
      cauchyTaylorCoeff (dummyRadius T K_budget Q)
        (dummyEndpointValue T K_budget upper R q Q y (u_dummy R q Q y)) n
  refine ⟨T_cut₂, constant, u_dummy, coeff, hconst_pos, fun _ _ _ _ _ => rfl, ?_⟩
  intro q Q hqQ hQ y hy R hR1 hR2
  have hQ₁ : T_cut₁ < ‖Q‖ := lt_of_le_of_lt hT_le hQ
  obtain ⟨hdf, hgronwall_cond⟩ := hflow q Q hqQ hQ₁ y hy R hR1 hR2
  obtain ⟨hρ_pos, _, hz_diff, hz_bd, hz_spec⟩ := hdummy_ext q Q hqQ hQ y hy R hR1 hR2
  refine ⟨hdf, ?_⟩
  let ρ := dummyRadius T K_budget Q
  let z_dummy := dummyEndpointValue T K_budget upper R q Q y (u_dummy R q Q y)
  let P_val := Complex.exp (-(Q - q))
  have hz_sphere : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, ‖z_dummy w‖ ≤ B₀ := by
    intro w hw
    have hw_norm : ‖w‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    exact hz_bd w (by rw [Metric.mem_ball, dist_zero_right, hw_norm]; linarith)
  have h1Q : 1 ≤ 1 + ‖Q‖ := by linarith [norm_nonneg Q]
  have h1Q_pos : 0 < 1 + ‖Q‖ := by linarith
  have hsum_comm :
      ∑ j ∈ Finset.range (K_budget + 1), cauchyTaylorCoeff ρ z_dummy j * P_val ^ j =
      ∑ n ∈ Finset.range (K_budget + 1), Complex.exp (-(n : ℂ) * (Q - q)) * coeff n R q Q y := by
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [coeff, ρ, z_dummy, P_val]
    rw [← Complex.exp_nat_mul]
    ring_nf
  have hX_pow :
      (2 * (‖P_val‖ / ρ)) ^ (K_budget + 1) =
        (2 / c_ρ) ^ (K_budget + 1) * (1 + ‖Q‖) ^ (E_ρ * (K_budget + 1)) *
          ‖P_val‖ ^ (K_budget + 1) := by
    have hdiv_eq : 2 * (‖P_val‖ / ρ) = (2 / c_ρ) * (1 + ‖Q‖) ^ E_ρ * ‖P_val‖ := by
      dsimp [ρ, c_ρ, E_ρ]
      unfold dummyRadius
      have hc_ne : dummyRadiusConst T K_budget ≠ 0 := hc_ρ_pos.ne'
      have hp_ne : (1 + ‖Q‖) ^ dummyRadiusExp S K_budget ≠ 0 := pow_ne_zero _ h1Q_pos.ne'
      field_simp [hc_ne, hp_ne]
    rw [hdiv_eq, mul_pow, mul_pow, ← pow_mul]
  have hC₂_amp : M_amp * (2 * (‖P_val‖ / ρ)) ^ (K_budget + 1) ≤
      (C₂ / 2) * (1 + ‖Q‖) ^ C₂ * ‖P_val‖ ^ (K_budget + 1) := by
    have hM_le : M_amp * (2 / c_ρ) ^ (K_budget + 1) ≤ C₂ / 2 := by
      have : 2 * (M_amp * (2 / c_ρ) ^ (K_budget + 1)) ≤ C₂ := le_max_left _ _
      linarith
    have hexp_le : ((E_ρ * (K_budget + 1) : ℕ) : ℝ) ≤ C₂ := by
      have : ((E_ρ * (K_budget + 1) : ℕ) : ℝ) + 1 ≤ C₂ := le_max_right _ _
      linarith
    have hpow_Q : (1 + ‖Q‖) ^ (E_ρ * (K_budget + 1)) ≤ (1 + ‖Q‖) ^ C₂ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le h1Q hexp_le
    rw [hX_pow]
    calc M_amp * ((2 / c_ρ) ^ (K_budget + 1) * (1 + ‖Q‖) ^ (E_ρ * (K_budget + 1)) *
            ‖P_val‖ ^ (K_budget + 1))
        = (M_amp * (2 / c_ρ) ^ (K_budget + 1)) * (1 + ‖Q‖) ^ (E_ρ * (K_budget + 1)) *
            ‖P_val‖ ^ (K_budget + 1) := by ring
      _ ≤ (C₂ / 2) * (1 + ‖Q‖) ^ C₂ * ‖P_val‖ ^ (K_budget + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul hM_le hpow_Q (by positivity) (by positivity)
  have hpow_C₁ : (1 + ‖Q‖) ^ C₁ ≤ (1 + ‖Q‖) ^ constant :=
    Real.rpow_le_rpow_of_exponent_le h1Q (by dsimp [constant]; linarith)
  have hpow_C₂ : (1 + ‖Q‖) ^ C₂ ≤ (1 + ‖Q‖) ^ constant :=
    Real.rpow_le_rpow_of_exponent_le h1Q (by dsimp [constant]; linarith)
  have h1_le_K : (1 : ℝ) ≤ ((K_budget + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K_budget
  by_cases hP_le : ‖P_val‖ ≤ ρ / 2
  · have hP_ball : P_val ∈ Metric.ball (0 : ℂ) (2 * ρ) := by
      rw [Metric.mem_ball, dist_zero_right]
      linarith
    have hgron : ‖Pc.output q Q y - z_dummy P_val‖ ≤
        (C₁ / 2) * (1 + ‖Q‖) ^ C₁ * ‖P_val‖ ^ (K_budget + 1) := by
      dsimp only [z_dummy, P_val]
      rw [hz_spec hP_ball]
      exact hgronwall_cond hP_ball
    have hcauchy_rem :
        ‖z_dummy P_val -
            ∑ n ∈ Finset.range (K_budget + 1),
              Complex.exp (-(n : ℂ) * (Q - q)) * coeff n R q Q y‖ ≤
          2 * B₀ * (‖P_val‖ / ρ) ^ (K_budget + 1) := by
      rw [← hsum_comm]
      exact cauchy_taylor_remainder_bound hρ_pos hB₀_pos.le hz_diff hz_sphere K_budget hP_le
    have hrem_le : 2 * B₀ * (‖P_val‖ / ρ) ^ (K_budget + 1) ≤
        (C₂ / 2) * (1 + ‖Q‖) ^ C₂ * ‖P_val‖ ^ (K_budget + 1) := by
      have h2B₀ : 2 * B₀ ≤ M_amp := by
        dsimp [M_amp]
        nlinarith [hB_out_pos, hB₀_pos, h1_le_K]
      have hdiv_nn : 0 ≤ ‖P_val‖ / ρ := div_nonneg (norm_nonneg _) hρ_pos.le
      have hpow_le : (‖P_val‖ / ρ) ^ (K_budget + 1) ≤ (2 * (‖P_val‖ / ρ)) ^ (K_budget + 1) :=
        pow_le_pow_left₀ hdiv_nn (by linarith) _
      exact (mul_le_mul h2B₀ hpow_le (by positivity) hM_amp_pos.le).trans hC₂_amp
    calc ‖Pc.output q Q y -
            ∑ n ∈ Finset.range (K_budget + 1),
              Complex.exp (-(n : ℂ) * (Q - q)) * coeff n R q Q y‖
        ≤ ‖Pc.output q Q y - z_dummy P_val‖ +
            ‖z_dummy P_val -
              ∑ n ∈ Finset.range (K_budget + 1),
                Complex.exp (-(n : ℂ) * (Q - q)) * coeff n R q Q y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (C₁ / 2) * (1 + ‖Q‖) ^ C₁ * ‖P_val‖ ^ (K_budget + 1) +
            (C₂ / 2) * (1 + ‖Q‖) ^ C₂ * ‖P_val‖ ^ (K_budget + 1) :=
          add_le_add hgron (hcauchy_rem.trans hrem_le)
      _ ≤ (C₁ / 2) * (1 + ‖Q‖) ^ constant * ‖P_val‖ ^ (K_budget + 1) +
            (C₂ / 2) * (1 + ‖Q‖) ^ constant * ‖P_val‖ ^ (K_budget + 1) := by
          refine add_le_add ?_ ?_
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_C₁ (by positivity)) (by positivity)
          · exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow_C₂ (by positivity)) (by positivity)
      _ = (constant / 2) * (1 + ‖Q‖) ^ constant * ‖P_val‖ ^ (K_budget + 1) := by
          dsimp [constant]; ring
  · let X : ℝ := 2 * (‖P_val‖ / ρ)
    have hρ_lt : ρ < 2 * ‖P_val‖ := by linarith
    have h1X : 1 ≤ X := by
      dsimp [X]
      rw [← mul_div_assoc]
      exact (one_le_div hρ_pos).mpr hρ_lt.le
    have hX_nn : 0 ≤ X := by linarith
    have hout_room := passageOutput_mem_stateRoom_local hc' Pc
      (threshold_le_additiveBChargeTheta0 Pc) (slope_le_additiveBChargeSlope0 Pc)
      (additiveBChargeAngle0_le_angle Pc) upper hqQ hy
    have hout_bd : ‖Pc.output q Q y‖ ≤ B_out * X ^ (K_budget + 1) := by
      have htri : ‖Pc.output q Q y‖ ≤
          ‖(S.stateCenter : ℂ)‖ + ‖Pc.output q Q y - (S.stateCenter : ℂ)‖ := by
        simpa using norm_add_le (S.stateCenter : ℂ) (Pc.output q Q y - (S.stateCenter : ℂ))
      have hle_Bout : ‖Pc.output q Q y‖ ≤ B_out := by dsimp [B_out]; linarith
      calc ‖Pc.output q Q y‖ ≤ B_out * 1 := by linarith
        _ ≤ B_out * X ^ (K_budget + 1) :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ h1X) hB_out_pos.le
    have hsum_bd :
        ‖∑ n ∈ Finset.range (K_budget + 1),
            Complex.exp (-(n : ℂ) * (Q - q)) * coeff n R q Q y‖ ≤
          ((K_budget + 1 : ℕ) : ℝ) * (B₀ * X ^ (K_budget + 1)) := by
      rw [← hsum_comm]
      calc ‖∑ j ∈ Finset.range (K_budget + 1), cauchyTaylorCoeff ρ z_dummy j * P_val ^ j‖
          ≤ ∑ j ∈ Finset.range (K_budget + 1), ‖cauchyTaylorCoeff ρ z_dummy j * P_val ^ j‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.range (K_budget + 1), (B₀ * X ^ (K_budget + 1)) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj_le : j ≤ K_budget + 1 := Nat.le_of_lt (Finset.mem_range.mp hj)
            have hcj := cauchyTaylorCoeff_bound hρ_pos hB₀_pos.le hz_sphere j
            have hdiv_nn : 0 ≤ ‖P_val‖ / ρ := div_nonneg (norm_nonneg _) hρ_pos.le
            have hdiv_le_X : ‖P_val‖ / ρ ≤ X := by dsimp [X]; linarith
            rw [norm_mul, norm_pow]
            calc ‖cauchyTaylorCoeff ρ z_dummy j‖ * ‖P_val‖ ^ j
                ≤ (B₀ / ρ ^ j) * ‖P_val‖ ^ j :=
                  mul_le_mul_of_nonneg_right hcj (by positivity)
              _ = B₀ * (‖P_val‖ / ρ) ^ j := by rw [div_pow]; ring
              _ ≤ B₀ * X ^ j :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hdiv_nn hdiv_le_X j) hB₀_pos.le
              _ ≤ B₀ * X ^ (K_budget + 1) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1X hj_le) hB₀_pos.le
        _ = ((K_budget + 1 : ℕ) : ℝ) * (B₀ * X ^ (K_budget + 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    calc ‖Pc.output q Q y -
            ∑ n ∈ Finset.range (K_budget + 1),
              Complex.exp (-(n : ℂ) * (Q - q)) * coeff n R q Q y‖
        ≤ ‖Pc.output q Q y‖ +
            ‖∑ n ∈ Finset.range (K_budget + 1),
              Complex.exp (-(n : ℂ) * (Q - q)) * coeff n R q Q y‖ :=
          norm_sub_le _ _
      _ ≤ B_out * X ^ (K_budget + 1) + ((K_budget + 1 : ℕ) : ℝ) * (B₀ * X ^ (K_budget + 1)) :=
          add_le_add hout_bd hsum_bd
      _ = (B_out + ((K_budget + 1 : ℕ) : ℝ) * B₀) * X ^ (K_budget + 1) := by ring
      _ ≤ M_amp * X ^ (K_budget + 1) :=
          mul_le_mul_of_nonneg_right (by dsimp [M_amp]; linarith) (by positivity)
      _ ≤ (C₂ / 2) * (1 + ‖Q‖) ^ C₂ * ‖P_val‖ ^ (K_budget + 1) := hC₂_amp
      _ ≤ (constant / 2) * (1 + ‖Q‖) ^ constant * ‖P_val‖ ^ (K_budget + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (by dsimp [constant]; linarith) hpow_C₂
            (Real.rpow_nonneg h1Q_pos.le _) (by positivity)

end Hilbert16.AdditiveB
