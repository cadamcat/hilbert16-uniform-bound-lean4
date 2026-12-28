import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.FieldRowNorm
import Hilbert16.MixedLayers.Pending.SnormLeCoeff
/-!
# The joint norm of the state derivative of the reduced field
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

private theorem cf_C_mul_for_deriv {n : ℕ} (a : ℂ) (s : FastSeries n)
    (μ : Fin n → ℕ) :
    cf (MvPowerSeries.C a * s) μ = a * cf s μ := by
  simp [cf, MvPowerSeries.coeff_C_mul]

private theorem cf_mul_natCast_add_one_for_deriv {n : ℕ} (s : FastSeries n)
    (k : ℕ) (μ : Fin n → ℕ) :
    cf (s * ((k : FastSeries n) + 1)) μ = cf s μ * ((k : ℂ) + 1) := by
  rw [show ((k : FastSeries n) + 1) = ((k + 1 : ℕ) : FastSeries n) by push_cast; rfl,
    ← map_natCast (MvPowerSeries.C (σ := Fin n) (R := ℂ)), mul_comm,
    cf_C_mul_for_deriv, mul_comm]
  push_cast
  ring

/- Proof sketch. `PowerSeries.coeff_derivative`: row `m` is `coeff (m + 1) (fieldSer) * (m + 1)`; its coefficients are `(m + 1)` times those of row `m + 1` (`cf` of a product with a natural cast, cf. `cf_mul_natCast_add_one` in FastJointDefs.lean), so `snorm_le_of_coeff_le` with `K = m + 1` and `snorm_fieldSer_le` bound it by `(m + 1) B σ^(m+1) δ`. Use `m + 1 ≤ 2 ^ m` (`Nat.lt_two_pow_self` or induction) so the term is at most `σ B δ (2 σ r) ^ m`; sum with `ENNReal.tsum_geometric`, and `(1 - 2 σ r)⁻¹ ≤ 2` from `hr`. -/
/-- With state weight `r` and `σ r ≤ 1/4`, the joint norm of the state derivative of the reduced field is at most `2 σ` times its row bound. -/
theorem jnorm_derivative_fieldSer_le (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    (T : Set (MixedFastIndex S)) (w q r : ℝ≥0) (hq : (q : ℝ) = 2 * w / S.profileRadius)
    (hq1 : q < 1) (hr : ((2 / S.stateRadius).toNNReal : ℝ≥0∞) * r ≤ 1 / 4) :
    jnorm T w r (PowerSeries.derivative (fieldSer S η)) ≤
      2 * ((2 / S.stateRadius).toNNReal : ℝ≥0∞) * (S.field.bound.toNNReal : ℝ≥0∞) *
        (((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1) := by
  set B : ℝ≥0∞ := (S.field.bound.toNNReal : ℝ≥0∞)
  set σ : ℝ≥0∞ := ((2 / S.stateRadius).toNNReal : ℝ≥0∞)
  set δ : ℝ≥0∞ :=
    (((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1)
  have hrow (m : ℕ) :
      snorm T w (PowerSeries.coeff m (PowerSeries.derivative (fieldSer S η))) ≤
        ((m + 1 : ℕ) : ℝ≥0∞) * B * σ ^ (m + 1) * δ := by
    have hcoeff : ∀ μ ∈ T,
        ‖cf (PowerSeries.coeff m (PowerSeries.derivative (fieldSer S η))) μ‖ ≤
          ((m + 1 : ℕ) : ℝ) * ‖cf (PowerSeries.coeff (m + 1) (fieldSer S η)) μ‖ := by
      intro μ hμ
      rw [PowerSeries.coeff_derivative, cf_mul_natCast_add_one_for_deriv, norm_mul]
      rw [show (m : ℂ) + 1 = ((m + 1 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast]
      exact le_of_eq (by ring)
    have hle := snorm_le_of_coeff_le (T := T) (w := w)
      (s := PowerSeries.coeff m (PowerSeries.derivative (fieldSer S η)))
      (t := PowerSeries.coeff (m + 1) (fieldSer S η))
      (K := ((m + 1 : ℕ) : ℝ≥0)) hcoeff
    calc
      _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) *
          snorm T w (PowerSeries.coeff (m + 1) (fieldSer S η)) := hle
      _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) * (B * σ ^ (m + 1) * δ) := by
        calc
          _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) *
              ((S.field.bound.toNNReal : ℝ≥0∞) *
                ((2 / S.stateRadius).toNNReal : ℝ≥0∞) ^ (m + 1) *
                (((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1)) := by
            gcongr
            exact snorm_fieldSer_le S h hη T w q hq hq1 (m + 1)
          _ = ((m + 1 : ℕ) : ℝ≥0∞) * (B * σ ^ (m + 1) * δ) := by ring
      _ = ((m + 1 : ℕ) : ℝ≥0∞) * B * σ ^ (m + 1) * δ := by ring

  have hpow : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
        rw [pow_succ]
        omega

  unfold jnorm
  calc
    _ ≤ ∑' m : ℕ,
        (((m + 1 : ℕ) : ℝ≥0∞) * B * σ ^ (m + 1) * δ) *
          (r : ℝ≥0∞) ^ m := by
      refine ENNReal.tsum_le_tsum fun m => ?_
      gcongr
      exact hrow m
    _ ≤ ∑' m : ℕ, σ * B * δ * (2 * σ * (r : ℝ≥0∞)) ^ m := by
      refine ENNReal.tsum_le_tsum fun m => ?_
      calc
        (((m + 1 : ℕ) : ℝ≥0∞) * B * σ ^ (m + 1) * δ) *
            (r : ℝ≥0∞) ^ m
            ≤ (2 : ℝ≥0∞) ^ m * B * σ ^ (m + 1) * δ *
                (r : ℝ≥0∞) ^ m := by
              gcongr
              exact_mod_cast hpow m
        _ = σ * B * δ * (2 * σ * (r : ℝ≥0∞)) ^ m := by
          rw [pow_succ, mul_pow, mul_pow]
          ring
    _ = σ * B * δ * (1 - 2 * σ * (r : ℝ≥0∞))⁻¹ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ ≤ σ * B * δ * 2 := by
      have hsmall : 2 * σ * (r : ℝ≥0∞) ≤ (1 : ℝ≥0∞) / 2 := by
        let σ₀ : ℝ≥0 := (2 / S.stateRadius).toNNReal
        have hsrENN : (σ₀ : ℝ≥0∞) * r ≤ (1 / 4 : ℝ≥0∞) := by
          simpa [σ₀, σ] using hr
        have hsrCast : (↑(σ₀ * r) : ℝ≥0∞) ≤ ↑(1 / 4 : ℝ≥0) := by
          rw [ENNReal.coe_mul, ENNReal.coe_div (by norm_num : (4 : ℝ≥0) ≠ 0)]
          exact hsrENN
        have hsr : σ₀ * r ≤ (1 / 4 : ℝ≥0) := ENNReal.coe_le_coe.mp hsrCast
        have hsrR : (σ₀ : ℝ) * (r : ℝ) ≤ (1 / 4 : ℝ) := by exact_mod_cast hsr
        have hsmallR : (2 : ℝ) * ((σ₀ : ℝ) * (r : ℝ)) ≤ 1 / 2 := by
          nlinarith
        have hsmallNN : (2 : ℝ≥0) * (σ₀ * r) ≤ 1 / 2 := by exact_mod_cast hsmallR
        have hsmallCast :
            (↑((2 : ℝ≥0) * (σ₀ * r)) : ℝ≥0∞) ≤ ↑(1 / 2 : ℝ≥0) := by
          exact_mod_cast hsmallNN
        simpa [σ₀, σ, ENNReal.coe_mul, ENNReal.coe_div, mul_assoc] using hsmallCast
      have hden : (1 : ℝ≥0∞) / 2 ≤ 1 - 2 * σ * (r : ℝ≥0∞) := by
        rw [ENNReal.le_sub_iff_add_le_right
          (ne_of_lt (hsmall.trans_lt (by norm_num)))
          (hsmall.trans (by norm_num))]
        calc
          1 / 2 + 2 * σ * (r : ℝ≥0∞) ≤ 1 / 2 + 1 / 2 := by gcongr
          _ = 1 := ENNReal.add_halves 1
      calc
        σ * B * δ * (1 - 2 * σ * (r : ℝ≥0∞))⁻¹ ≤
            σ * B * δ * ((1 : ℝ≥0∞) / 2)⁻¹ := by
          gcongr
        _ = σ * B * δ * 2 := by norm_num
    _ = 2 * σ * B * δ := by ring

end Hilbert16.MixedLayers
