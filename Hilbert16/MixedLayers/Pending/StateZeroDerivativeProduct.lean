import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastJointNorm
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.SnormMul
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators ENNReal NNReal

/-- Source: `08-mixed.tex:825–850,1084–1118`.

The state degree0 of g*f_derivative is precisely g_0*f_1. Apply snorm_mul_le and snorm_coeff_le_jnorm at degrees0 and1. Cancel the positive finite weight r in ENNReal to get1/r. No higher state coefficient enters this coupling.
Constants: 1/r on the same positive state radius; no fast-constant-row assumption. -/
theorem snorm_stateZero_derivative_product_le {n : ℕ}
    {T : Set (Fin n → ℕ)} (hT : IsLowerSet T) (w r : ℝ≥0) (hr : 0 < r)
    (g f : StateSeries n) :
    snorm T w (PowerSeries.coeff 0 (g * PowerSeries.derivative f)) ≤
      (r : ℝ≥0∞)⁻¹ * jnorm T w r g * jnorm T w r f := by
  have hcoeff : PowerSeries.coeff 0 (g * PowerSeries.derivative f) =
      PowerSeries.coeff 0 g * PowerSeries.coeff 1 f := by
    simp [PowerSeries.coeff_mul, PowerSeries.coeff_derivative]
  have hg0 : snorm T w (PowerSeries.coeff 0 g) ≤ jnorm T w r g := by
    simpa using snorm_coeff_le_jnorm T w r g 0
  have hf1r : snorm T w (PowerSeries.coeff 1 f) * (r : ℝ≥0∞) ≤
      jnorm T w r f := by
    simpa using snorm_coeff_le_jnorm T w r f 1
  have hr₀ : (r : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (ne_of_gt hr)
  have hrTop : (r : ℝ≥0∞) ≠ ⊤ := by simp
  have hf1 : snorm T w (PowerSeries.coeff 1 f) ≤
      (r : ℝ≥0∞)⁻¹ * jnorm T w r f := by
    calc
      snorm T w (PowerSeries.coeff 1 f) =
          snorm T w (PowerSeries.coeff 1 f) *
            ((r : ℝ≥0∞) * (r : ℝ≥0∞)⁻¹) := by
        rw [ENNReal.mul_inv_cancel hr₀ hrTop, mul_one]
      _ = (snorm T w (PowerSeries.coeff 1 f) * (r : ℝ≥0∞)) *
          (r : ℝ≥0∞)⁻¹ := by rw [mul_assoc]
      _ ≤ jnorm T w r f * (r : ℝ≥0∞)⁻¹ :=
        mul_le_mul_of_nonneg_right hf1r (zero_le : 0 ≤ (r : ℝ≥0∞)⁻¹)
      _ = (r : ℝ≥0∞)⁻¹ * jnorm T w r f := mul_comm _ _
  calc
    snorm T w (PowerSeries.coeff 0 (g * PowerSeries.derivative f)) =
        snorm T w (PowerSeries.coeff 0 g * PowerSeries.coeff 1 f) := by
      rw [hcoeff]
    _ ≤ snorm T w (PowerSeries.coeff 0 g) * snorm T w (PowerSeries.coeff 1 f) :=
      snorm_mul_le hT w _ _
    _ ≤ jnorm T w r g * (snorm T w (PowerSeries.coeff 1 f)) :=
      mul_le_mul_of_nonneg_right hg0
        (zero_le : 0 ≤ snorm T w (PowerSeries.coeff 1 f))
    _ ≤ jnorm T w r g * ((r : ℝ≥0∞)⁻¹ * jnorm T w r f) :=
      mul_le_mul_of_nonneg_left hf1 (zero_le : 0 ≤ jnorm T w r g)
    _ = (r : ℝ≥0∞)⁻¹ * jnorm T w r g * jnorm T w r f := by ac_rfl

end Hilbert16.MixedLayers
