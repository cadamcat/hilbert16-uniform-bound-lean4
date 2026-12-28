import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
/-!
# Sup bound of the input logarithm on the state disk
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Put `r = R.stateRadius`, `K = R.inputMajorant μ`. By `R.input_coeff_bound`,
`‖h_m‖ ‖v‖^m ≤ ‖h_m‖ (8 r)^m (1/2)^m ≤ K (1/2)^m` (`‖v‖ < 4 r`, `r > 0`). So the series is
absolutely summable (`Summable.of_norm_bounded` with the geometric series
`summable_geometric_two` scaled by `K`), and `‖∑' h_m v^m‖ ≤ ∑' K (1/2)^m = 2 K`
(`norm_tsum_le_tsum_norm`, `Summable.tsum_le_tsum`, `tsum_geometric_two`). -/
/-- On the state disk the input logarithm is bounded by twice its coefficient
majorant. -/
theorem fastInputLog_bound (S : MixedSpec) (R : FastChartRoom S) {N : ℕ}
    (μ : MixedFastIndex S) (x : MixedChartParameter S)
    (hx : x ∈ fastBaseDomain S N (4 * R.parameterRadius))
    (hB : mixedChartRightCharge S μ < N) {v : ℂ} (hv : ‖v‖ < 4 * R.stateRadius) :
    ‖fastInputLog S μ (x, v)‖ ≤ 2 * R.inputMajorant μ := by
  let f : ℕ → ℂ := fun m => fastInputCoeff S x.1 x.2.2 μ m * v ^ m
  have hpow (m : ℕ) : ‖v‖ ^ m ≤ (8 * R.stateRadius) ^ m * (1 / 2 : ℝ) ^ m := by
    have hratio : ‖v‖ ≤ (8 * R.stateRadius) * (1 / 2 : ℝ) := by
      nlinarith [hv]
    calc
      ‖v‖ ^ m ≤ ((8 * R.stateRadius) * (1 / 2 : ℝ)) ^ m := by
        exact pow_le_pow_left₀ (by positivity) hratio m
      _ = (8 * R.stateRadius) ^ m * (1 / 2 : ℝ) ^ m := by rw [mul_pow]
  have hbound (m : ℕ) : ‖f m‖ ≤ R.inputMajorant μ * (1 / 2 : ℝ) ^ m := by
    have hcoeff := R.input_coeff_bound N μ x m hx hB
    dsimp [f]
    rw [norm_mul, norm_pow]
    calc
      ‖fastInputCoeff S x.1 x.2.2 μ m‖ * ‖v‖ ^ m ≤
          ‖fastInputCoeff S x.1 x.2.2 μ m‖ *
            ((8 * R.stateRadius) ^ m * (1 / 2 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left (hpow m) (norm_nonneg _)
      _ = (‖fastInputCoeff S x.1 x.2.2 μ m‖ * (8 * R.stateRadius) ^ m) *
            (1 / 2 : ℝ) ^ m := by ring
      _ ≤ R.inputMajorant μ * (1 / 2 : ℝ) ^ m :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hmajorant : Summable (fun m : ℕ => R.inputMajorant μ * (1 / 2 : ℝ) ^ m) :=
    Summable.mul_left _ summable_geometric_two
  have hnorm : Summable (fun m : ℕ => ‖f m‖) :=
    hmajorant.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  calc
    ‖fastInputLog S μ (x, v)‖ = ‖∑' m : ℕ, f m‖ := by simp [fastInputLog, f]
    _ ≤ ∑' m : ℕ, ‖f m‖ := norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' m : ℕ, R.inputMajorant μ * (1 / 2 : ℝ) ^ m :=
      hnorm.tsum_le_tsum hbound hmajorant
    _ = 2 * R.inputMajorant μ := by rw [tsum_mul_left, tsum_geometric_two]; ring

end Hilbert16.MixedLayers
