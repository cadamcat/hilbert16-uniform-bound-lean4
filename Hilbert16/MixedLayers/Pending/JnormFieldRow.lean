import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.FieldRowNorm
/-!
# The joint norm of the reduced field
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

/- Proof sketch. Unfold `jnorm`; termwise `snorm_fieldSer_le S h hη T w q hq hq1 m` and `mul_le_mul_right'`; the bound is `B δ (σ r) ^ m` (`mul_pow`, ring); `ENNReal.tsum_mul_left`, `ENNReal.tsum_geometric`, and `(1 - σ r)⁻¹ ≤ 2` from `hr` (as in the proof of `fastGraph_snorm_le`, FastGraphBound.lean). -/
/-- With state weight `r` and `σ r ≤ 1/2`, the joint norm of the reduced field is at most twice its row bound. -/
theorem jnorm_fieldSer_le (S : MixedSpec) (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius)
    (T : Set (MixedFastIndex S)) (w q r : ℝ≥0) (hq : (q : ℝ) = 2 * w / S.profileRadius)
    (hq1 : q < 1) (hr : ((2 / S.stateRadius).toNNReal : ℝ≥0∞) * r ≤ 1 / 2) :
    jnorm T w r (fieldSer S η) ≤
      2 * (S.field.bound.toNNReal : ℝ≥0∞) *
        (((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1) := by
  set B : ℝ≥0∞ := (S.field.bound.toNNReal : ℝ≥0∞)
  set σ : ℝ≥0∞ := ((2 / S.stateRadius).toNNReal : ℝ≥0∞)
  set δ : ℝ≥0∞ := ((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1
  have hrow : ∀ m : ℕ, snorm T w (PowerSeries.coeff m (fieldSer S η)) ≤ B * σ ^ m * δ :=
    fun m => snorm_fieldSer_le S h hη T w q hq hq1 m
  have hsum : (∑' m : ℕ, snorm T w (PowerSeries.coeff m (fieldSer S η)) *
      (r : ℝ≥0∞) ^ m) ≤ 2 * B * δ := by
    calc
      _ ≤ ∑' m : ℕ, B * δ * (σ * (r : ℝ≥0∞)) ^ m := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        calc
          _ ≤ (B * σ ^ m * δ) * (r : ℝ≥0∞) ^ m :=
            mul_le_mul' (hrow m) le_rfl
          _ = B * δ * (σ * (r : ℝ≥0∞)) ^ m := by rw [mul_pow]; ring
      _ = B * δ * (1 - σ * (r : ℝ≥0∞))⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
      _ ≤ B * δ * 2 := by
        have h2 : (1 : ℝ≥0∞) / 2 ≤ 1 - σ * (r : ℝ≥0∞) := by
          rw [ENNReal.le_sub_iff_add_le_right
            (ne_of_lt (hr.trans_lt (by norm_num))) (hr.trans (by norm_num))]
          calc
            (1 : ℝ≥0∞) / 2 + σ * (r : ℝ≥0∞) ≤ 1 / 2 + 1 / 2 := by gcongr
            _ = 1 := ENNReal.add_halves 1
        calc
          B * δ * (1 - σ * (r : ℝ≥0∞))⁻¹ ≤ B * δ * ((1 : ℝ≥0∞) / 2)⁻¹ := by
            gcongr
          _ = B * δ * 2 := by simp
      _ = 2 * B * δ := by ring
  simpa [jnorm, B, δ] using hsum

end Hilbert16.MixedLayers
