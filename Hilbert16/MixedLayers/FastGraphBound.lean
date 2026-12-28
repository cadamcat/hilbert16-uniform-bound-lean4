import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ChargeSetsLower
import Hilbert16.MixedLayers.Pending.CompositionSeries
import Hilbert16.MixedLayers.Pending.FastGraphDivisor
import Hilbert16.MixedLayers.Pending.FastGraphFix
import Hilbert16.MixedLayers.Pending.FieldRowNorm
import Hilbert16.MixedLayers.Pending.SnormDegLE
import Hilbert16.MixedLayers.Pending.SnormLeCoeff
import Hilbert16.MixedLayers.Pending.SnormMonoSet
import Hilbert16.MixedLayers.Pending.SnormVcompStrict
/-!
# The output graph contraction in the weighted coefficient norm

On the output charge quotient the graph equation `(Δ + c) φ = g(X, Y, φ)` has
divisors of size at least `|c| / 2 ≥ 32`. Since the field row of fast degree
zero vanishes, the coefficients of degree `D + 1` of the right side only see
the graph in degrees `≤ D`; induction on the degree keeps the graph in a fixed
small ball of the weighted norm.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

theorem cf_graphSer (S : MixedSpec) (x : MixedChartParameter S) (μ : MixedFastIndex S) :
    cf (graphSer S x) μ = fastGraphCoeff S x.1 x.2.2 μ := by
  rw [graphSer, cf_ser]
  rfl

theorem coeff_zero_fieldSer (S : MixedSpec) (η : ComplexSpace S.ordinaryDimension) (m : ℕ) :
    MvPowerSeries.coeff 0 (PowerSeries.coeff m (fieldSer S η)) = 0 := by
  have h0 : (0 : Fin (S.left.count + S.right.count) →₀ ℕ) = Finsupp.equivFunOnFinite.symm 0 := by
    ext i; simp
  rw [h0]
  change cf (PowerSeries.coeff m (fieldSer S η)) 0 = 0
  rw [fieldSer, taylorSeries, PowerSeries.coeff_mk, cf_ser]
  have hz : fastField S η 0 = fun _ => 0 := by simp [fastField]
  rw [hz]
  cases m with
  | zero => simp
  | succ m => simp [iteratedDeriv_const]

/-- One step of the graph contraction: every graph coefficient of the output
quotient is at most `1/32` of the corresponding coefficient of the right side.
Source: `08-mixed.tex:817–823`. -/
theorem fastGraph_coeff_le (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N ρ) {μ : MixedFastIndex S}
    (hA : mixedChartLeftCharge S μ < N) :
    ‖cf (graphSer S x) μ‖ ≤
      ((1 / 32 : ℝ≥0) : ℝ) * ‖cf (vcomp (fieldSer S x.2.2) (graphSer S x)) μ‖ := by
  rw [cf_graphSer, fastGraphCoeff_fix]
  by_cases hμ : μ = 0
  · simp [fastGraphStep, hμ]
  have hφ0 : fastGraphCoeff S x.1 x.2.2 0 = 0 := fastGraph_zero x
  rw [fastGraphStep, if_neg hμ, norm_div,
    mixedStateComposition_eq_cf S (fastField S x.2.2) hφ0 μ]
  have hdiv := fastGraph_divisor S h hx hA
  have hc : 64 * ((N : ℝ) + 1) < ‖x.1‖ := hx.1
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h32 : (32 : ℝ) ≤ ‖(mixedChartImbalance S μ : ℂ) + x.1‖ := by linarith
  have hpos : (0 : ℝ) < ‖(mixedChartImbalance S μ : ℂ) + x.1‖ := by linarith
  have hgs : graphSer S x = ser (fastGraphCoeff S x.1 x.2.2) := rfl
  rw [hgs]
  change ‖cf (vcomp (taylorSeries (fastField S x.2.2)) (ser (fastGraphCoeff S x.1 x.2.2))) μ‖ /
      _ ≤ ((1 / 32 : ℝ≥0) : ℝ) * ‖cf (vcomp (taylorSeries (fastField S x.2.2))
        (ser (fastGraphCoeff S x.1 x.2.2))) μ‖
  rw [div_le_iff₀ hpos]
  have hn := norm_nonneg (cf (vcomp (taylorSeries (fastField S x.2.2))
    (ser (fastGraphCoeff S x.1 x.2.2))) μ)
  push_cast
  nlinarith

/-- The output graph stays in a fixed small ball of the weighted norm on the
output charge quotient. Source: `08-mixed.tex:817–823`. -/
theorem fastGraph_snorm_le (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) {x : MixedChartParameter S} (hx : x ∈ fastBaseDomain S N ρ)
    {w q ε : ℝ≥0} (hq : (q : ℝ) = 2 * w / S.profileRadius) (hq1 : q < 1)
    (hε : ((2 / S.stateRadius).toNNReal : ℝ≥0∞) * ε ≤ 1 / 2)
    (hsmall : 2 * (S.field.bound.toNNReal : ℝ≥0∞) *
      (((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1) ≤ 32 * ε) :
    snorm (leftSet S N) w (graphSer S x) ≤ ε := by
  have hT : IsLowerSet (leftSet S N) := (chargeSets_isLowerSet S h N).1
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hx.2.2.2 hρ
  set B : ℝ≥0∞ := (S.field.bound.toNNReal : ℝ≥0∞) with hB
  set σ : ℝ≥0∞ := ((2 / S.stateRadius).toNNReal : ℝ≥0∞) with hσ
  set δ : ℝ≥0∞ := ((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1 with hδ
  apply snorm_le_of_degLE
  intro D
  induction D with
  | zero =>
      have hle := snorm_le_of_coeff_le (T := degLE (leftSet S N) 0) (w := w)
        (s := graphSer S x) (t := graphSer S x) (K := 0) (by
          intro μ hμ
          have hμ0 : μ = 0 := by
            funext i
            have hsum : additiveFastDegree μ = 0 := Nat.le_zero.mp hμ.2
            exact (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
          rw [hμ0, cf_graphSer, show fastGraphCoeff S x.1 x.2.2 0 = 0 from fastGraph_zero x]
          simp)
      simp only [ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at hle
      rw [hle]
      exact bot_le
  | succ D ih =>
      have hstep := snorm_le_of_coeff_le (T := degLE (leftSet S N) (D + 1)) (w := w)
        (s := graphSer S x) (t := vcomp (fieldSer S x.2.2) (graphSer S x)) (K := 1 / 32)
        (fun μ hμ => fastGraph_coeff_le S h hx hμ.1)
      have hcomp := snorm_vcomp_le_strict hT w (coeff_zero_fieldSer S x.2.2) (graphSer S x) D
      have hrow : ∀ m : ℕ, snorm (degLE (leftSet S N) (D + 1)) w
          (PowerSeries.coeff m (fieldSer S x.2.2)) ≤ B * σ ^ m * δ := fun m =>
        (snorm_mono_set (fun μ hμ => hμ.1) w _).trans (snorm_fieldSer_le S h hη _ w q hq hq1 m)
      have hsum : (∑' m : ℕ, snorm (degLE (leftSet S N) (D + 1)) w
          (PowerSeries.coeff m (fieldSer S x.2.2)) * snorm (degLE (leftSet S N) D) w
            (graphSer S x) ^ m) ≤ 2 * B * δ := by
        calc
          _ ≤ ∑' m : ℕ, B * δ * (σ * ε) ^ m := by
            refine ENNReal.tsum_le_tsum fun m => ?_
            calc
              _ ≤ B * σ ^ m * δ * (ε : ℝ≥0∞) ^ m := mul_le_mul' (hrow m) (pow_le_pow_left' ih m)
              _ = B * δ * (σ * ε) ^ m := by rw [mul_pow]; ring
          _ = B * δ * (1 - σ * ε)⁻¹ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
          _ ≤ B * δ * 2 := by
            gcongr
            have h2 : (1 : ℝ≥0∞) / 2 ≤ 1 - σ * ε := by
              rw [ENNReal.le_sub_iff_add_le_right (ne_of_lt (hε.trans_lt (by norm_num)))
                (hε.trans (by norm_num))]
              calc
                (1 : ℝ≥0∞) / 2 + σ * ε ≤ 1 / 2 + 1 / 2 := by gcongr
                _ = 1 := ENNReal.add_halves 1
            calc
              (1 - σ * ε)⁻¹ ≤ ((1 : ℝ≥0∞) / 2)⁻¹ := ENNReal.inv_le_inv.mpr h2
              _ = 2 := by simp
          _ = 2 * B * δ := by ring
      calc
        _ ≤ ((1 / 32 : ℝ≥0) : ℝ≥0∞) *
            snorm (degLE (leftSet S N) (D + 1)) w (vcomp (fieldSer S x.2.2) (graphSer S x)) :=
          hstep
        _ ≤ ((1 / 32 : ℝ≥0) : ℝ≥0∞) * (2 * B * δ) := by gcongr; exact hcomp.trans hsum
        _ ≤ ((1 / 32 : ℝ≥0) : ℝ≥0∞) * (32 * ε) := by gcongr
        _ = ε := by
          rw [← mul_assoc]
          have : ((1 / 32 : ℝ≥0) : ℝ≥0∞) * 32 = 1 := by
            rw [show (32 : ℝ≥0∞) = ((32 : ℝ≥0) : ℝ≥0∞) by norm_cast, ← ENNReal.coe_mul]
            norm_num
          rw [this, one_mul]

end Hilbert16.MixedLayers
