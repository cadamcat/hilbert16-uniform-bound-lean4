import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleMargin
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRoomData2
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastAnalyticNorm
import Hilbert16.MixedLayers.FastChartBasics
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastInputEquation
import Hilbert16.MixedLayers.FastInputNorm
import Hilbert16.MixedLayers.FastLinearEquation
import Hilbert16.MixedLayers.FastMeroBase
import Hilbert16.MixedLayers.FastMeroLinear
import Hilbert16.MixedLayers.FastNormDefs
import Hilbert16.MixedLayers.FastRoomAssembly
import Hilbert16.MixedLayers.FastRoomConstants
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.ChargeSetsLower
import Hilbert16.MixedLayers.Pending.FastGraphSeries
import Hilbert16.MixedLayers.Pending.FieldRowNorm
import Hilbert16.MixedLayers.Pending.FieldRowVanish
import Hilbert16.MixedLayers.Pending.ProductSeries
import Hilbert16.MixedLayers.Pending.RoomConstants
import Hilbert16.MixedLayers.Pending.SnormLeCoeff
import Hilbert16.MixedLayers.Pending.SnormMul
/-!
# The input constant in the weighted norm

The input constant divides the product of the field at zero state and the
input unit at zero state by `Δ + c - β`, which is at least the pole margin.
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped ENNReal NNReal

variable {S : MixedSpec}

/-- The state Taylor series of the field coefficients equals that of the
reduced field: the fast-constant row vanishes. -/
theorem coeff_taylorSeries_mixedChartField (h : S.damped = true)
    {η : ComplexSpace S.ordinaryDimension}
    (hη : ‖η - complexify S.parameterCenter‖ < S.parameterRadius) (j : ℕ) :
    PowerSeries.coeff j (taylorSeries (mixedChartField S η)) =
      PowerSeries.coeff j (fieldSer S η) :=
  ser_ext fun κ => by
    rw [fieldSer, cf_coeff_taylorSeries, cf_coeff_taylorSeries]
    by_cases hκ : κ = 0
    · subst hκ
      have hz : fastField S η 0 = fun _ => 0 := by simp [fastField]
      rw [hz, mixedChartField_zero_row S h hη j]
      cases j with
      | zero => simp
      | succ j => simp
    · simp [fastField, hκ]

/-- The input constant on the input quotient. Source: `08-mixed.tex:857–864,1000–1010`. -/
theorem snorm_fastConstant_le (h : S.damped = true) (R : FastChartRoom S) {N M : ℕ} (hM : 1 ≤ M)
    {x : MixedChartParameter S} (hx : x ∈ mixedFastChartDomain S N M (4 * R.parameterRadius))
    {δ : ℝ} (hδ : 0 < δ) (hmargin : mixedChartPoleMargin S M x δ)
    {w q : ℝ≥0} (hq : (q : ℝ) = 2 * w / S.profileRadius) (hqQ : q ≤ roomQ (mixedRoomData S)) :
    snorm (rightSet S N) w (ser (fun μ => rightTrunc S N (fastConstant S) μ x)) ≤
      ((32 * roomGraphTarget (mixedRoomData S) * δ⁻¹.toNNReal : ℝ≥0) : ℝ≥0∞) := by
  have hxb := mixedFastChartDomain_subset_base S N M _ hx
  have hρ := R.four_parameter_le
  have hη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
    lt_of_lt_of_le hxb.2.2.2 hρ
  have hR := (chargeSets_isLowerSet S h N).2
  have hq1 : q < 1 := hqQ.trans_lt (roomQ_lt_one S)
  have hb := mero_base h hρ hxb hq hqQ
  have hc := room_constants S hqQ
  set g0 : FastSeries (S.left.count + S.right.count) := ser fun ν => mixedChartField S x.2.2 ν 0
  set Ψ0 : FastSeries (S.left.count + S.right.count) := ser (mixedInputUnit (fastInputLog S) x 0)
  -- the coefficientwise division
  have hdiv : snorm (rightSet S N) w (ser (fun μ => rightTrunc S N (fastConstant S) μ x)) ≤
      (δ⁻¹.toNNReal : ℝ≥0∞) * snorm (rightSet S N) w (g0 * Ψ0) := by
    apply snorm_le_of_coeff_le
    intro μ hμ
    rw [cf_ser, rightTrunc_of_lt hμ, Real.coe_toNNReal _ (inv_nonneg.mpr hδ.le)]
    unfold fastConstant
    rw [norm_div, norm_neg, mixedCoefficientProduct_eq_cf, div_eq_inv_mul]
    have hm := hmargin μ 1 one_ne_zero (by simp; exact hM)
    push_cast at hm
    rw [one_mul, ← add_sub_assoc] at hm
    gcongr
  -- the field at zero state
  have hg0 : snorm (rightSet S N) w g0 ≤
      (S.field.bound.toNNReal : ℝ≥0∞) *
        (((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1) := by
    have he : g0 = PowerSeries.coeff 0 (fieldSer S x.2.2) := by
      rw [← coeff_taylorSeries_mixedChartField h hη 0]
      exact ser_ext fun κ => by rw [cf_ser, cf_coeff_taylorSeries]; simp
    rw [he]
    simpa using snorm_fieldSer_le S h hη (rightSet S N) w q hq hq1 0
  -- the input unit at zero state
  have hΨ0 : snorm (rightSet S N) w Ψ0 ≤ 2 := by
    have ha : mixedInputUnit (fastInputLog S) x 0 =
        mixedCoefficientAnalytic Complex.exp (fun ν => fastInputCoeff S x.1 x.2.2 ν 0) := by
      funext μ
      unfold mixedInputUnit
      simp only [fastInputLog_at_zero]
    have hser : ser (fun ν => fastInputCoeff S x.1 x.2.2 ν 0) =
        PowerSeries.coeff 0 (inputSer S x) :=
      ser_ext fun κ => by rw [cf_ser, cf_inputSer]
    have hεH1 : (roomInputTarget (mixedRoomData S) : ℝ≥0∞) ≤ 1 / 2 := by
      simpa using natCast_mul_roomInputTarget_le S (c := 1) (by norm_num)
    have hsmall : snorm (rightSet S N) w (ser (fun ν => fastInputCoeff S x.1 x.2.2 ν 0)) ≤
        1 / 2 := by
      rw [hser]
      exact hb.2.2.2.1.trans hεH1
    have he := snorm_analytic_exp_sub_le hR w (fastInputCoeff_zero x.1 x.2.2 0) hsmall
    simp only [Ψ0, ha]
    refine one_add_mul_roomInputTarget_le_two S (c := 2) (by norm_num)
      ((snorm_le_one_add _ w _).trans ?_)
    gcongr
    refine he.trans ?_
    rw [hser]
    push_cast
    gcongr
    exact hb.2.2.2.1
  refine hdiv.trans ?_
  calc (δ⁻¹.toNNReal : ℝ≥0∞) * snorm (rightSet S N) w (g0 * Ψ0) ≤
        (δ⁻¹.toNNReal : ℝ≥0∞) * (((16 * roomGraphTarget (mixedRoomData S) : ℝ≥0) : ℝ≥0∞) * 2) := by
        gcongr
        refine (snorm_mul_le hR w _ _).trans (mul_le_mul' (hg0.trans ?_) hΨ0)
        have h1 := hc.1
        rw [mul_assoc] at h1
        push_cast
        calc _ = (2 : ℝ≥0∞)⁻¹ * (2 * ((S.field.bound.toNNReal : ℝ≥0∞) *
              (((1 - (q : ℝ≥0∞))⁻¹) ^ (S.left.count + S.right.count) - 1))) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
          _ ≤ (2 : ℝ≥0∞)⁻¹ * (32 * roomGraphTarget (mixedRoomData S)) := by gcongr
          _ = 16 * roomGraphTarget (mixedRoomData S) := by
              rw [← mul_assoc]
              congr 1
              rw [show (32 : ℝ≥0∞) = 2 * 16 by norm_num, ← mul_assoc,
                ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = _ := by push_cast; ring

end Hilbert16.MixedLayers
