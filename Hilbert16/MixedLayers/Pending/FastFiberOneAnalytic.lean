import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.FastInputGraphAnalytic
import Hilbert16.MixedLayers.Pending.FastSeedAnalytic
import Hilbert16.MixedLayers.Pending.FastUnitConstants
import Hilbert16.MixedLayers.Pending.InverseDerivAnalytic
import Hilbert16.MixedLayers.Pending.OperationAnalytic
import Hilbert16.MixedLayers.Pending.ProductAnalytic
import Hilbert16.MixedLayers.Pending.ProductCongrStrict
/-!
# Analytic dependence of the normalized linear fiber
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. `fastFiberOne S μ x = ∑ seed_{μ-ν} * recip_ν`; by
`mixedCoefficientProduct_congr` (pointwise) replace `recip ν` by `0` unless `ν ≤ μ`, and note
`recip ν = 0` unless `imb ν = 0`. For balanced `ν ≤ μ`: `A ν ≤ A μ < N` and `B ν = A ν < N`;
then every `κ ≤ ν` is in the joint ring and `fastLinearDefect S x κ` is analytic
(`analyticOnNhd_mixedCoefficientProduct`, `fastInputGraph_analytic`, `fastLinearSeed_analytic`),
and `recip ν = mixedCoefficientAnalytic (·⁻¹) (fastLinearDefect S x) ν` is analytic by
`analyticOnNhd_mixedCoefficientAnalytic` with `analyticOnNhd_iteratedDeriv_inv`
(`fastLinearDefect S x 0 = 1 ≠ 0`, `fastLinearDefect_zero`). The seed is analytic by
`fastLinearSeed_analytic`; conclude with `analyticOnNhd_mixedCoefficientProduct`. -/

private theorem fastLinearDefect_analytic (S : MixedSpec) (h : S.damped = true)
    (R : FastChartRoom S) {N : ℕ} (μ : MixedFastIndex S)
    (hA : mixedChartLeftCharge S μ < N) (hB : mixedChartRightCharge S μ < N) :
    AnalyticOnNhd ℂ (fun x => fastLinearDefect S x μ)
      (fastBaseDomain S N (4 * R.parameterRadius)) := by
  unfold fastLinearDefect
  apply analyticOnNhd_mixedCoefficientProduct
  · intro ν hν
    have hmono := mixedChartCharge_mono S h hν
    exact fastInputGraph_analytic S h R ν
      (lt_of_le_of_lt hmono.1 hA) (lt_of_le_of_lt hmono.2 hB)
  · intro ν hν
    have hmono := mixedChartCharge_mono S h hν
    apply fastLinearSeed_analytic S h
    · nlinarith [R.parameter_positive, R.parameter_inside]
    · exact lt_of_le_of_lt hmono.1 hA

private theorem fastBalancedReciprocal_analytic (S : MixedSpec) (h : S.damped = true)
    (R : FastChartRoom S) {N : ℕ} (μ : MixedFastIndex S)
    (hA : mixedChartLeftCharge S μ < N) :
    AnalyticOnNhd ℂ (fun x => fastBalancedReciprocal S x μ)
      (fastBaseDomain S N (4 * R.parameterRadius)) := by
  by_cases hbal : mixedChartImbalance S μ = 0
  · have hright : mixedChartRightCharge S μ = mixedChartLeftCharge S μ := by
      have h' := hbal
      unfold mixedChartImbalance at h'
      exact sub_eq_zero.mp h'
    have hB : mixedChartRightCharge S μ < N := by rw [hright]; exact hA
    have hzero_le : (0 : MixedFastIndex S) ≤ μ := fun i => Nat.zero_le _
    have hdefzero_analytic := fastLinearDefect_analytic S h R 0
      (by
        have hmono := mixedChartCharge_mono S h hzero_le
        exact lt_of_le_of_lt hmono.1 hA)
      (by
        have hmono := mixedChartCharge_mono S h hzero_le
        exact lt_of_le_of_lt hmono.2 hB)
    have hdefzero : ∀ x ∈ fastBaseDomain S N (4 * R.parameterRadius),
        fastLinearDefect S x 0 ≠ 0 := by
      intro x hx
      rw [fastLinearDefect_zero]
      exact one_ne_zero
    have hrec : AnalyticOnNhd ℂ
        (fun x => mixedCoefficientAnalytic (fun z : ℂ => z⁻¹)
          (fun ν => fastLinearDefect S x ν) μ)
        (fastBaseDomain S N (4 * R.parameterRadius)) := by
      apply analyticOnNhd_mixedCoefficientAnalytic
      · intro ν hν
        have hmono := mixedChartCharge_mono S h hν
        exact fastLinearDefect_analytic S h R ν
          (lt_of_le_of_lt hmono.1 hA) (lt_of_le_of_lt hmono.2 hB)
      · intro j
        exact analyticOnNhd_iteratedDeriv_inv hdefzero_analytic hdefzero j
    simpa [fastBalancedReciprocal, hbal] using hrec
  · have hzero : AnalyticOnNhd ℂ (fun _ : MixedChartParameter S => (0 : ℂ))
        (fastBaseDomain S N (4 * R.parameterRadius)) := analyticOnNhd_const
    simpa [fastBalancedReciprocal, hbal] using hzero

/-- Below the output cutoff the normalized linear fiber is analytic on the room. -/
theorem fastFiberOne_analytic (S : MixedSpec) (h : S.damped = true) (R : FastChartRoom S)
    {N : ℕ} (μ : MixedFastIndex S) (hA : mixedChartLeftCharge S μ < N) :
    AnalyticOnNhd ℂ (fastFiberOne S μ) (fastBaseDomain S N (4 * R.parameterRadius)) := by
  unfold fastFiberOne
  apply analyticOnNhd_mixedCoefficientProduct
  · intro ν hν
    have hmono := mixedChartCharge_mono S h hν
    exact fastLinearSeed_analytic S h
      (by nlinarith [R.parameter_positive, R.parameter_inside])
      ν (lt_of_le_of_lt hmono.1 hA)
  · intro ν hν
    have hmono := mixedChartCharge_mono S h hν
    exact fastBalancedReciprocal_analytic S h R ν (lt_of_le_of_lt hmono.1 hA)

end Hilbert16.MixedLayers
