import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFastChartDomain
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.FastInputCoeffAnalytic
import Hilbert16.MixedLayers.Pending.FastInputFix
import Hilbert16.MixedLayers.Pending.FieldTaylorAnalytic
import Hilbert16.MixedLayers.Pending.OperationAnalytic
import Hilbert16.MixedLayers.Pending.ProductAnalytic
/-!
# Analytic dependence of the input constant
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem fastInputLog_zero_eq (S : MixedSpec) (μ : MixedFastIndex S)
    (x : MixedChartParameter S) :
    fastInputLog S μ (x, 0) = fastInputCoeff S x.1 x.2.2 μ 0 := by
  unfold fastInputLog
  rw [tsum_eq_single (0 : ℕ)]
  · simp
  · intro m hm
    have hmpos : 0 < m := Nat.pos_of_ne_zero hm
    rw [zero_pow (Nat.ne_of_gt hmpos), mul_zero]

private theorem fastInputCoeff_zero_local (S : MixedSpec) (c : ℂ)
    (η : ComplexSpace S.ordinaryDimension) (m : ℕ) :
    fastInputCoeff S c η 0 m = 0 := by
  rw [fastInputCoeff_fix]
  simp [fastInputStep]

/- Proof sketch. Fix `x₀` in the domain. The divisor `x ↦ imb + x.1 - x.2.1` is analytic and
nonzero at `x₀` (pole-free condition with `l = 1`, `1 ≤ M`), so it suffices that the
numerator is analytic on the open room `fastBaseDomain S N ρ ⊇` domain
(`mixedFastChartDomain_subset_base`; then `AnalyticAt.div`). The first factors
`x ↦ mixedChartField S x.2.2 ν 0` are analytic (`mixedChartField_taylor_analytic` with
`j = 0`, `iteratedDeriv_zero`). The second factors are `mixedCoefficientAnalytic exp` of
`κ ↦ fastInputLog S κ (x, 0) = fastInputCoeff S x.1 x.2.2 κ 0` (`tsum_eq_single 0`), analytic
for nonzero `κ ≤ ν ≤ μ` (`B κ < N`, `fastInputCoeff_analytic`). The coefficient at `κ = 0`
vanishes, so every derivative of `exp` in the finite operation is evaluated at zero and is a
constant function of the parameters. Apply `analyticOnNhd_mixedCoefficientAnalytic` and
`analyticOnNhd_mixedCoefficientProduct` to the numerator. -/
/-- Below the input cutoff the input constant is analytic on the pole-free domain. -/
theorem fastConstant_analytic (S : MixedSpec) (h : S.damped = true) {N M : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) (hM : 1 ≤ M) (μ : MixedFastIndex S)
    (hB : mixedChartRightCharge S μ < N) :
    AnalyticOnNhd ℂ (fastConstant S μ) (mixedFastChartDomain S N M ρ) := by
  let U := fastBaseDomain S N ρ
  have hfield : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ
      (fun x : MixedChartParameter S => mixedChartField S x.2.2 ν 0) U := by
    intro ν _ x hx
    have hxη : ‖x.2.2 - complexify S.parameterCenter‖ < S.parameterRadius :=
      lt_of_lt_of_le hx.2.2.2 hρ
    have hη : AnalyticAt ℂ (fun η => mixedChartField S η ν 0) x.2.2 := by
      simpa only [iteratedDeriv_zero] using
        (mixedChartField_taylor_analytic S h ν 0) x.2.2 hxη
    have hproj₂ : AnalyticAt ℂ
        (fun y : ℂ × ComplexSpace S.ordinaryDimension => y.2) x.2 := analyticAt_snd
    have hη₂ := hη.comp hproj₂
    have hproj₁ : AnalyticAt ℂ (fun y : MixedChartParameter S => y.2) x := analyticAt_snd
    simpa only [Function.comp_def] using hη₂.comp hproj₁

  have hunit : ∀ ν, ν ≤ μ → AnalyticOnNhd ℂ
      (fun x : MixedChartParameter S => mixedInputUnit (fastInputLog S) x 0 ν) U := by
    intro ν hν
    have hcoeff : ∀ κ, κ ≤ ν → AnalyticOnNhd ℂ
        (fun x : MixedChartParameter S => fastInputLog S κ (x, 0)) U := by
      intro κ hκ
      by_cases hκ0 : κ = 0
      · subst κ
        have hzero : (fun x : MixedChartParameter S => fastInputLog S 0 (x, 0)) =
            fun _ => (0 : ℂ) := by
          funext x
          rw [fastInputLog_zero_eq]
          exact fastInputCoeff_zero_local S x.1 x.2.2 0
        rw [hzero]
        exact analyticOnNhd_const
      · have hκB : mixedChartRightCharge S κ < N := by
          exact lt_of_le_of_lt (mixedChartCharge_mono S h (le_trans hκ hν)).2 hB
        simpa only [fastInputLog_zero_eq] using
          (fastInputCoeff_analytic S h hρ κ 0 hκB)
    have hexp : ∀ j, AnalyticOnNhd ℂ
        (fun x : MixedChartParameter S =>
          iteratedDeriv j Complex.exp (fastInputLog S 0 (x, 0))) U := by
      intro j
      have hzero : (fun x : MixedChartParameter S => fastInputLog S 0 (x, 0)) =
          fun _ => (0 : ℂ) := by
        funext x
        rw [fastInputLog_zero_eq]
        exact fastInputCoeff_zero_local S x.1 x.2.2 0
      have hconst :
          (fun x : MixedChartParameter S =>
            iteratedDeriv j Complex.exp (fastInputLog S 0 (x, 0))) =
          fun _ => iteratedDeriv j Complex.exp 0 := by
        funext x
        rw [congrFun hzero x]
      rw [hconst]
      exact analyticOnNhd_const
    have hanalytic :=
      analyticOnNhd_mixedCoefficientAnalytic Complex.exp hcoeff hexp
    simpa [mixedInputUnit] using hanalytic

  have hprod : AnalyticOnNhd ℂ
      (fun x : MixedChartParameter S =>
        mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
          (fun ν => mixedInputUnit (fastInputLog S) x 0 ν) μ) U := by
    exact analyticOnNhd_mixedCoefficientProduct
      hfield
      hunit

  have hnumerator : AnalyticOnNhd ℂ
      (fun x : MixedChartParameter S =>
        -mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
          (fun ν => mixedInputUnit (fastInputLog S) x 0 ν) μ)
      (mixedFastChartDomain S N M ρ) := by
    have hnumU : AnalyticOnNhd ℂ
        (fun x : MixedChartParameter S =>
          -mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
            (fun ν => mixedInputUnit (fastInputLog S) x 0 ν) μ) U := hprod.neg
    exact hnumU.mono (mixedFastChartDomain_subset_base S N M ρ)

  have hdenominator : AnalyticOnNhd ℂ
      (fun x : MixedChartParameter S =>
        (mixedChartImbalance S μ : ℂ) + x.1 - x.2.1)
      (mixedFastChartDomain S N M ρ) := by
    intro x hx
    have hβ : AnalyticAt ℂ (fun y : MixedChartParameter S => y.2.1) x :=
      analyticAt_fst.comp analyticAt_snd
    have hconst : AnalyticAt ℂ
        (fun _ : MixedChartParameter S => (mixedChartImbalance S μ : ℂ)) x := analyticAt_const
    convert hconst.add (analyticAt_fst.sub hβ) using 1
    ext y
    simp only [Pi.add_apply, Pi.sub_apply]
    ring

  have hdenominator_ne : ∀ x ∈ mixedFastChartDomain S N M ρ,
      (mixedChartImbalance S μ : ℂ) + x.1 - x.2.1 ≠ 0 := by
    intro x hx
    have hpole := hx.2.2.2.2.1 μ 1 (by norm_num) (by simpa using hM)
    convert hpole using 1; ring

  change AnalyticOnNhd ℂ (fun x : MixedChartParameter S =>
    -mixedCoefficientProduct (fun ν => mixedChartField S x.2.2 ν 0)
      (fun ν => mixedInputUnit (fastInputLog S) x 0 ν) μ /
        ((mixedChartImbalance S μ : ℂ) + x.1 - x.2.1))
    (mixedFastChartDomain S N M ρ)
  exact hnumerator.div hdenominator hdenominator_ne

end Hilbert16.MixedLayers
