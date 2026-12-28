import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.FastInputCoeffAnalytic
import Hilbert16.MixedLayers.Pending.FieldTaylorAnalytic
import Hilbert16.MixedLayers.Pending.ProductAnalytic
/-!
# Analytic dependence of the balanced detuning
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. If `μ = 0` or `imb μ ≠ 0`, `fastBeta S μ = 0`. Otherwise `B μ = A μ < N`
(`imb = B - A = 0`) and `fastBeta S μ x = -fastInputRhs S x.2.2 (fastInputCoeff …) μ 0`: as in
`fastInputCoeff_analytic`, the Taylor factors are analytic and the product only reads input
coefficients at fronts `ν ≤ μ` (`mixedCoefficientProduct_congr_right`/`_congr`), which have
`B ν < N` (`mixedChartCharge_mono`) and are analytic by `fastInputCoeff_analytic`;
`analyticOnNhd_mixedCoefficientProduct`. -/
/-- Below the output cutoff the balanced detuning is analytic on the room. -/
theorem fastBeta_analytic (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (hρ : ρ ≤ S.parameterRadius) (μ : MixedFastIndex S) (hA : mixedChartLeftCharge S μ < N) :
    AnalyticOnNhd ℂ (fastBeta S μ) (fastBaseDomain S N ρ) := by
  let U := fastBaseDomain S N ρ
  have hproj : AnalyticOnNhd ℂ (fun x : MixedChartParameter S => x.2.2) U := by
    have houter : AnalyticOnNhd ℂ (fun x : MixedChartParameter S => x.2) U :=
      analyticOnNhd_snd
    have hinner : AnalyticOnNhd ℂ (fun y : ℂ × ComplexSpace S.ordinaryDimension => y.2)
        Set.univ := analyticOnNhd_snd
    exact hinner.comp houter (Set.mapsTo_univ _ _)
  have hprojMap : Set.MapsTo (fun x : MixedChartParameter S => x.2.2) U
      {η | ‖η - complexify S.parameterCenter‖ < S.parameterRadius} := by
    intro x hx
    exact lt_of_lt_of_le hx.2.2.2 hρ
  have htaylor (κ : MixedFastIndex S) (j : ℕ) :
      AnalyticOnNhd ℂ (fun x : MixedChartParameter S => fastTaylor S x.2.2 κ j) U := by
    by_cases hκ : κ = 0
    · subst κ
      simpa [fastTaylor, fastField, iteratedDeriv_const_zero] using
        (analyticOnNhd_const : AnalyticOnNhd ℂ (fun _ : MixedChartParameter S => (0 : ℂ)) U)
    · have hderiv : AnalyticOnNhd ℂ
          (fun x : MixedChartParameter S =>
            iteratedDeriv j (mixedChartField S x.2.2 κ) 0) U := by
        exact (mixedChartField_taylor_analytic S h κ j).comp hproj hprojMap
      simpa [fastTaylor, fastField, hκ] using hderiv.div_const
  by_cases hguard : μ ≠ 0 ∧ mixedChartImbalance S μ = 0
  · rcases hguard with ⟨hμ, hbal⟩
    have hBA : mixedChartRightCharge S μ = mixedChartLeftCharge S μ := by
      have hbal' := hbal
      dsimp [mixedChartImbalance] at hbal'
      exact sub_eq_zero.mp hbal'
    have hBμ : mixedChartRightCharge S μ < N := by
      rw [hBA]
      exact hA
    have hprod : AnalyticOnNhd ℂ
        (fun x : MixedChartParameter S =>
          mixedCoefficientProduct
            (fun ν => fastTaylor S x.2.2 (jointFront S ν) (jointLast S ν))
            (fun ν => ((jointLast S ν : ℂ) + 1) *
              fastInputCoeff S x.1 x.2.2 (jointFront S ν) (jointLast S ν + 1))
            (jointIndex S μ 0)) U := by
      apply analyticOnNhd_mixedCoefficientProduct
      · intro ν hν
        exact htaylor (jointFront S ν) (jointLast S ν)
      · intro ν hν
        have hfront : jointFront S ν ≤ μ := by
          intro i
          simpa [jointFront, jointIndex] using hν (Fin.castAdd 1 i)
        have hlastIdx : Fin.natAdd (S.left.count + S.right.count) (Fin.last 0) =
            Fin.last (S.left.count + S.right.count) := by
          apply Fin.ext
          rfl
        have hlast_le : jointLast S ν ≤ 0 := by
          simpa [jointLast, jointIndex, ← hlastIdx, Fin.append_right] using
            hν (Fin.last (S.left.count + S.right.count))
        have hlast : jointLast S ν = 0 := Nat.eq_zero_of_le_zero hlast_le
        have hBfront : mixedChartRightCharge S (jointFront S ν) < N := by
          have hcharges := mixedChartCharge_mono S h hfront
          exact lt_of_le_of_lt hcharges.2 hBμ
        have hcoeff : AnalyticOnNhd ℂ
            (fun x : MixedChartParameter S =>
              fastInputCoeff S x.1 x.2.2 (jointFront S ν) (jointLast S ν + 1)) U := by
          simpa [hlast] using
            (fastInputCoeff_analytic S h hρ (jointFront S ν) (jointLast S ν + 1) hBfront)
        simpa [hlast] using
          (analyticOnNhd_const : AnalyticOnNhd ℂ
            (fun _ : MixedChartParameter S => ((jointLast S ν : ℂ) + 1)) U).mul hcoeff
    have hrhs : AnalyticOnNhd ℂ
        (fun x : MixedChartParameter S =>
          fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ 0) U := by
      have hfirst : AnalyticOnNhd ℂ
          (fun x : MixedChartParameter S =>
            -(((0 : ℂ) + 1) * fastTaylor S x.2.2 μ (0 + 1))) U := by
        exact (analyticOnNhd_const.mul (htaylor μ 1)).neg
      have hRhsEq :
          (fun x : MixedChartParameter S =>
            fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ 0) =
          (fun x : MixedChartParameter S =>
            -(((0 : ℂ) + 1) * fastTaylor S x.2.2 μ (0 + 1))) -
            (fun x : MixedChartParameter S =>
              mixedCoefficientProduct
                (fun ν => fastTaylor S x.2.2 (jointFront S ν) (jointLast S ν))
                (fun ν => ((jointLast S ν : ℂ) + 1) *
                  fastInputCoeff S x.1 x.2.2 (jointFront S ν) (jointLast S ν + 1))
                (jointIndex S μ 0)) := by
        funext x
        simp [fastInputRhs, Pi.sub_apply]
      rw [hRhsEq]
      exact hfirst.sub hprod
    have hbeta : AnalyticOnNhd ℂ
        (fun x : MixedChartParameter S => fastBeta S μ x) U := by
      have hBetaEq :
          (fun x : MixedChartParameter S => fastBeta S μ x) =
            -(fun x : MixedChartParameter S =>
              fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ 0) := by
        funext x
        simp [fastBeta, hμ, hbal, Pi.neg_apply]
      rw [hBetaEq]
      exact hrhs.neg
    simpa [U] using hbeta
  · have hbeta : fastBeta S μ = fun _ => (0 : ℂ) := by
      funext x
      simp [fastBeta, hguard]
    rw [hbeta]
    exact analyticOnNhd_const

end Hilbert16.MixedLayers
