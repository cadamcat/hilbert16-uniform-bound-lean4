import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalOperatorDefs
import Hilbert16.MixedLayers.FastFormalRecurrenceDefs
import Hilbert16.MixedLayers.FastHomologicalDefs
import Hilbert16.MixedLayers.FastSeries
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Source: `08-mixed.tex:836–850,1084–1092`.

First prove locally that every positive state coefficient of a positive-depth iterate vanishes at h=0, since its multiplier contains h. For μ=0 the omission condition gives0, matching the off-balance primitive. For μ!=0, total fast degree is positive, so the requested depth is at least2 and the previous iterate has positive depth. In the state-constant RHS its differentiated input coefficients (state degree1) are all0; the coefficient product therefore vanishes. The surviving value is -fastTaylor(mu,1)/Delta(mu) off balance and0 on balance, exactly the defined formal H0; positive state degrees are0 on both sides. Add local sublemmas in this file as needed.
Constants: leading H0 is identified with the ACTUAL candidate; no h-dependent state radius or differentiability assumption. -/
private theorem mixedCoefficientProduct_zero_right_local {n : ℕ}
    (a : (Fin n → ℕ) → ℂ) (μ : Fin n → ℕ) :
    mixedCoefficientProduct a (fun _ => 0) μ = 0 := by
  simp [mixedCoefficientProduct, finiteFastPolynomial]

private theorem inverseSlopeInputIter_pos_state_zero_local (S : MixedSpec)
    (eta : ComplexSpace S.ordinaryDimension) (k : ℕ) (μ : MixedFastIndex S)
    (m : ℕ) (hm : m ≠ 0) :
    inverseSlopeInputIter S k 0 eta (μ, m) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [inverseSlopeInputIter, inverseSlopeInputStep, stateHomologicalMultiplier, hm]

private theorem fastInputRhs_state_zero_local (S : MixedSpec)
    (eta : ComplexSpace S.ordinaryDimension)
    (u : MixedFastIndex S → ℕ → ℂ)
    (hu : ∀ μ m, m ≠ 0 → u μ m = 0) (μ : MixedFastIndex S) :
    fastInputRhs S eta u μ 0 = -fastTaylor S eta μ 1 := by
  have hb :
      (fun ν : Fin (S.left.count + S.right.count + 1) → ℕ =>
        ((jointLast S ν : ℂ) + 1) *
          u (jointFront S ν) (jointLast S ν + 1)) = fun _ => 0 := by
    funext ν
    have hm : jointLast S ν + 1 ≠ 0 := Nat.succ_ne_zero _
    rw [hu _ _ hm]
    simp
  simp [fastInputRhs, hb, mixedCoefficientProduct_zero_right_local]

private theorem inverseSlopeInputIter_succ_at_zero_local (S : MixedSpec)
    (eta : ComplexSpace S.ordinaryDimension) (k : ℕ)
    (μ : MixedFastIndex S) (m : ℕ) :
    inverseSlopeInputIter S (k + 1) 0 eta (μ, m) =
      if m = 0 then
        if μ = 0 ∨ mixedChartImbalance S μ = 0 then 0
        else -fastTaylor S eta μ 1 / (mixedChartImbalance S μ : ℂ)
      else 0 := by
  by_cases hm : m = 0
  · subst m
    by_cases hμ : μ = 0
    · simp [inverseSlopeInputIter, inverseSlopeInputStep, hμ]
    · by_cases hbal : mixedChartImbalance S μ = 0
      · simp [inverseSlopeInputIter, inverseSlopeInputStep, hμ, hbal]
      · have hrhs := fastInputRhs_state_zero_local S eta
          (fun κ j => inverseSlopeInputIter S k 0 eta (κ, j))
          (by
            intro κ j hj
            exact inverseSlopeInputIter_pos_state_zero_local S eta k κ j hj) μ
        simp [inverseSlopeInputIter, inverseSlopeInputStep, hμ, hbal, hrhs]
  · simp [inverseSlopeInputIter, inverseSlopeInputStep, stateHomologicalMultiplier, hm]

private theorem mixedChartImbalance_zero_local (S : MixedSpec) :
    mixedChartImbalance S (0 : MixedFastIndex S) = 0 := by
  simp [mixedChartImbalance, mixedChartLeftCharge, mixedChartRightCharge,
    mixedLeftCost, mixedRightCost]

private theorem fastFormalInputCoefficient_initial_coeff_local (S : MixedSpec)
    (eta : ComplexSpace S.ordinaryDimension) (μ : MixedFastIndex S) (m : ℕ) :
    cf (PowerSeries.coeff m
      (fastFormalInputCoefficient S (fieldSer S eta) 0)) μ =
      if m = 0 then
        if μ = 0 ∨ mixedChartImbalance S μ = 0 then 0
        else -fastTaylor S eta μ 1 / (mixedChartImbalance S μ : ℂ)
      else 0 := by
  have hfield :
      cf (PowerSeries.coeff 1 (fieldSer S eta)) μ = fastTaylor S eta μ 1 := by
    simp [fieldSer, taylorSeries, PowerSeries.coeff_mk, cf_ser, fastTaylor]
  have hformal :
      cf (PowerSeries.coeff 0
        (fastFormalInputCoefficient S (fieldSer S eta) 0)) μ =
        -(if mixedChartImbalance S μ = 0 then 0 else
          cf (PowerSeries.coeff 1 (fieldSer S eta)) μ / (imbW S μ)) := by
    rw [show cf (PowerSeries.coeff 0
        (fastFormalInputCoefficient S (fieldSer S eta) 0)) μ =
        cf (-fastOffPrimitive S (PowerSeries.coeff 1 (fieldSer S eta))) μ by
          simp [fastFormalInputCoefficient]]
    rw [show cf (-fastOffPrimitive S (PowerSeries.coeff 1 (fieldSer S eta))) μ =
        -cf (fastOffPrimitive S (PowerSeries.coeff 1 (fieldSer S eta))) μ by simp [cf]]
    simp [fastOffPrimitive, cf_ser, imbW]
  by_cases hm : m = 0
  · subst m
    by_cases hμ : μ = 0
    · subst μ
      rw [hformal]
      simp [mixedChartImbalance_zero_local]
    · by_cases hbal : mixedChartImbalance S μ = 0
      · rw [hformal]
        simp [hμ, hbal]
      · rw [hformal]
        simp [hμ, hbal, hfield, imbW, neg_div]
  · simp [fastFormalInputCoefficient, PowerSeries.coeff_C, hm, cf]

theorem inverseSlopeInputCoefficient_initial (S : MixedSpec)
    (eta : ComplexSpace S.ordinaryDimension) (μ : MixedFastIndex S) (m : ℕ) :
    inverseSlopeInputCoefficient S 0 eta μ m =
      cf (PowerSeries.coeff m (fastFormalInputCoefficient S (fieldSer S eta) 0)) μ := by
  unfold inverseSlopeInputCoefficient
  rw [inverseSlopeInputIter_succ_at_zero_local]
  exact (fastFormalInputCoefficient_initial_coeff_local S eta μ m).symm

end Hilbert16.MixedLayers
