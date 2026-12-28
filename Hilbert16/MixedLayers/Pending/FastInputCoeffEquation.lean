import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.FastInputDivisor
import Hilbert16.MixedLayers.Pending.FastInputFix
import Hilbert16.MixedLayers.Pending.ProductCongrStrict
/-!
# Coefficient form of the input equation
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Rewrite the coefficient by `fastInputCoeff_fix` and unfold
`fastInputStep`, `fastBeta`. Cases:
* `μ = 0`: the coefficient is `0`; `fastBeta S 0 x = 0`; and `fastInputRhs` at `μ = 0` is `0`:
  `fastTaylor S η 0 j = 0` (row `0` of `fastField` is the zero function), and every term of
  the product at `jointIndex S 0 m` has a first factor with zero front (if `ν ≤ jointIndex 0 m`
  then the front of the complement is `0`), so `mixedCoefficientProduct_congr` with the zero
  array, or unfold `coeff_mul`, gives `0`.
* `μ ≠ 0`, `m = 0`, `imb = 0`: left side `0`, right side `-rhs + rhs = 0`.
* `μ ≠ 0`, `m = 0`, `imb ≠ 0`: `imb * (rhs / imb) = rhs`, `fastBeta = 0`.
* `m ≥ 1`: the divisor is nonzero by `fastInput_divisor` (`‖x.1‖ > 0`); `mul_div_cancel₀`. -/
private theorem fastInputRhs_zero_index (S : MixedSpec)
    (η : ComplexSpace S.ordinaryDimension) (h : MixedFastIndex S → ℕ → ℂ) (m : ℕ) :
    fastInputRhs S η h 0 m = 0 := by
  have hTaylor (j : ℕ) : fastTaylor S η 0 j = 0 := by
    simp [fastTaylor, fastField]
  unfold fastInputRhs
  rw [hTaylor]
  have hprod :
      mixedCoefficientProduct
          (fun ν => fastTaylor S η (jointFront S ν) (jointLast S ν))
          (fun ν => ((jointLast S ν : ℂ) + 1) * h (jointFront S ν) (jointLast S ν + 1))
          (jointIndex S 0 m) = 0 := by
    calc
      _ = mixedCoefficientProduct
          (fun ν => fastTaylor S η (jointFront S ν) (jointLast S ν)) (fun _ => 0)
          (jointIndex S 0 m) := by
        apply mixedCoefficientProduct_congr_right
        intro ν hν hne
        have hfront : jointFront S (jointIndex S 0 m - ν) = 0 := by
          ext i
          have hνi : ν (Fin.castAdd 1 i) = 0 := by
            have hi := hν (Fin.castAdd 1 i)
            have hi' : ν (Fin.castAdd 1 i) ≤ 0 := by
              simpa [jointIndex, Fin.append_left] using hi
            exact Nat.eq_zero_of_le_zero hi'
          simp [jointFront, jointIndex, Fin.append_left, hνi]
        rw [hfront] at hne
        exact (hne (hTaylor _)).elim
      _ = 0 := by
        simp [mixedCoefficientProduct, finiteFastPolynomial]
  rw [hprod]
  simp

/-- Below the input cutoff the input coefficients solve
`(imb - m c) h_{μ,m} = δ_{m,0} β_μ + rhs_{μ,m}`. -/
theorem fastInputCoeff_equation (S : MixedSpec) (h : S.damped = true) {N : ℕ} {ρ : ℝ}
    (μ : MixedFastIndex S) (x : MixedChartParameter S) (hx : x ∈ fastBaseDomain S N ρ)
    (hB : mixedChartRightCharge S μ < N) (m : ℕ) :
    ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1) * fastInputCoeff S x.1 x.2.2 μ m =
      (if m = 0 then fastBeta S μ x else 0) +
        fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ m := by
  by_cases hμ : μ = 0
  · subst μ
    have hcoeff : fastInputCoeff S x.1 x.2.2 0 m = 0 := by
      rw [fastInputCoeff_fix]
      simp [fastInputStep]
    have hrhs : fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) 0 m = 0 := by
      exact fastInputRhs_zero_index S x.2.2 _ m
    simp [hcoeff, hrhs, fastBeta]
  · by_cases hm : m = 0
    · subst m
      by_cases himb : mixedChartImbalance S μ = 0
      · have hcoeff : fastInputCoeff S x.1 x.2.2 μ 0 = 0 := by
          rw [fastInputCoeff_fix]
          simp [fastInputStep, hμ, himb]
        have hbeta : fastBeta S μ x =
            -fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ 0 := by
          simp [fastBeta, hμ, himb]
        rw [hcoeff, hbeta]
        simp
      · have hdiv : (mixedChartImbalance S μ : ℂ) ≠ 0 := by
          exact_mod_cast himb
        have hcoeff : fastInputCoeff S x.1 x.2.2 μ 0 =
            fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ 0 /
              (mixedChartImbalance S μ : ℂ) := by
          rw [fastInputCoeff_fix]
          simp [fastInputStep, hμ, himb]
        have hbeta : fastBeta S μ x = 0 := by
          simp [fastBeta, hμ, himb]
        calc
          ((mixedChartImbalance S μ : ℂ) - ((0 : ℕ) : ℂ) * x.1) *
              fastInputCoeff S x.1 x.2.2 μ 0 =
              (mixedChartImbalance S μ : ℂ) *
                (fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ 0 /
                  (mixedChartImbalance S μ : ℂ)) := by
                  rw [hcoeff]
                  simp
          _ = fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ 0 :=
            mul_div_cancel₀ _ hdiv
          _ = (if 0 = 0 then fastBeta S μ x else 0) +
                fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ 0 := by
            simp [hbeta]
    · have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      have hnorm : (m : ℝ) * ‖x.1‖ / 2 ≤
          ‖(mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1‖ :=
        fastInput_divisor S h hx hB hmpos
      have hxnorm : 0 < ‖x.1‖ := by
        exact lt_trans (by positivity : 0 < 64 * ((N : ℝ) + 1)) hx.1
      have hmulpos : 0 < (m : ℝ) * ‖x.1‖ / 2 := by
        exact div_pos (mul_pos (by exact_mod_cast hmpos) hxnorm) (by norm_num)
      have hdiv : (mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1 ≠ 0 := by
        apply (norm_pos_iff).mp
        exact lt_of_lt_of_le hmulpos hnorm
      have hcoeff : fastInputCoeff S x.1 x.2.2 μ m =
          fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ m /
            ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1) := by
        rw [fastInputCoeff_fix]
        simp [fastInputStep, hμ, hm]
      calc
        ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1) *
            fastInputCoeff S x.1 x.2.2 μ m =
            ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1) *
              (fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ m /
                ((mixedChartImbalance S μ : ℂ) - (m : ℂ) * x.1)) := by
                rw [hcoeff]
        _ = fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ m :=
          mul_div_cancel₀ _ hdiv
        _ = (if m = 0 then fastBeta S μ x else 0) +
              fastInputRhs S x.2.2 (fastInputCoeff S x.1 x.2.2) μ m := by
          simp [hm]

end Hilbert16.MixedLayers
