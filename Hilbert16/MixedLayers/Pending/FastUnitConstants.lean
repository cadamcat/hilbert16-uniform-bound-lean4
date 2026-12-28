import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartStateArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedLeftCost
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedRightCost
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.OneRateLayers.Pending.FiniteFastCoeff
/-!
# Constant coefficients of the linear fiber construction
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. All operations at the index `0` reduce to constant terms
(`additiveFastDegree 0 = 0`, `finiteFastPolynomial_coeff` at `0`, and the constant
coefficient of an `eval₂Hom`/product/power is the evaluation at constant terms).
* `fastInputCoeff S c η 0 m = 0` (the step's guard `p.1 = 0`; `triangularFix` at rank `0`
  is one step), so `fastInputLog S 0 (x, v) = 0` for all `v` (`tsum_zero`).
* `fastGraph S 0 x = 0` likewise, so the composition `fastInputGraph S x 0` is the `(0, 0)`
  Taylor coefficient of `v ↦ mixedInputUnit (fastInputLog S) x v 0 =
  mixedCoefficientAnalytic exp (…) 0 = exp (fastInputLog S 0 (x, v)) = exp 0 = 1`, i.e. `1`.
* `fastLinearLog S x 0 = 0` (`imb 0 = 0`), so `fastLinearSeed S x 0 = exp 0 = 1`.
Hence `fastLinearDefect S x 0 = 1 * 1`. -/

private theorem finiteFastPolynomial_constantCoeff {n : ℕ} (N : ℕ)
    (c : (Fin n → ℕ) → ℂ) :
    MvPolynomial.constantCoeff (finiteFastPolynomial N c) = c 0 := by
  rw [MvPolynomial.constantCoeff_eq, Hilbert16.OneRateLayers.finiteFastPolynomial_coeff]
  simp
  congr 1

private theorem coefficientProduct_zero {n : ℕ} (a b : (Fin n → ℕ) → ℂ) :
    mixedCoefficientProduct a b (0 : Fin n → ℕ) = a 0 * b 0 := by
  have hidx : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
    ext i
    simp
  rw [mixedCoefficientProduct, hidx, ← MvPolynomial.constantCoeff_eq]
  simp [additiveFastDegree, finiteFastPolynomial_constantCoeff]

private theorem coefficientAnalytic_zero {n : ℕ} (f : ℂ → ℂ) (a : (Fin n → ℕ) → ℂ) :
    mixedCoefficientAnalytic f a (0 : Fin n → ℕ) = f (a 0) := by
  have hidx : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
    ext i
    simp
  rw [mixedCoefficientAnalytic, hidx, ← MvPolynomial.constantCoeff_eq]
  simp [additiveFastDegree]

private theorem stateComposition_zero (S : MixedSpec)
    (F : MixedFastIndex S → ℂ → ℂ) (φ : MixedFastIndex S → ℂ) (hφ : φ 0 = 0) :
    mixedStateComposition S F φ 0 = F 0 0 := by
  classical
  have hdegree : additiveFastDegree (0 : MixedFastIndex S) = 0 := by
    simp [additiveFastDegree]
  have hidx : Finsupp.equivFunOnFinite.symm (0 : MixedFastIndex S) = 0 := by
    ext i
    simp
  rw [mixedStateComposition, hdegree, hidx, ← MvPolynomial.constantCoeff_eq]
  rw [MvPolynomial.map_eval₂Hom]
  have hsubs : (fun i : Fin (S.left.count + S.right.count + 1) =>
      MvPolynomial.constantCoeff
        (if h : i.val < S.left.count + S.right.count then
          MvPolynomial.X ⟨i.val, h⟩ else finiteFastPolynomial 0 φ)) = 0 := by
    funext i
    by_cases hi : i.val < S.left.count + S.right.count
    · simp [hi]
    · simp [hi, finiteFastPolynomial_constantCoeff, hφ]
  rw [hsubs]
  simp [mixedStateTaylorPolynomial, finiteFastPolynomial_constantCoeff]
  have hzero : (fun i : Fin (S.left.count + S.right.count) => (0 : ℕ)) =
      (0 : MixedFastIndex S) := by
    funext i
    rfl
  rw [hzero]

private theorem fastInputCoeff_zero_here (S : MixedSpec) (c : ℂ)
    (η : ComplexSpace S.ordinaryDimension) (m : ℕ) :
    fastInputCoeff S c η 0 m = 0 := by
  simp [fastInputCoeff, triangularFix, Function.iterate_succ_apply', fastInputStep]

private theorem fastInputLog_at_zero_here (S : MixedSpec)
    (μ : MixedFastIndex S) (x : MixedChartParameter S) :
    fastInputLog S μ (x, 0) = fastInputCoeff S x.1 x.2.2 μ 0 := by
  unfold fastInputLog
  rw [tsum_eq_single 0]
  · simp
  · intro m hm
    simp [zero_pow hm]

private theorem fastInputGraph_zero_here (S : MixedSpec)
    (x : MixedChartParameter S) : fastInputGraph S x 0 = 1 := by
  unfold fastInputGraph
  have hφ : fastGraphCoeff S x.1 x.2.2 0 = 0 := by
    simp [fastGraphCoeff, triangularFix, Function.iterate_succ_apply', fastGraphStep]
  change mixedStateComposition S (fun κ v => mixedInputUnit (fastInputLog S) x v κ)
    (fastGraphCoeff S x.1 x.2.2) 0 = 1
  rw [stateComposition_zero S _ _ hφ]
  rw [mixedInputUnit, coefficientAnalytic_zero, fastInputLog_at_zero_here]
  simp [fastInputCoeff_zero_here]

private theorem fastLinearLog_zero_here (S : MixedSpec)
    (x : MixedChartParameter S) : fastLinearLog S x 0 = 0 := by
  simp [fastLinearLog, mixedChartImbalance, mixedChartRightCharge, mixedChartLeftCharge,
    mixedRightCost, mixedLeftCost]

private theorem fastLinearSeed_zero_here (S : MixedSpec)
    (x : MixedChartParameter S) : fastLinearSeed S x 0 = 1 := by
  rw [fastLinearSeed, coefficientAnalytic_zero, fastLinearLog_zero_here]
  simp

/-- The constant coefficient of `Ψ(φ) t₁⁰` is one. -/
theorem fastLinearDefect_zero (S : MixedSpec) (x : MixedChartParameter S) :
    fastLinearDefect S x 0 = 1 := by
  rw [fastLinearDefect, coefficientProduct_zero, fastInputGraph_zero_here,
    fastLinearSeed_zero_here]
  norm_num

end Hilbert16.MixedLayers
