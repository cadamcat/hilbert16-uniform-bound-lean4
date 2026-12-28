import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.AdditiveResidual.FiniteFastPolynomial
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedInputUnit
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateTaylorPolynomial
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.FastUnitConstants
/-!
# The constant coefficient of the linear fiber
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

private theorem finiteFastPolynomial_zero {n : ℕ}
    (a : (Fin n → ℕ) → ℂ) :
    Hilbert16.Blueprint.Elimination.finiteFastPolynomial 0 a = MvPolynomial.C (a 0) := by
  have hidx : Finsupp.equivFunOnFinite.symm (fun _ : Fin n => 0) = 0 := by
    ext i
    simp
  simp [Hilbert16.Blueprint.Elimination.finiteFastPolynomial, hidx]
  rfl

private theorem mixedCoefficientProduct_zero {n : ℕ}
    (a b : (Fin n → ℕ) → ℂ) :
    mixedCoefficientProduct a b (0 : Fin n → ℕ) = a 0 * b 0 := by
  have hdegree : additiveFastDegree (0 : Fin n → ℕ) = 0 := by
    simp [additiveFastDegree]
  have hidx : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
    ext i
    simp
  unfold mixedCoefficientProduct
  rw [hdegree]
  rw [finiteFastPolynomial_zero, finiteFastPolynomial_zero]
  simp [hidx]

private theorem mixedCoefficientAnalytic_zero {n : ℕ}
    (f : ℂ → ℂ) (a : (Fin n → ℕ) → ℂ) :
    mixedCoefficientAnalytic f a (0 : Fin n → ℕ) = f (a 0) := by
  unfold mixedCoefficientAnalytic
  have hidx : Finsupp.equivFunOnFinite.symm (0 : Fin n → ℕ) = 0 := by
    ext i
    simp
  rw [hidx]
  simp [additiveFastDegree]

private theorem mixedStateComposition_zero (S : MixedSpec)
    (F : MixedFastIndex S → ℂ → ℂ) (φ : MixedFastIndex S → ℂ) :
    mixedStateComposition S F φ 0 = F 0 0 := by
  have hdegree : additiveFastDegree (0 : MixedFastIndex S) = 0 := by
    simp [additiveFastDegree]
  have hTaylor : mixedStateTaylorPolynomial S F 0 = MvPolynomial.C (F 0 0) := by
    unfold mixedStateTaylorPolynomial
    rw [finiteFastPolynomial_zero]
    simp
    rfl
  unfold mixedStateComposition
  simp only [hdegree, hTaylor]
  have hidx : Finsupp.equivFunOnFinite.symm
      (0 : Fin (S.left.count + S.right.count + 1) → ℕ) = 0 := by
    ext i
    simp
  have hidxFast : Finsupp.equivFunOnFinite.symm
      (0 : MixedFastIndex S) = 0 := by
    ext i
    simp
  simp
  intro h
  exact (h hidxFast.symm).elim

private theorem fastInputCoeff_zero (S : MixedSpec) (c : ℂ)
    (η : ComplexSpace S.ordinaryDimension) (m : ℕ) :
    fastInputCoeff S c η (0 : MixedFastIndex S) m = 0 := by
  simp [fastInputCoeff, triangularFix, fastInputStep, additiveFastDegree]

private theorem fastInputLog_zero (S : MixedSpec) (x : MixedChartParameter S)
    (v : ℂ) : fastInputLog S 0 (x, v) = 0 := by
  unfold fastInputLog
  simp [fastInputCoeff_zero]

private theorem mixedInputUnit_zero (S : MixedSpec) (x : MixedChartParameter S)
    (v : ℂ) : mixedInputUnit (fastInputLog S) x v (0 : MixedFastIndex S) = 1 := by
  rw [mixedInputUnit, mixedCoefficientAnalytic_zero, fastInputLog_zero]
  simp

private theorem mixedChartImbalance_zero (S : MixedSpec) :
    mixedChartImbalance S (0 : MixedFastIndex S) = 0 := by
  simp [mixedChartImbalance, mixedChartLeftCharge, mixedChartRightCharge,
    mixedLeftCost, mixedRightCost]

private theorem fastLinearSeed_zero (S : MixedSpec) (x : MixedChartParameter S) :
    fastLinearSeed S x (0 : MixedFastIndex S) = 1 := by
  simp [fastLinearSeed, mixedCoefficientAnalytic_zero, fastLinearLog,
    mixedChartImbalance_zero]

private theorem fastInputGraph_zero (S : MixedSpec) (x : MixedChartParameter S) :
    fastInputGraph S x (0 : MixedFastIndex S) = 1 := by
  unfold fastInputGraph
  rw [mixedStateComposition_zero, mixedInputUnit_zero]

private theorem fastLinearDefect_zero_local (S : MixedSpec) (x : MixedChartParameter S) :
    fastLinearDefect S x (0 : MixedFastIndex S) = 1 := by
  rw [fastLinearDefect, mixedCoefficientProduct_zero, fastInputGraph_zero,
    fastLinearSeed_zero]
  simp

/- Proof sketch. At index `0` every operation reduces to constant terms (see
`fastLinearDefect_zero`): `fastLinearSeed S x 0 = exp 0 = 1` (`fastLinearLog S x 0 = 0` since
`imb 0 = 0`), and `fastBalancedReciprocal S x 0 = (fastLinearDefect S x 0)⁻¹ = 1`
(`imb 0 = 0`, `mixedCoefficientAnalytic` at `0` is `f (a 0)`, `fastLinearDefect_zero`). So the
product at `0` is `1 * 1`. -/
/-- The constant coefficient of the normalized linear fiber is one. -/
theorem fastFiberOne_zero (S : MixedSpec) (x : MixedChartParameter S) :
    fastFiberOne S 0 x = 1 := by
  rw [fastFiberOne, mixedCoefficientProduct_zero]
  simp [fastBalancedReciprocal, mixedChartImbalance_zero,
    mixedCoefficientAnalytic_zero, fastLinearDefect_zero_local, fastLinearSeed_zero]

end Hilbert16.MixedLayers
