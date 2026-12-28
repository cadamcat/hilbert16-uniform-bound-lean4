import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartLeftCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartRightCharge
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientAnalytic
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedFiberComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.ChargeMonotone
import Hilbert16.MixedLayers.Pending.FastFiberStage
import Hilbert16.MixedLayers.Pending.ProductCongr
/-!
# Factorization of the restricted fibers
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Write `m = m' + 1` with `m' ≥ 1`. By definition `fastFiber S m =
fastFiberStage S (m' + 1) (m' + 1)` is the updated value (`Function.update_self`, the
`if m' = 0` branch is false), i.e. the product of `fastFiberOne` and
`fastReducedStep S m (fastFiberStage S m')`, which is `fastReducedFiber S m` (`m - 1 = m'`).
Also `fastFiber S 1 = fastFiberOne S` (`fastFiberStage S 1 1`, `if_pos rfl`). With `hA`,
`leftTrunc` is the identity at `μ`, and at every `ν ≤ μ` (`mixedChartCharge_mono`);
conclude with `mixedCoefficientProduct_congr`. -/
/-- Below the output cutoff each restricted fiber of order `m ≥ 2` is the
restricted linear fiber times the restricted reduced fiber. -/
theorem fastFiber_factorization (S : MixedSpec) (h : S.damped = true) {N m : ℕ} (hm : 2 ≤ m)
    (μ : MixedFastIndex S) (x : MixedChartParameter S) (hA : mixedChartLeftCharge S μ < N) :
    leftTrunc S N (fastFiber S m) μ x =
      mixedCoefficientProduct (fun ν => leftTrunc S N (fastFiber S 1) ν x)
        (fun ν => leftTrunc S N (fastReducedFiber S m) ν x) μ := by
  have hm0 : m ≠ 0 := by omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hk0 : k ≠ 0 := by omega
  have hfastOne : fastFiber S 1 = fastFiberOne S := by
    funext ν y
    simp [fastFiber, fastFiberStage]
  have hstage : fastFiber S (k + 1) = fun ν y =>
      mixedCoefficientProduct (fun κ => fastFiberOne S κ y)
        (fun κ => fastReducedFiber S (k + 1) κ y) ν := by
    funext ν y
    simp [fastFiber, fastFiberStage, fastReducedFiber, fastReducedStep, hk0]
  have hbelow : ∀ ν, ν ≤ μ → mixedChartLeftCharge S ν < N := by
    intro ν hν
    exact lt_of_le_of_lt (mixedChartCharge_mono S h hν).1 hA
  calc
    leftTrunc S N (fastFiber S (k + 1)) μ x =
        mixedCoefficientProduct (fun ν => fastFiberOne S ν x)
          (fun ν => fastReducedFiber S (k + 1) ν x) μ := by
      rw [leftTrunc, if_pos hA, hstage]
    _ = mixedCoefficientProduct (fun ν => leftTrunc S N (fastFiber S 1) ν x)
          (fun ν => leftTrunc S N (fastReducedFiber S (k + 1)) ν x) μ := by
      apply mixedCoefficientProduct_congr
      · intro ν hν
        simp [leftTrunc, hfastOne, hbelow ν hν]
      · intro ν hν
        simp [leftTrunc, hbelow ν hν]

end Hilbert16.MixedLayers
