import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartArray
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartParameter
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedCoefficientProduct
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
/-!
# Stages of the fiber recursion
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Induction on `m`. For `m = 0`, `k = 0` and both sides are
`fastFiberStage S 0 0`. For `m + 1`: if `k = m + 1` it is `fastFiber` by definition; if
`k ≤ m`, `Function.update_of_ne` gives `fastFiberStage S m k`, which is `fastFiber S k` by
the induction hypothesis. -/
/-- Every stage of the fiber recursion retains all fibers of order at most the stage. -/
theorem fastFiberStage_eq (S : MixedSpec) {m k : ℕ} (hk : k ≤ m) :
    fastFiberStage S m k = fastFiber S k := by
  induction m with
  | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst k
      rfl
  | succ m ih =>
      by_cases h : k = m + 1
      · subst k
        simp [fastFiber, fastFiberStage]
      · have hkm : k ≤ m := Nat.le_of_lt_succ (lt_of_le_of_ne hk h)
        simp [fastFiber, fastFiberStage, h, ih hkm]

end Hilbert16.MixedLayers
