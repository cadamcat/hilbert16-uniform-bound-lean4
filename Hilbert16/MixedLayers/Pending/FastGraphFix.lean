import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.AdditiveResidual.AdditiveFastDegree
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartField
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedStateComposition
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartDefs
import Hilbert16.MixedLayers.Pending.CompositionCongrStrict
import Hilbert16.MixedLayers.Pending.FastTriangularFix
/-!
# The output graph solves its triangular equation
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/- Proof sketch. Unfold `fastGraphCoeff` and apply `triangularFix_eq` with
`rank = additiveFastDegree`. Locality of `fastGraphStep S c η` at `μ`: for `μ = 0` both
sides are `0`; otherwise use `mixedStateComposition_congr_strict` with
`F = fastField S η` (its row `0` is the zero function: `fastField`, `if_pos rfl`, and
`iteratedDeriv` of the zero function is `0`, `iteratedDeriv_const`/`iteratedDeriv_zero`), and
note that `ν ≤ μ`, `ν ≠ μ` imply `additiveFastDegree ν < additiveFastDegree μ`
(`Finset.sum_lt_sum`). -/
/-- The output graph coefficients are a fixed point of the graph step. -/
theorem fastGraphCoeff_fix (S : MixedSpec) (c : ℂ) (η : ComplexSpace S.ordinaryDimension)
    (μ : MixedFastIndex S) :
    fastGraphCoeff S c η μ = fastGraphStep S c η (fastGraphCoeff S c η) μ := by
  change triangularFix additiveFastDegree (fastGraphStep S c η) 0 μ =
    fastGraphStep S c η (triangularFix additiveFastDegree (fastGraphStep S c η) 0) μ
  apply triangularFix_eq
  intro f f' μ hloc
  by_cases hzero : μ = 0
  · simp [fastGraphStep, hzero]
  · rw [show (fastGraphStep S c η f μ) =
        mixedStateComposition S (fastField S η) f μ /
          ((mixedChartImbalance S μ : ℂ) + c) by
        simp [fastGraphStep, hzero]]
    rw [show (fastGraphStep S c η f' μ) =
        mixedStateComposition S (fastField S η) f' μ /
          ((mixedChartImbalance S μ : ℂ) + c) by
        simp [fastGraphStep, hzero]]
    congr 1
    apply mixedStateComposition_congr_strict (S := S) (F := fastField S η)
    · intro j
      simp [fastField]
    · intro ν hνμ hνne
      apply hloc
      unfold additiveFastDegree
      apply Finset.sum_lt_sum
      · intro i _
        exact hνμ i
      · have hcoord : ∃ i, ν i < μ i := by
          by_contra hn
          apply hνne
          funext i
          apply le_antisymm (hνμ i)
          exact le_of_not_gt (by
            intro hlt
            exact hn ⟨i, hlt⟩)
        obtain ⟨i, hi⟩ := hcoord
        exact ⟨i, Finset.mem_univ i, hi⟩

end Hilbert16.MixedLayers
