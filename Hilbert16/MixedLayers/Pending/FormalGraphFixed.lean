import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.FastChartSeries
import Hilbert16.MixedLayers.FastFormalRecurrenceDefs
import Hilbert16.MixedLayers.FastSeries
import Hilbert16.MixedLayers.Pending.FastTriangularFix
import Hilbert16.MixedLayers.Pending.PowerSeriesPrefixPower
noncomputable section

namespace Hilbert16.MixedLayers

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

private theorem fastFormalGraphStep_local_proved (S : MixedSpec)
    (g : StateSeries (S.left.count + S.right.count))
    (u v : ℕ → FastSeries (S.left.count + S.right.count)) (q : ℕ)
    (h : ∀ j, j < q → u j = v j) :
    fastFormalGraphStep S g u q = fastFormalGraphStep S g v q := by
  cases q with
  | zero =>
      simp [fastFormalGraphStep]
  | succ q =>
      have hpref : ∀ j, j ≤ q → u j = v j := by
        intro j hj
        exact h j (by omega)
      have hcomp : fastFormalGraphComposition S g u q =
          fastFormalGraphComposition S g v q := by
        unfold fastFormalGraphComposition
        apply Finset.sum_congr rfl
        intro m hm
        rw [coeff_powerSeries_pow_eq_of_prefix u v q hpref m]
      have hdiag : u q = v q := h q (by omega)
      change fastFormalGraphComposition S g u q - wderiv (imbW S) (u q) =
        fastFormalGraphComposition S g v q - wderiv (imbW S) (v q)
      rw [hcomp, hdiag]

/-- Source: `08-mixed.tex:836–870,1084–1110`.

Apply `triangularFix_eq` with the natural-degree rank. Step locality at degree zero is
immediate. At degree `q + 1`, the finite composition uses only coefficients through `q`;
the prefix-power coefficient lemma gives equality of those terms, and the derivative term
uses the equal coefficient at `q`. Unfold only `fastFormalGraphCoefficient`.
Constants: exact triangular recurrence; no budget-dependent definition. -/
theorem fastFormalGraph_fixed (S : MixedSpec)
    (g : StateSeries (S.left.count + S.right.count)) (q : ℕ) :
    fastFormalGraphCoefficient S g q =
      fastFormalGraphStep S g (fastFormalGraphCoefficient S g) q := by
  change triangularFix (fun q : ℕ => q) (fastFormalGraphStep S g) 0 q =
    fastFormalGraphStep S g
      (triangularFix (fun q : ℕ => q) (fastFormalGraphStep S g) 0) q
  apply triangularFix_eq
  intro f f' q hloc
  exact fastFormalGraphStep_local_proved S g f f' q hloc

end Hilbert16.MixedLayers
