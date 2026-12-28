import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.EventuallyTwoMulLeExp
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `exp_iterate_double_le'`

One declaration of `Hilbert16.Blueprint.Elimination.ExactZeroCharts`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

theorem exp_iterate_double_le' (N : ℕ) :
    ∀ᶠ t in atTop, (Real.exp^[N]) (2 * t) ≤ Real.exp ((Real.exp^[N]) t) := by
  induction N with
  | zero =>
    filter_upwards [eventually_two_mul_le_exp] with t ht
    simpa using ht
  | succ n ih =>
    filter_upwards [ih] with t ht
    simp only [Function.iterate_succ_apply']
    exact Real.exp_monotone ht
