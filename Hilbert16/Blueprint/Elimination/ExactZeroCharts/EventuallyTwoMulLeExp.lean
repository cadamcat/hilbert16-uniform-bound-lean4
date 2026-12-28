import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `eventually_two_mul_le_exp`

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

theorem eventually_two_mul_le_exp : ∀ᶠ x in atTop, 2 * x ≤ Real.exp x := by
  filter_upwards [eventually_ge_atTop 0] with X hX
  have h1 : (0 : ℝ) ≤ X / 2 + 1 := by linarith
  have h2 : (X / 2 + 1) ^ 2 ≤ (Real.exp (X / 2)) ^ 2 :=
    pow_le_pow_left₀ h1 (Real.add_one_le_exp (X / 2)) _
  have h3 : (Real.exp (X / 2)) ^ 2 = Real.exp X := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have h4 : 2 * X ≤ (X / 2 + 1) ^ 2 := by nlinarith [sq_nonneg (X / 2 - 1)]
  rw [h3] at h2
  exact h4.trans h2
