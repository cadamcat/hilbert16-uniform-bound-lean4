import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `logDiff_of_ratio_one'`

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

theorem logDiff_of_ratio_one' {s t : ℕ → ℝ} (hs : ∀ q, 0 < s q)
    (ht : ∀ q, 0 < t q)
    (h : Tendsto (fun q => t q / s q) atTop (𝓝 1)) :
    Tendsto (fun q => Real.log (t q) - Real.log (s q)) atTop (𝓝 0) := by
  have e : (fun q => Real.log (t q) - Real.log (s q)) =
      fun q => Real.log (t q / s q) := by
    funext q; rw [Real.log_div (ne_of_gt (ht q)) (ne_of_gt (hs q))]
  rw [e, show (0 : ℝ) = Real.log 1 by simp]
  exact (Real.continuousAt_log one_ne_zero).tendsto.comp h
