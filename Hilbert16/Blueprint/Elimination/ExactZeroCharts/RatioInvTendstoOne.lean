import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `ratio_inv_tendsto_one`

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

theorem ratio_inv_tendsto_one {a b : ℕ → ℝ} (_ha : ∀ q, 0 < a q) (_hb : ∀ q, 0 < b q)
    (h : Tendsto (fun q => a q / b q) atTop (𝓝 1)) :
    Tendsto (fun q => b q / a q) atTop (𝓝 1) := by
  have e : (fun q => b q / a q) = fun q => (a q / b q)⁻¹ := by
    funext q; rw [inv_div]
  rw [e, show (1 : ℝ) = 1⁻¹ by simp]
  exact (continuousAt_inv₀ one_ne_zero).tendsto.comp h
