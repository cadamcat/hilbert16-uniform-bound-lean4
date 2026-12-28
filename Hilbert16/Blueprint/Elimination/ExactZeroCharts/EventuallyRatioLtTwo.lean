import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `eventually_ratio_lt_two`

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

theorem eventually_ratio_lt_two {a b : ℕ → ℝ} (hb : ∀ q, 0 < b q)
    (h : Tendsto (fun q => a q / b q) atTop (𝓝 1)) :
    ∀ᶠ q in atTop, a q < 2 * b q := by
  filter_upwards [h.eventually (Iio_mem_nhds one_lt_two)] with q hq
  have hq' : a q / b q < 2 := hq
  rwa [div_lt_iff₀ (hb q)] at hq'
