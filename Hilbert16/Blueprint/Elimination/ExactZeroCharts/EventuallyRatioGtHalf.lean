import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `eventually_ratio_gt_half`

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

theorem eventually_ratio_gt_half {a b : ℕ → ℝ} (hb : ∀ q, 0 < b q)
    (h : Tendsto (fun q => a q / b q) atTop (𝓝 1)) :
    ∀ᶠ q in atTop, b q / 2 < a q := by
  filter_upwards [h.eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))] with q hq
  have hq' : (1 : ℝ) / 2 < a q / b q := hq
  rw [lt_div_iff₀ (hb q)] at hq'
  linarith
