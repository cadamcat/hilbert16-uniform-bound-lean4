import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.EventuallyRatioGtHalf
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `diverges_of_ratio_one'`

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

theorem diverges_of_ratio_one' {s t : ℕ → ℝ} (hs : ∀ q, 0 < s q)
    (hdiv : Tendsto s atTop atTop)
    (hr : Tendsto (fun q => t q / s q) atTop (𝓝 1)) :
    Tendsto t atTop atTop := by
  have hgt := eventually_ratio_gt_half hs hr
  have hdiv2 : Tendsto (fun q => s q / 2) atTop atTop :=
    Tendsto.atTop_div_const (show (0 : ℝ) < 2 by norm_num) hdiv
  exact tendsto_atTop_mono' atTop (hgt.mono fun q hq => le_of_lt hq) hdiv2
