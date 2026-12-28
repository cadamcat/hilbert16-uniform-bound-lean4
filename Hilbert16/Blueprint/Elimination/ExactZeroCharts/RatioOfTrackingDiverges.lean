import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `ratio_of_tracking_diverges'`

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

theorem ratio_of_tracking_diverges' {a b : ℕ → ℝ} (hb : ∀ q, 0 < b q)
    (hdiv : Tendsto b atTop atTop)
    (htrack : Tendsto (fun q => dist (a q) (b q)) atTop (𝓝 0)) :
    Tendsto (fun q => a q / b q) atTop (𝓝 1) := by
  have habs : Tendsto (fun q => |a q - b q|) atTop (𝓝 0) := by
    simpa [Real.dist_eq] using htrack
  have hnum : Tendsto (fun q => a q - b q) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr habs
  have hlo : ∀ᶠ q in atTop, (-1 : ℝ) ≤ a q - b q :=
    (hnum.eventually (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))).mono fun q hq => le_of_lt hq
  have hhi : ∀ᶠ q in atTop, a q - b q ≤ (1 : ℝ) :=
    (hnum.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mono fun q hq => le_of_lt hq
  have hrel : Tendsto (fun q => (a q - b q) / b q) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero hlo hhi hdiv
  have e : (fun q => a q / b q) = fun q => 1 + (a q - b q) / b q := by
    funext q
    have hbq : b q ≠ 0 := ne_of_gt (hb q)
    field_simp; ring
  rw [e]
  simpa using tendsto_const_nhds.add hrel
