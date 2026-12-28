import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.RatioInvTendstoOne
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `tracked_hierarchy_tendsto_zero`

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

theorem tracked_hierarchy_tendsto_zero {a b c d : ℕ → ℝ} (hb : ∀ q, 0 < b q)
    (hc : ∀ q, 0 < c q) (hd : ∀ q, 0 < d q)
    (hab : Tendsto (fun q => a q / b q) atTop (𝓝 1))
    (hbc : Tendsto (fun q => b q / c q) atTop (𝓝 0))
    (hdc : Tendsto (fun q => d q / c q) atTop (𝓝 1)) :
    Tendsto (fun q => a q / d q) atTop (𝓝 0) := by
  have s1 : Tendsto (fun q => a q / c q) atTop (𝓝 0) := by
    have e : (fun q => a q / c q) = fun q => (a q / b q) * (b q / c q) := by
      funext q
      have h1 : b q ≠ 0 := ne_of_gt (hb q)
      have h2 : c q ≠ 0 := ne_of_gt (hc q)
      field_simp
    rw [e]
    simpa using hab.mul hbc
  have s2 : Tendsto (fun q => c q / d q) atTop (𝓝 1) := ratio_inv_tendsto_one hd hc hdc
  have e : (fun q => a q / d q) = fun q => (a q / c q) * (c q / d q) := by
    funext q
    have h1 : c q ≠ 0 := ne_of_gt (hc q)
    have h2 : d q ≠ 0 := ne_of_gt (hd q)
    field_simp
  rw [e]
  simpa using s1.mul s2
