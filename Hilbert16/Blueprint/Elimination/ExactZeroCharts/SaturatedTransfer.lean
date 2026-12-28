import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.HeightSeparatedTransfer
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.LogDiffOfRatioOne
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.RatioAddPerturbationZero
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.RatioInvTendstoOne
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.SameHeightTransfer
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `saturated_transfer`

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

theorem saturated_transfer {m k : ℕ} {F : FlagSignature m k}
    (S T : FlagSequence F)
    (hratio : ∀ i, Tendsto (fun q => T.scale q i / S.scale q i) atTop (𝓝 1))
    (h : Saturated S) : Saturated T := by
  refine ⟨heightSeparated_transfer S T hratio h.1, ?_⟩
  intro i j hi hj hsameT
  have hratioInv : ∀ i, Tendsto (fun q => S.scale q i / T.scale q i) atTop (𝓝 1) :=
    fun i => ratio_inv_tendsto_one (fun q => T.positive q i) (fun q => S.positive q i) (hratio i)
  have hsameS : SameHeight S i j := sameHeight_transfer T S hratioInv hsameT
  obtain ⟨hlt, hlim⟩ := h.2 i j hi hj hsameS
  refine ⟨hlt, ?_⟩
  have hdivL : Tendsto (fun q => Real.log (S.scale q i)) atTop atTop :=
    Real.tendsto_log_atTop.comp (S.diverges i)
  have hdj : Tendsto (fun q => Real.log (T.scale q j) - Real.log (S.scale q j)) atTop (𝓝 0) :=
    logDiff_of_ratio_one' (fun q => S.positive q j) (fun q => T.positive q j) (hratio j)
  have hdi : Tendsto (fun q => Real.log (T.scale q i) - Real.log (S.scale q i)) atTop (𝓝 0) :=
    logDiff_of_ratio_one' (fun q => S.positive q i) (fun q => T.positive q i) (hratio i)
  have e : (fun q => Real.log (T.scale q j) / Real.log (T.scale q i)) =
      fun q => ((Real.log (S.scale q j) + (Real.log (T.scale q j) - Real.log (S.scale q j))) /
        (Real.log (S.scale q i) + (Real.log (T.scale q i) - Real.log (S.scale q i)))) := by
    funext q; congr 1 <;> ring
  rw [e]
  exact ratio_add_perturbation_zero hdivL hlim hdj hdi
