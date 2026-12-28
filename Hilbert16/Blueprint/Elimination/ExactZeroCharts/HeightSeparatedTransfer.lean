import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.BignessTransferAux
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.SameHeightTransfer
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `heightSeparated_transfer`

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

theorem heightSeparated_transfer {m k : ℕ} {F : FlagSignature m k}
    (S T : FlagSequence F)
    (hratio : ∀ i, Tendsto (fun q => T.scale q i / S.scale q i) atTop (𝓝 1))
    (h : HeightSeparated S) : HeightSeparated T := by
  intro i j hij
  rcases h i j hij with hsame | hbig
  · exact Or.inl (sameHeight_transfer S T hratio hsame)
  · refine Or.inr (fun M => ?_)
    exact bigness_transfer_aux (fun q => S.positive q i) (fun q => S.positive q j)
      (S.diverges j) (hbig M.succ.succ) (hratio i) (hratio j)
