import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.SameHeightTransferAux
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `sameHeight_transfer`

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

theorem sameHeight_transfer {m k : ℕ} {F : FlagSignature m k}
    (S T : FlagSequence F)
    (hratio : ∀ i, Tendsto (fun q => T.scale q i / S.scale q i) atTop (𝓝 1))
    {i j : Fin m} (h : SameHeight S i j) : SameHeight T i j := by
  obtain ⟨⟨N₁, h₁⟩, ⟨N₂, h₂⟩⟩ := h
  exact ⟨sameHeight_transfer_aux (fun q => S.positive q i) (fun q => S.positive q j)
      (fun q => T.positive q j) (S.diverges j) h₁ (hratio i) (hratio j),
    sameHeight_transfer_aux (fun q => S.positive q j) (fun q => S.positive q i)
      (fun q => T.positive q i) (S.diverges i) h₂ (hratio j) (hratio i)⟩
