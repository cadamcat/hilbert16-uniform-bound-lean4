import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `ExactZeroChart.comp_anchoredMap`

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

/-- Any exact zero chart for `Q` at `M.anchors` lifts along an anchored packet map
`M : AnchoredPacketMap P A Q` with `nQ ≤ nP` to an exact zero chart for `P` at `A`. -/
def ExactZeroChart.comp_anchoredMap
    {TagP TagQ : Type} {mP nP kP mQ nQ kQ : ℕ}
    {FP : FlagSignature mP kP} {FQ : FlagSignature mQ kQ}
    {bP : Space nP} {bQ : Space nQ}
    {P : RealPacketField TagP FP nP bP} {A : PacketRegimeWitness P.core}
    {Q : RealPacketField TagQ FQ nQ bQ}
    (M : AnchoredPacketMap P A Q) (hle : nQ ≤ nP)
    (E : ExactZeroChart Q M.anchors) :
    ExactZeroChart P A where
  Tag := E.Tag
  scaleCount := E.scaleCount
  freeCount := E.freeCount
  ordinaryCount := E.ordinaryCount
  signature := E.signature
  point := E.point
  field := E.field
  positive := E.positive
  chart := M.comp E.chart
  ordinary_le := E.ordinary_le.trans hle
  zero_data := E.zero_data
