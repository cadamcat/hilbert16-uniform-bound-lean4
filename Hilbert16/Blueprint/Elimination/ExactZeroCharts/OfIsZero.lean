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
# `ExactZeroChart.of_isZero`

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

/-- Any positive packet field with formally zero array admits the
identity exact zero chart directly. Source: `05-elimination.tex:618–626,1038–1051`. -/
def ExactZeroChart.of_isZero {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (P : RealPacketField Tag F n b) (positive : P.Positive)
    (A : PacketRegimeWitness P.core)
    (zero_data : P.core.tree.array.IsZero) :
    ExactZeroChart P A where
  Tag := Tag
  scaleCount := m
  freeCount := k
  ordinaryCount := n
  signature := F
  point := b
  field := P
  positive := positive
  chart := AnchoredPacketMap.identity P A
  ordinary_le := Nat.le_refl n
  zero_data := zero_data
