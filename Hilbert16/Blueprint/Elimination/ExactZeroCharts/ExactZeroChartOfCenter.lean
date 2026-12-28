import Hilbert16.Blueprint.Elimination.DerivativeCenter.CenterAnchoredMap
import Hilbert16.Blueprint.Elimination.DerivativeCenter.DerivativeCoordinate
import Hilbert16.Blueprint.Elimination.DerivativeCenter.LastOrdinary
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.ExactZeroCharts.CompAnchoredMap
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `DerivativeCoordinate.exactZeroChart_of_center`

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

/-- Along any subsequence `wsub` with vanishing width coordinate, any exact zero
chart for the lower-dimensional center `C.center` at `A_center` lifts directly
along `C.centerAnchoredMap` to an exact zero chart for `P` at `A`.
Source: `05-elimination.tex:725–735`. -/
def DerivativeCoordinate.exactZeroChart_of_center
    {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space (n + 1)}
    {P : RealPacketField Tag F (n + 1) b} {limit : OrdinaryPacketLimit P}
    {A : PacketRegimeWitness P.core} (C : DerivativeCoordinate P limit A)
    (A_center : PacketRegimeWitness C.center.core)
    (wsub : ℕ → ℕ) (hwsub : StrictMono wsub)
    (hpt : ∀ q, A_center.point q = C.centerAnchors.point (wsub q))
    (hw : ∀ q, lastOrdinary (C.anchors.point (C.centerSubsequence (wsub q))) = 0)
    (E : ExactZeroChart C.center A_center) :
    ExactZeroChart P A :=
  ExactZeroChart.comp_anchoredMap
    (C.centerAnchoredMap A_center wsub hwsub hpt hw) (Nat.le_succ n) E
