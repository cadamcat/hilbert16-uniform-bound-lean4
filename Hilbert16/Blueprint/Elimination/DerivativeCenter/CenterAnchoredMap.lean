import Hilbert16.Blueprint.Elimination.DerivativeCenter.DerivativeCoordinate
import Hilbert16.Blueprint.Elimination.DerivativeCenter.InsertZeroWidth
import Hilbert16.Blueprint.Elimination.DerivativeCenter.InsertZeroWidthRemoveWidthEqOfLastOrdinaryZero
import Hilbert16.Blueprint.Elimination.DerivativeCenter.LastOrdinary
import Hilbert16.Blueprint.Elimination.DerivativeCenter.RemoveWidth
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `DerivativeCoordinate.centerAnchoredMap`

One declaration of `Hilbert16.Blueprint.Elimination.DerivativeCenter`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space (n + 1)}
  {P : RealPacketField Tag F (n + 1) b} {limit : OrdinaryPacketLimit P}
  {A : PacketRegimeWitness P.core} (C : DerivativeCoordinate P limit A)

/-- Along any strictly monotone subsequence `wsub` on which the width coordinate
`lastOrdinary (C.anchors.point (C.centerSubsequence (wsub q)))` vanishes,
composing `C.rotation`, `C.inverse`, and `C.center_map` produces an anchored
packet map from `P` at `A` directly to `C.center` at `A_center`.
Source: `05-elimination.tex:725–735`. -/
def DerivativeCoordinate.centerAnchoredMap
    (C : DerivativeCoordinate P limit A)
    (A_center : PacketRegimeWitness C.center.core)
    (wsub : ℕ → ℕ) (hwsub : StrictMono wsub)
    (hpt : ∀ q, A_center.point q = C.centerAnchors.point (wsub q))
    (hw : ∀ q, lastOrdinary (C.anchors.point (C.centerSubsequence (wsub q))) = 0) :
    AnchoredPacketMap P A C.center where
  toRealPacketMap := (C.rotation.comp C.inverse).comp C.center_map
  anchors := A_center
  subsequence q := C.subsequence (C.centerSubsequence (wsub q))
  strictMono := C.strictMono.comp (C.center_strictMono.comp hwsub)
  exact_hit q := by
    have hadm : A_center.point q ∈ C.center.core.realDomain := A_center.admissible q
    change C.rotation.map (C.inverse.map (C.center_map.map (A_center.point q))) =
      A.point (C.subsequence (C.centerSubsequence (wsub q)))
    rw [C.center_formula _ hadm, hpt q, C.center_projection (wsub q),
      insertZeroWidth_removeWidth_eq_of_lastOrdinary_zero (hw q),
      C.exact_hit (C.centerSubsequence (wsub q))]
