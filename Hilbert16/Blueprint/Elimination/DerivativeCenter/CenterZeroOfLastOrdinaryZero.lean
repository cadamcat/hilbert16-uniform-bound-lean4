import Hilbert16.Blueprint.Elimination.DerivativeCenter.CenterAnchoredMap
import Hilbert16.Blueprint.Elimination.DerivativeCenter.DerivativeCoordinate
import Hilbert16.Blueprint.Elimination.DerivativeCenter.LastOrdinary
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe

/-!
# `DerivativeCoordinate.center_zero_of_lastOrdinary_zero`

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

/-- Along any subsequence `wsub` with vanishing width coordinate, zero anchor values
of `P` at `A` transfer directly to zero anchor values of `C.center` at `A_center`. -/
theorem DerivativeCoordinate.center_zero_of_lastOrdinary_zero
    (C : DerivativeCoordinate P limit A)
    (A_center : PacketRegimeWitness C.center.core)
    (wsub : ℕ → ℕ) (hwsub : StrictMono wsub)
    (hpt : ∀ q, A_center.point q = C.centerAnchors.point (wsub q))
    (hw : ∀ q, lastOrdinary (C.anchors.point (C.centerSubsequence (wsub q))) = 0)
    (hzero : ∀ q, P.value (A.point q) = 0) (q : ℕ) :
    C.center.value (A_center.point q) = 0 := by
  let M := C.centerAnchoredMap A_center wsub hwsub hpt hw
  change C.center.value (M.anchors.point q) = 0
  rw [M.actual_pullback _ (M.anchors.admissible q), M.exact_hit q]
  exact hzero _
