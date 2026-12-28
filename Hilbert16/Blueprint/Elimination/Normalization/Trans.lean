import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `SamePacketFlag.trans`

One declaration of `Hilbert16.Blueprint.Elimination.Normalization`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

end Elimination

namespace Packages

open Elimination

end Packages

namespace Elimination

open Set Filter
open scoped Topology

variable {Tag : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Flag sharing is transitive across successive ordinary domain shrinkings. -/
theorem SamePacketFlag.trans {P Q R : RealPacketField Tag F n b}
    (hPQ : SamePacketFlag P Q) (hQR : SamePacketFlag Q R) :
    SamePacketFlag P R where
  ordinary_subset := hQR.ordinary_subset.trans hPQ.ordinary_subset
  free_eq := hQR.free_eq.trans hPQ.free_eq
  domain_subset := hQR.domain_subset.trans hPQ.domain_subset
  background_atlas := hQR.background_atlas.trans hPQ.background_atlas
  background := hQR.background.trans hPQ.background
  logarithm := hQR.logarithm.trans hPQ.logarithm
  lift x hx := (hQR.lift x hx).trans (hPQ.lift x (hQR.domain_subset hx))
  scale x hx := (hQR.scale x hx).trans (hPQ.scale x (hQR.domain_subset hx))
