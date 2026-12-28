import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Systems

/-!
# `RealPacketField.ordinaryInput_append_freeInput`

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

/-- The ordinary and free projections reconstruct the full ambient point. -/
theorem RealPacketField.ordinaryInput_append_freeInput
    (P : RealPacketField Tag F n b) (x : Space (n + k)) :
    Fin.append (P.ordinaryInput x) (P.freeInput x) = x :=
  Fin.append_castAdd_natAdd
