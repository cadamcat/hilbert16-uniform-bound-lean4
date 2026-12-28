import Hilbert16.Blueprint.Elimination.Normalization.TendstoRegimeValue
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems

/-!
# `OrdinaryPacketLimit.value_eq_of_regime`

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

/-- Any known scalar limit along a regime witness identifies `L.value b`. -/
theorem OrdinaryPacketLimit.value_eq_of_regime {P : RealPacketField Tag F n b}
    (L : OrdinaryPacketLimit P) (W : PacketRegimeWitness P.core) {c : ℝ}
    (hc : Tendsto (fun a => P.value (W.point a)) atTop (𝓝 c)) :
    L.value b = c :=
  tendsto_nhds_unique (L.tendsto_regime_value W) hc
