import Hilbert16.Blueprint.Elimination.Normalization.TendstoRegimeValueError
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems

/-!
# `OrdinaryPacketLimit.tendsto_regime_value`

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

/-- Along any regime witness `W : PacketRegimeWitness P.core`, `P.value (W.point a)`
converges to `L.value b`. Source: `05-elimination.tex:60–67`. -/
theorem OrdinaryPacketLimit.tendsto_regime_value {P : RealPacketField Tag F n b}
    (L : OrdinaryPacketLimit P) (W : PacketRegimeWitness P.core) :
    Tendsto (fun a => P.value (W.point a)) atTop (𝓝 (L.value b)) := by
  have hbase : Tendsto (fun a => L.value (P.ordinaryInput (W.point a)))
      atTop (𝓝 (L.value b)) :=
    L.analytic_at.continuousAt.tendsto.comp W.ordinary_converges
  simpa only [sub_add_cancel, zero_add] using
    (L.tendsto_regime_value_error W).add hbase
