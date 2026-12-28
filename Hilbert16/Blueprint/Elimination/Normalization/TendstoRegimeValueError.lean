import Hilbert16.Blueprint.Elimination.Normalization.OrdinaryInputAppendFreeInput
import Hilbert16.Blueprint.Elimination.Normalization.TendstoRegimeJetError
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems

/-!
# `OrdinaryPacketLimit.tendsto_regime_value_error`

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

/-- Order-zero multilinear convergence is the actual scalar value error along
any regime witness. -/
theorem OrdinaryPacketLimit.tendsto_regime_value_error {P : RealPacketField Tag F n b}
    (L : OrdinaryPacketLimit P) (W : PacketRegimeWitness P.core) :
    Tendsto (fun a => P.value (W.point a) - L.value (P.ordinaryInput (W.point a)))
      atTop (𝓝 0) := by
  have h := (continuous_eval_const (fun _ : Fin 0 => (0 : Space n))).continuousAt.tendsto.comp
    (L.tendsto_regime_jet_error W 0)
  simpa only [Function.comp_def, RealPacketField.ordinaryJet, ContinuousMultilinearMap.sub_apply,
    iteratedFDeriv_zero_apply, ContinuousMultilinearMap.zero_apply,
    P.ordinaryInput_append_freeInput] using h
