import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.ExistsTailTargets
import Hilbert16.Blueprint.Elimination.Normalization.Nonempty
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `OrdinaryPacketLimit.tendsto_regime_jet_error`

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

/-- Differentiated target convergence retains every term of a regime witness
after discarding a finite initial segment. Source: `05-elimination.tex:60–67`. -/
theorem OrdinaryPacketLimit.tendsto_regime_jet_error {P : RealPacketField Tag F n b}
    (L : OrdinaryPacketLimit P) (W : PacketRegimeWitness P.core) (order : ℕ) :
    Tendsto (fun a => P.ordinaryJet order (W.point a) -
      iteratedFDeriv ℝ order L.value (P.ordinaryInput (W.point a))) atTop (𝓝 0) := by
  obtain ⟨O⟩ := PacketRequest.nonempty m n k b
  obtain ⟨O', _, _, hconverges⟩ := L.convergence order O
  obtain ⟨N, T, hpoint⟩ := PacketRegimeWitness.exists_tail_targets W O'
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa only [hpoint] using hconverges T
