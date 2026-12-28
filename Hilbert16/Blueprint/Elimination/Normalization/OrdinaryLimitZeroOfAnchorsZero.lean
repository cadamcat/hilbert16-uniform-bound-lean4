import Hilbert16.Blueprint.Elimination.Normalization.ExistsRetainedAnchors
import Hilbert16.Blueprint.Elimination.Normalization.LeadingNormalization
import Hilbert16.Blueprint.Elimination.Normalization.ValueEqOfRegime
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems

/-!
# `LeadingNormalization.ordinaryLimit_zero_of_anchors_zero`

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

/-- Zero anchor values `∀ q, P.value (A.point q) = 0` force the normalized
ordinary limit to vanish at `b` (`N.ordinaryLimit.value b = 0`).
Source: `05-elimination.tex:691–708`. -/
theorem LeadingNormalization.ordinaryLimit_zero_of_anchors_zero {P : RealPacketField Tag F n b}
    (N : LeadingNormalization P) (A : PacketRegimeWitness P.core)
    (hzero : ∀ q, P.value (A.point q) = 0) :
    N.ordinaryLimit.value b = 0 := by
  obtain ⟨A', N₀, _, hzero_iff⟩ := N.exists_retained_anchors A
  have hzeroN : ∀ q, N.normalized.value (A'.point q) = 0 :=
    fun q => (hzero_iff q).mp (hzero (q + N₀))
  apply N.ordinaryLimit.value_eq_of_regime A'
  simpa only [hzeroN] using tendsto_const_nhds
