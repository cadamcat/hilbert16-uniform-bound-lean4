import Hilbert16.Blueprint.Elimination.Normalization.LeadingNormalization
import Hilbert16.Blueprint.Elimination.Normalization.RetainsAnchors
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems

/-!
# `LeadingNormalization.retains_anchors`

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

/-- An arbitrary specified anchor sequence eventually lies in the normalized
chart. No appeal to the PacketData record's selected witness is needed.
Source: `05-elimination.tex:43–48,691–705`. -/
theorem LeadingNormalization.retains_anchors {P : RealPacketField Tag F n b}
    (N : LeadingNormalization P) (A : PacketRegimeWitness P.core) :
    ∀ᶠ q in atTop, A.point q ∈ N.normalized.core.realDomain :=
  N.flag.retains_anchors A
