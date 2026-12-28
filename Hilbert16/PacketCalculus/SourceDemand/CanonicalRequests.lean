import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
/-!
# Canonical finite demands with restricted join caps

Finite demands are first computed at unit caps. Actual requests then
restrict the computed caps by the requested caps, leaving every other
field of the computed request unchanged.
Source: 04-calculus.tex:34–54,288–310.
-/

noncomputable section

namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- Restrict only the caps of a computed finite demand. -/
def restrictCaps (W : PacketRequest m n k b) (ε : Fin m → ℝ)
    (hε : ∀ j, 0 < ε j) : PacketRequest m n k b :=
  { W with
    maximumJoinEpsilon := fun j => min (ε j) (W.maximumJoinEpsilon j)
    maximumJoinEpsilon_positive := fun j => lt_min (hε j) (W.maximumJoinEpsilon_positive j) }

/-- Compute a plan at unit caps and then restrict its actual working caps.
The chosen room and all finite demands are those of that single plan. -/
def canonicalWorking {C : PacketCore Tag F n b}
    (plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R)
    (R : PacketRequest m n k b) : PacketRequest m n k b :=
  restrictCaps (plan (withUniformCaps R 1 zero_lt_one)).working
    R.maximumJoinEpsilon R.maximumJoinEpsilon_positive

end Hilbert16.PacketCalculus.SourceDemand
