import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # Planned truncations of a controlled response -/

set_option autoImplicit false

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The transitions of a response, and its background transitions, use the
fixed truncations of a planned request, as the planned responses of packet
data do (`PacketData.planned_transition`, `PacketData.planned_background`).
Cleanup deletes the negative exponents of exactly these truncations.
Source: 04-calculus.tex:46–77,494–558. -/
def PlannedCuts {C : PacketCore Tag F n b} {Q : PacketRequest m n k b}
    (P : PlannedPacketRequest C Q) {ι : Type} {A : ControlledPacketTests F b P.working ι}
    {seed : ∀ i, PacketFlagEvaluation C (A.test i)} (response : FlagPacketResponse A seed) :
    Prop :=
  (∀ t ht, (response.bounds.transition t ht).truncation = P.truncation t ht) ∧
    ∀ l sign j t ht matchAt, (response.bounds.background_transition l sign j t ht matchAt).truncation =
      P.backgroundTruncation l sign j t ht matchAt

end Hilbert16.InversePackets.DatumEstimates
