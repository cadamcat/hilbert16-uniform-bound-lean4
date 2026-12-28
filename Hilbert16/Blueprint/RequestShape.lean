import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
/-! # The shape of a request

The labels, domain uses, transitions and words of a request, without its numerical controls: what
label growth reads (`PacketLabelGrowth`). Growth constants and preparations that read only this shape
are fields of the prepared evaluation maps, the frame libraries and the chart frame packets.
Source: 03-separation.tex:93–103,149–172; 04-calculus.tex:245–313.
-/

namespace Hilbert16.Blueprint

/-- Two requests with the same labels, domain uses, transitions and words. -/
def PacketRequest.SameGrowthShape {m n k : ℕ} {b : Space n} (L L' : PacketRequest m n k b) :
    Prop :=
  L.labels = L'.labels ∧ L.domainUses = L'.domainUses ∧ L.transitions = L'.transitions ∧
    L.derivatives = L'.derivatives

end Hilbert16.Blueprint
