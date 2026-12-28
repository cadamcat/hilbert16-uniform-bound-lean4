import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Requests
/-!
# The coordinate preparation reads only the shape of a request

Source: 03-separation.tex:93–103; 04-calculus.tex:46–77,101–109,245–313.
-/

noncomputable section

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- Requests of the same shape have coordinate preparations of the same shape.
Source: 04-calculus.tex:46–77,101–109. -/
theorem coordinatePrepare_sameShape {L L' : PacketRequest m n k b} (h : L.SameGrowthShape L') :
    (coordinatePrepare L).SameGrowthShape (coordinatePrepare L') := by
  obtain ⟨labels, uses, transitions, words⟩ := h
  refine ⟨?_, ?_, transitions, words⟩
  · exact congrArg₂ (fun ls ts =>
      (coordinatePrepare { L with labels := ls, transitions := ts }).labels) labels transitions
  · exact congrArg₂ (fun us ts =>
      (coordinatePrepare { L with domainUses := us, transitions := ts }).domainUses) uses transitions

end Hilbert16.OrdinaryPacketPackages
