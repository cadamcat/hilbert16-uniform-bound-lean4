import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Passive.Requests
import Hilbert16.OrdinaryPacketPackages.Passive.Words
/-! # The pushed passive request keeps the shape -/

namespace Hilbert16.OrdinaryPacketPackages

open Hilbert16.Blueprint

/-- Pushing a request of the extended ordinary space to the old one keeps equal shapes equal.
Source: 03-separation.tex:93–103; 04-calculus.tex:245–313. -/
theorem passivePushRequest_sameShape {m n q k : ℕ} {b : Space n} (r : Space q)
    {R R' : PacketRequest m (n + q) k (Fin.append b r)} (h : R.SameGrowthShape R') :
    (passivePushRequest r R).SameGrowthShape (passivePushRequest r R') := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp only [PacketRequest.SameGrowthShape, passivePushRequest, requestWithWordsRoom, h₁, h₂, h₃, h₄,
    and_self]

end Hilbert16.OrdinaryPacketPackages
