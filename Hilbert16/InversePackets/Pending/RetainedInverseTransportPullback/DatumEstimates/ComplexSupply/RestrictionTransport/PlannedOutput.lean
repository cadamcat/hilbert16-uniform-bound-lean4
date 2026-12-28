import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedOutput
import Hilbert16.OrdinaryPacketPackages.RequestRooms
import Hilbert16.OrdinaryPacketPackages.Restriction.Availability
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Restriction.Data
/-! # Planned output angular preparation under an ordinary room cut -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- Cutting the ordinary room respects refinement and keeps the finite
angular controls. Source: 04-calculus.tex:46–77,223–231; 05-elimination.tex:35–39. -/
theorem restriction_cut_refines (D : ProductRoom C)
    {R Q : PacketRequest m n k b} (h : R.Refines Q) :
    (D.cut R).Refines (D.cut Q) := by
  apply refines_requestWithRoom h
  · exact fun x hx => ⟨h.2.2.2.2.2.2.2.2.2.2.2.1 hx.1, hx.2⟩
  · exact fun x hx => ⟨h.2.2.2.2.2.2.2.2.2.2.2.2.1 hx.1, hx.2⟩

/-- The restricted datum uses exactly the base plan at the cut request, so
all planned angular comparisons are unchanged.
Source: 04-calculus.tex:46–77,223–231; 05-elimination.tex:35–39. -/
theorem restriction_planned_controls_iff (D : ProductRoom C) (P : PacketData C)
    (W : PacketRegimeWitness D.core) (R Q : PacketRequest m n k b) :
    plannedOutputAngularControls (D.restrictedData P W) R Q ↔
      plannedOutputAngularControls P (D.cut R) (D.cut Q) := by
  rfl

end Hilbert16.InversePackets.DatumEstimates
