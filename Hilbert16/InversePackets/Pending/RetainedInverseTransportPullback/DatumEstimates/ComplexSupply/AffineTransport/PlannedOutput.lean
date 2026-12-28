import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.PlannedOutput
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Data
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
/-! # Planned output angular preparation under an affine change -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OrdinaryPacketPackages

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n}

/-- The affine request maps retain all angular controls, including the caps
of unretained joins. Source: 04-calculus.tex:34–41,185–241. -/
theorem affine_planned_controls_iff (L : Space n ≃L[ℝ] Space n)
    (P : AffineDatumSource Tag F n b) (R Q : PacketRequest m n k c) :
    plannedOutputAngularControls (pullDatum b c L P) R Q ↔
      plannedOutputAngularControls P.data (pushRequest b c L R) (pushRequest b c L Q) := by
  rfl

end Hilbert16.InversePackets.DatumEstimates
