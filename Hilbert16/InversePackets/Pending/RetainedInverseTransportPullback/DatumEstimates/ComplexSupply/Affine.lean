import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.Supply
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Constraints
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Readiness
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.SelectedAffine
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.SelectedConstraints
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Taylor
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.Data
import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
/-! # Complex continuation under an affine change of the ordinary inputs -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

open Hilbert16.OrdinaryPacketPackages

/-- The datum transported by an affine change of the ordinary inputs keeps the
complex-point continuation: the rooms of the transported datum are those of the
field at the pushed request and family.
Source: 04-calculus.tex:185–241. -/
theorem affine_datum_complexSupply (c : Space n) (L : Space n ≃L[ℝ] Space n)
    (P : AffineDatumSource Tag F n b) (V : RoomComplexPathSupply P.core P.data) :
    Nonempty (RoomComplexPathSupply (affineCore b c L P.core) (pullDatum b c L P)) := by
  exact ⟨AffineSupply.affinePathSupply c L P V⟩

/-- Complex continuation for the affine transport of a real packet field. -/
theorem affine_complexSupply (c : Space n) (L : Space n ≃L[ℝ] Space n)
    (P : RealPacketField Tag F n b) (V : RoomComplexPathSupply P.core P.data) :
    Nonempty (RoomComplexPathSupply (affineCore b c L P.core) (pullData b c L P)) :=
  affine_datum_complexSupply c L (AffineDatumSource.ofReal P) V


end Hilbert16.InversePackets.DatumEstimates
