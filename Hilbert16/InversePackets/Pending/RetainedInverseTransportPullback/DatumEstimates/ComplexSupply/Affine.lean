import Hilbert16.OrdinaryPacketPackages.Affine.DatumSource
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Affine.Supply
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.Original
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.AffineTransport.SelectedAffine
/-! # Complex continuation under an affine change of the ordinary inputs -/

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

end Hilbert16.InversePackets.DatumEstimates
