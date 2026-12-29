import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Selecting members of a simultaneous complex interpolation -/

noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {data : PacketData C} {R Q : PacketRequest m n k b}
  {ι κ : Type} {A : ControlledPacketTests F b (data.plan Q).working ι}
  {E : ∀ i, PacketEvaluation C (A.test i)} {atoms : List (PacketAtom C)}
  {points : ι → ℂ} {K : ComplexPathLiftControl}

/-- A subfamily keeps the actual common angular parameters. -/
theorem _root_.Hilbert16.Blueprint.ControlledPacketTests.InAngularRooms.reindex
    {B : ControlledPacketTests F b R ι} (angular : B.InAngularRooms) (index : κ → ι) :
    (B.reindex index).InAngularRooms :=
  angular.elim fun p h => ⟨p, h.1, fun i => h.2 (index i)⟩

end Hilbert16.InversePackets.DatumEstimates
