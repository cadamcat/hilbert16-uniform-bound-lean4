import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Rooms.Agreement
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # Room predicates and the local real reference of an ordinary test -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.InversePackets.DatumEstimates

open Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A room predicate is unchanged by modifying the real reference outside
the ordinary domain while keeping the complex test and its room data fixed.
Source: 03-separation.tex:78–112; 04-calculus.tex:46–62. -/
def TestwiseRooms.ReferenceLocal {C : PacketCore Tag F n b} {D : PacketData C}
    (W : TestwiseRooms C D) : Prop :=
  ∀ (R : PacketRequest m n k b) (T U : PacketTest F n b (D.plan R).working),
    PacketRoomAgreement T U → (W.room R T ↔ W.room R U)

/-- The family condition is unchanged under simultaneous changes of the
total real references outside their ordinary domains.
Source: `03-separation.tex:78–112`, `04-calculus.tex:46–62`. -/
def SupplyRooms.ReferenceLocal {C : PacketCore Tag F n b} {D : PacketData C}
    (W : SupplyRooms C D) : Prop :=
  ∀ (R : PacketRequest m n k b) (ι : Type)
    (T U : ι → PacketTest F n b (D.plan R).working),
    (∀ i, PacketRoomAgreement (T i) (U i)) → (W.holds R ι T ↔ W.holds R ι U)

/-- Memberwise reference locality gives reference locality for the whole family.
Source: `03-separation.tex:78–112`, `04-calculus.tex:46–62`. -/
theorem TestwiseRooms.ReferenceLocal.toSupplyRooms
    {C : PacketCore Tag F n b} {D : PacketData C} {W : TestwiseRooms C D}
    (h : W.ReferenceLocal) : W.toSupplyRooms.ReferenceLocal := by
  intro R ι T U eq
  exact forall_congr' (fun i => h R (T i) (U i) (eq i))

end Hilbert16.InversePackets.DatumEstimates
