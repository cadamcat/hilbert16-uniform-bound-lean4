import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RequestRooms.AngularRooms
/-! # Admission of working families -/

set_option autoImplicit false

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b}

/-- A datum offering admission on its working rooms supplies it for each selected request. -/
def PacketData.WorkingAdmissions (D : PacketData C) : Prop :=
  ∀ (Q : PacketRequest m n k b) {ι : Type} (A : ControlledPacketTests F b (D.plan Q).working ι),
    A.InAngularRooms → D.carrier.Carries A → D.Admits Q A

end Hilbert16.Blueprint
