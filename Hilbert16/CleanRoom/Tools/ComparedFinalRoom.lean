import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Tools.ComparedHistoryStore
/-! # The common actual room of a completed corresponding field -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Endpoint
open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

/-- The selected new field has the same independent coordinates and
actual values on its entire admitted common room, together with the
prescribed selected references. -/
def ComparedFinalRoom (E V : Endpoint source) (t : ℕ → ℕ) : Prop :=
  ∃ (Tag : Type) (Z : Fin (E.d+1) → RealPacketField Tag E.F E.n E.b)
    (B : PacketRegimeWitness (Z 0).core) (H : StageHistory source Z B),
    H.endpoint = V ∧ B.point = E.anchors.point ∘ t ∧
      ∀ x ∈ H.endpoint.field.core.realDomain, x ∈ E.field.core.realDomain ∧
        (∀ i, (E.slots i).value x = (Z i).value x) ∧ E.field.scale x = (Z 0).scale x

end Hilbert16.CleanRoom.Endpoint
