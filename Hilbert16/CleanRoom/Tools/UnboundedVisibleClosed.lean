import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.CenterChartCases
import Hilbert16.CleanRoom.Tools.ClosedAdmission
import Hilbert16.CleanRoom.Tools.ClosedPromotedChart
import Hilbert16.CleanRoom.Tools.DirectUnboundedMembers
import Hilbert16.CleanRoom.Tools.RelativeNearInsertion
import Hilbert16.CleanRoom.Tools.RetestAlongPureGraphArrays
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.CleanRoom.Tools.UnboundedClosedMember
/-! # The visible center at unbounded ratio

The promoted lift of a closed calibrated member and the closed calibrated
members of the visible center at unbounded ratio give the visible chart at
unbounded ratio, from the selected graph arrays, the relative primitive library,
the finite retests and the cofinal solved rooms.
Source: `05-elimination.tex:233–262,383–401,818–869,984–1015`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {origin : RootCertificate P A}

/-- The visible center at unbounded ratio. -/
theorem unboundedVisible_of_retests (arrays : PureSelectedGraphArrays origin.prepared)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (retest : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g)
    (solved : SolvedRoomCofinal origin.prepared) : UnboundedVisible origin :=
  unboundedVisible_of_members (closedPromotedLiftNear solved)
    (closed_unbounded_members arrays library retest solved)

#print axioms unboundedVisible_of_retests

end Hilbert16.CleanRoom.InductionCases
