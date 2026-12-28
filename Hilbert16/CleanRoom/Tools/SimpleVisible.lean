import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.ListedLawDefs.Recorded
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RefinedRoot
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Tools.DirectVisibleRelative
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RelativeLeafCompletion
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
/-! # The order-one visible exit on the selected primitive charts

The signed relative chain supplies the residual coordinate on the
actual matched history. The attained record has the original
numerical floor and a power-moderate profile.
Source: `05-elimination.tex:627–635,687–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {origin : RootCertificate P A}

theorem simple_visible_of_retests (record : JointGrowth.Recorded P.core (fun _ : Fin 1 => P.core)) (recorded : RecordedRetests origin.prepared)
    (replay : ∀ (I J : Endpoint origin.prepared) (g : Retention I.first J), RetestAlong I J g) :
    SimpleVisible origin :=
  simple_visible_of_near_relative_retests origin (relativePrimitiveNearLibrary record recorded) replay

#print axioms simple_visible_of_retests

end Hilbert16.CleanRoom.InductionCases
