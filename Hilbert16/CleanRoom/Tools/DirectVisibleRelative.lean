import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.ActivePlan
import Hilbert16.CleanRoom.Admissibility
import Hilbert16.CleanRoom.Canonical
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.JointOccurrences
import Hilbert16.CleanRoom.Realization
import Hilbert16.CleanRoom.RealizationPlan
import Hilbert16.CleanRoom.Refinement
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.RootBasis
import Hilbert16.CleanRoom.RootSyntax
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.Tools.CenteredChainFloor
import Hilbert16.CleanRoom.Tools.DirectChainRealSensitivity
import Hilbert16.CleanRoom.Tools.DirectChainSensitivity
import Hilbert16.CleanRoom.Tools.DirectVisibleAssembly
import Hilbert16.CleanRoom.Tools.PromotionLiftAssembly
import Hilbert16.CleanRoom.Tools.RecursionOrder
import Hilbert16.CleanRoom.Tools.RelativeNearInsertion
import Hilbert16.CleanRoom.Tools.RelativeNearPermittedAlong
import Hilbert16.CleanRoom.Tools.RelativePrimitiveLibrary
import Hilbert16.CleanRoom.Tools.RetestedInitialRoom
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The simple visible exit on relative primitive retests

The direct signed width and its normalized chain give the actual
residual derivative. The rest of the regular calculation, room,
record layout and conditioning is determined on the same retest.
Source: `04-calculus.tex:1107–1144`, `05-elimination.tex:627–635,687–729`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.InductionCases

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}

/-- The order-one visible exit using the relative primitive and
chronological retest suppliers. -/
theorem simple_visible_of_relative_retests (origin : RootCertificate P A)
    (library : RelativePrimitiveLibrary origin.prepared)
    (replay : ∀ (W J : Endpoint origin.prepared) (g : Retention W.first J), RetestAlong W J g) :
    SimpleVisible origin :=
  simple_visible_of_actual_chain origin library replay fun _ _ one chain => chain.elim fun h => h.actual_sensitivity one

/-- The exact signed chain can use relative primitive tests on a
fixed common ordinary room. -/
theorem simple_visible_of_near_relative_retests (origin : RootCertificate P A)
    (library : RelativePrimitiveNearLibrary origin.prepared)
    (replay : ∀ (W J : Endpoint origin.prepared) (g : Retention W.first J), RetestAlong W J g) :
    SimpleVisible origin := by
  apply simple_visible_of_actual_chain_permission origin _ replay
    (fun _ _ one chain => chain.elim fun h => h.actual_sensitivity one)
  intro X I V R B centers v hv clock centerClock rows decay
  exact R.permitted_along_near_of_library B centers v hv clock centerClock library rows decay

#print axioms simple_visible_of_near_relative_retests

#print axioms simple_visible_of_relative_retests

end Hilbert16.CleanRoom.InductionCases
