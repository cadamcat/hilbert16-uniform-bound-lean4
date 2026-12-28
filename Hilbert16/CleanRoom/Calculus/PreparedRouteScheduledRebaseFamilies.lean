import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledCurrentChart
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFamily
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRouteLaws
import Hilbert16.CleanRoom.Calculus.ScheduledRootRecords
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.CleanRoom.Root
/-! # Availability of later retests from each actual initial test -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest Hilbert16.OneRateLayers

def ScheduledRebaseFamilies (source : RootCertificate P A) :=
  ∀ {a d e : ℕ} {G : FlagSignature a d} {O : OrdinaryFlag G e} {S : FlagSaturation O}
    {X : ScheduledPreparedEndpoint source}, ScheduledRebasedStart S X → ScheduledRetestFamily X

theorem ScheduledRootRecords.families {recipe : RootCertificate.Recipe P A}
    (records : ScheduledRootRecords recipe) (uniform : UniformRootLaws P.core) (positive : P.Positive)
    (laws : ScheduledPreparedRouteLaws (recipe.certificate uniform)) :
    ScheduledRebaseFamilies (recipe.certificate uniform) :=
  fun proof => records.family_rebased uniform positive laws proof

#print axioms ScheduledRootRecords.families

end Hilbert16.CleanRoom.Route
