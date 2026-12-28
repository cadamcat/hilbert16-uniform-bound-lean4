import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRetestField
import Hilbert16.CleanRoom.Calculus.PreparedRetestWitness
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.FloorEligibility
import Hilbert16.CleanRoom.JointRetest
import Hilbert16.CleanRoom.RetestLeaf
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
/-! # The initial chart and its eligible retests -/

set_option autoImplicit false

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open Hilbert16.EliminationCharts Hilbert16.CleanRoom.Refinement
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

/-- The selected scalar and the selected rebuild at each eligible
saturation have retained singleton lists on their actual charts. The
rebuild retains the primitive occurrences of the original recipe.
Source: `04-calculus.tex:95–127,223–241,662–673,1107–1144`;
`05-elimination.tex:233–262`. -/
structure ScheduledRootRecords {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField Tag F n b} {A : PacketRegimeWitness P.core}
    (recipe : RootCertificate.Recipe P A) : Prop where
  initial : ScheduledPreparedRecorded P.core (fun _ : Fin 1 => P.core)
  retested : ∀ (S : FlagSaturation (packetOrdinaryFlag P.core A)) (free : Fin k ↪o Fin S.freeCount),
    P.Positive → FloorPlan.eligible S free →
    ∃ test : Joint.PreparedTested (P := P) (A := A) recipe.frame.1 recipe.expression S free,
      ScheduledPreparedRecorded test.field.core (fun _ : Fin 1 => test.field.core)

#print axioms ScheduledRootRecords

end Hilbert16.CleanRoom.Route
