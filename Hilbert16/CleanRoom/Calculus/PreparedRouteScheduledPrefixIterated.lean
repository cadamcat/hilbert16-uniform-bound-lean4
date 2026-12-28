import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetention
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestIdentity
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSourceFilter
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledUncutCorrection
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Root
/-! # Successive retests of a retained prefix -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {E D J : ScheduledPreparedEndpoint source} (p : ScheduledPreparedRetention E D)
  (q : ScheduledPreparedRetention D J)


/-- After repeatedly opening a center, the original inputs of
the earlier prefix are read by composing the successive passive
insertions. Source: `04-calculus.tex:1121–1135`, `05-elimination.tex:233–269,653–673`. -/
inductive Iterated (E : ScheduledPreparedEndpoint source) :
    {D : ScheduledPreparedEndpoint source} → ScheduledPreparedRetention E D → Prop where
  | start : Iterated E (identity E)
  | next {D J : ScheduledPreparedEndpoint source}
      {p : ScheduledPreparedRetention E D} {q : ScheduledPreparedRetention D J}
      {s : ℕ → ℕ} {compare : SlotComparison source} :
      Iterated E p → q.Chronological s compare → Iterated E (p.comp q)

variable {p}

theorem Iterated.noCut (history : Iterated E p) (old : E.NoCut) : D.NoCut := by
  induction history with
  | start => exact old
  | next _ step ih => exact step.noCut ih

theorem Iterated.maps (history : Iterated E p) :
    Tendsto p.project D.sourceFilter E.sourceFilter := by
  induction history with
  | start => exact (identity E).project_source (identity_sameStage _)
  | @next D J p q s compare _ step ih =>
    exact (ih.comp (q.project_source step.1)).congr fun x => (p.comp_project q x).symm

#print axioms Iterated.noCut
#print axioms Iterated.maps

end Hilbert16.CleanRoom.ScheduledPreparedRetention
