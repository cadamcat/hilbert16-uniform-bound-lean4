import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledWidthProjection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast
/-! # Calibrated coordinates through later openings and corrections -/

noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.Route.ScheduledWidthProjection

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
  {D E : ScheduledPreparedEndpoint source}

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest
open private ScheduledComparedLift.before from Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReplayPast

variable {J : ScheduledPreparedEndpoint source} (U : ScheduledWidthProjection E D)
    (W : ScheduledWidthProjection D J)

variable (p : ScheduledPreparedRetention E D)

def ord (pass : p.Passive) : Fin E.n ↪o Fin D.n where
  toEmbedding := p.ordinary
  map_rel_iff' := by
    intro i j
    change (p.ordinary i).val ≤ (p.ordinary j).val ↔ i.val ≤ j.val
    rw [pass.1, pass.1]
    omega

theorem project (pass : p.Passive) (x : Space (D.n+D.k)) : select (ord p pass) p.free x = p.project x := by
  rw [p.project_eq]
  rfl

end Hilbert16.CleanRoom.Route.ScheduledWidthProjection
