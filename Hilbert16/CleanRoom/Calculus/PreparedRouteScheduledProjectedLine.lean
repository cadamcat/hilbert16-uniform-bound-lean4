import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledReferenceLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionComposition
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.EliminationCharts.SegmentTaylor
/-! # Moving the physical argument in a retained chart -/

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

open Hilbert16.EliminationCharts

variable {J : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention E D)

theorem scheduled_last_coordinate (pass : g.Passive)
    (i : Fin E.n) (hi : i.val + 1 = E.n) : (g.ordinary i).val + 1 = D.n := by
  have le : E.n ≤ D.n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_embedding g.ordinary
  rw [pass.1]
  omega

/-- Only the last ordinary variable moves, both before and
after a passive insertion. The transverse displacement drops
out of the distance between the two centers.
Source: `05-elimination.tex:387–400,836–849`. -/
theorem scheduled_project_line (p : ScheduledPreparedRetention J D) (q : ScheduledPreparedRetention J E)
    (pg : g.Passive) (pp : p.Passive) (pq : q.Passive)
    (i : Fin J.n) (hi : i.val + 1 = J.n)
    (x : Space (D.n+D.k)) (y : Space (E.n+E.k)) (h : ℝ) :
    dist (g.project (p.referenceLine i x h)) (q.referenceLine i y h) = dist (g.project x) y := by
  let j := Fin.castAdd E.k (q.ordinary i)
  have last : g.ordinary (q.ordinary i) = p.ordinary i := Fin.ext
    (Nat.succ.inj ((scheduled_last_coordinate g pg _ (scheduled_last_coordinate q pq i hi)).trans
      (scheduled_last_coordinate p pp i hi).symm))
  have eq : p.position (Fin.castAdd J.k i) = g.position j := by
    simp only [j, ScheduledPreparedRetention.position, Fin.addCases_left, last]
  have axis : q.position (Fin.castAdd J.k i) = j := by
    simp only [j, ScheduledPreparedRetention.position, Fin.addCases_left]
  have map : p.referenceLine i x h = g.referenceLine (q.ordinary i) x h := by
    unfold ScheduledPreparedRetention.referenceLine
    rw [eq]
  rw [map, g.project_line, ScheduledPreparedRetention.referenceLine, axis]
  exact dist_add_right _ _ _


#print axioms scheduled_last_coordinate
#print axioms scheduled_project_line

end Hilbert16.CleanRoom.Route
