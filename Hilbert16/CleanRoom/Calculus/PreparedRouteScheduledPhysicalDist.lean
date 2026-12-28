import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledProjectedLine
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledTransverseInput
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Displacement when the last physical coordinate agrees -/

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

variable {J : ScheduledPreparedEndpoint source} (g : ScheduledPreparedRetention J E)
    {w : Fin (E.d+1)} {extra : ℕ} (X : ScheduledTransverseInput E D w extra)

theorem scheduled_physical_dist (pass : g.Passive)
    (i : Fin J.n) (hi : i.val + 1 = J.n)
    {x y : Space (D.n+D.k)} (hx : x ∈ D.field.core.realDomain) (hy : y ∈ D.field.core.realDomain)
    (hit : g.project (X.input x) = g.project (X.input y)) :
    dist (X.input x) (X.input y) ≤ dist x y := by
  refine (dist_pi_le_iff dist_nonneg).mpr ?_
  intro j
  induction j using Fin.addCases with
  | left j =>
    by_cases earlier : j.val+1 < E.n
    · let k : Fin D.n := ⟨extra+j.val, by rw [X.size]; omega⟩
      rw [X.ordinary x hx j k earlier rfl, X.ordinary y hy j k earlier rfl]
      exact dist_le_pi_dist _ _ _
    have last := scheduled_last_coordinate g pass i hi
    have eq : j = g.ordinary i := Fin.ext (by omega)
    rw [eq]
    have same := congrFun hit (Fin.castAdd J.k i)
    simp only [ScheduledPreparedRetention.project, Fin.append_left] at same
    rw [same, dist_self]
    exact dist_nonneg
  | right j =>
    rw [X.free_input x hx, X.free_input y hy]
    exact dist_le_pi_dist _ _ _


#print axioms scheduled_physical_dist

end Hilbert16.CleanRoom.Route
