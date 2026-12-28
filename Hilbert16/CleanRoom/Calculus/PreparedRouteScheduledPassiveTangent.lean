import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFollowReference
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPassiveNear
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPhysicalInverse
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFormula
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Fixed physical variations through an inserted parameter -/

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

variable (g : ScheduledPreparedRetention E D) {ξ : Fin (D.n+D.k)}

namespace ScheduledWidthProjection

theorem active (fresh : ξ ∉ range g.position) (i : Fin k) :
    ξ ≠ Fin.natAdd D.n (D.oldFree i) := by
  intro eq
  apply fresh
  refine ⟨Fin.natAdd E.n (E.oldFree i), ?_⟩
  rw [ScheduledPreparedRetention.position, Fin.addCases_right, g.originalFree, eq]

theorem single (fresh : ξ ∉ range g.position) :
    ScheduledFrozen D (Pi.single ξ 1) ∧ g.project (Pi.single ξ (1:ℝ)) = 0 := by
  refine ⟨fun i => Pi.single_eq_of_ne (active g fresh i).symm _, ?_⟩
  rw [g.project_eq]
  exact funext fun j => Pi.single_eq_of_ne (show g.position j ≠ ξ from fun eq => fresh ⟨j, eq⟩) _

/-- An active variation on the old product can be taken
with all inserted parameters held fixed, with no norm loss.
Source: `05-elimination.tex:233–245,333–345,836–861`. -/
theorem hold (fresh : ξ ∉ range g.position) {v : Space (E.n+E.k)} (frozen : ScheduledFrozen E v) :
    ∃ d, ScheduledFrozen D d ∧ d ξ = 0 ∧ g.project d = v ∧ ‖d‖ ≤ ‖v‖ := by
  let d := fill g v 0
  have eq : g.project d = v := fill_project _ _ _
  refine ⟨d, ?_, Function.extend_apply' (f := g.position) v (0 : Space (D.n+D.k)) ξ fresh, eq, ?_⟩
  · intro j
    have same := (congrFun eq (Fin.natAdd E.n (E.oldFree j))).trans (frozen j)
    simp only [ScheduledPreparedRetention.project, Fin.append_right, g.originalFree] at same
    exact same
  · have le := fill_dist g v 0
    rw [g.project_eq, map_zero, dist_zero_left, dist_zero_left] at le
    exact le

theorem only_parameter (size : D.n+D.k = E.n+E.k+1) (fresh : ξ ∉ range g.position)
    {v : Space (D.n+D.k)} (project : g.project v = 0) (unit : v ξ = 1) :
    v = Pi.single ξ 1 := by
  have bound := scheduled_dist_of_extra g (scheduled_only_extra g size fresh)
    (x := v) (y := Pi.single ξ 1) (by rw [unit, Pi.single_eq_same])
  rw [project, (single g fresh).2, dist_self] at bound
  exact dist_le_zero.mp bound

end ScheduledWidthProjection

#print axioms ScheduledWidthProjection.active
#print axioms ScheduledWidthProjection.single
#print axioms ScheduledWidthProjection.hold
#print axioms ScheduledWidthProjection.only_parameter

end Hilbert16.CleanRoom.Route
