import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteCenterRatio
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledEarlierWidth
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSingleFloor
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
import Hilbert16.Retest.PrefixSupport
/-! # Returning a power to a stage with the same scale coordinates -/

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

open Hilbert16.EliminationCharts Hilbert16.FlagSequences Hilbert16.Retest

theorem scheduled_returned_power {r l : ℕ} (e : Fin r ↪o Fin D.m) (keep : ∀ i, (e i).val = i.val)
    (size : r = D.m) (hl : 0 < l) {ν : FlagExponent r} {μ : FlagExponent D.m}
    (coords : HEq (exponentCoordinates D.m μ) (exponentCoordinates r ν))
    (M : ℕ) (x : Space (D.n+D.k)) :
    D.field.monomial (scheduledWidthExponent e ((2*l) • ((M+1) • ν)) l) x =
      D.field.monomial μ x ^ (M+1) := by
  subst r
  have eq : μ = ν := by
    rw [← exponentOfCoordinates_coordinates _ μ, eq_of_heq coords, exponentOfCoordinates_coordinates]
  subst ν
  rw [scheduled_width_read (D := D) (E := D) e _ l x x
    (fun i => congrArg (D.field.scale x) (Fin.ext (keep i)))]
  have pos : 0 < D.field.monomial μ x := Real.exp_pos _
  have actual : 0 < preparedCenterRoot D.field ((2*l) • ((M+1) • μ)) l x :=
    Real.rpow_pos_of_pos (Real.exp_pos _) _
  apply le_antisymm
  · apply le_of_pow_le_pow_left₀ (show 2*l ≠ 0 by omega) (pow_pos pos _).le
    rw [prepared_centerRoot_power _ _ hl, scheduled_monomial_power, scheduled_monomial_power]
  · apply le_of_pow_le_pow_left₀ (show 2*l ≠ 0 by omega) actual.le
    rw [prepared_centerRoot_power _ _ hl, scheduled_monomial_power, scheduled_monomial_power]


#print axioms scheduled_returned_power

end Hilbert16.CleanRoom.Route
