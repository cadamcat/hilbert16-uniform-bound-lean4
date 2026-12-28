import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledSlotLeading
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # The ordinary count in a positive directional case -/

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

theorem ScheduledLeading.Order.positive_dimension {j : Fin (D.d+1)} {G : ScheduledLeading D j}
    {p : ℕ} (order : G.Order p) : 0 < D.n := by
  obtain ⟨pos, _, v, ne⟩ := order
  by_contra! h
  have zero : v = 0 := by
    funext j
    have := j.isLt
    omega
  rw [zero] at ne
  exact ne (ContinuousMultilinearMap.map_coord_zero _ (⟨0, pos⟩ : Fin p) rfl)

#print axioms ScheduledLeading.Order.positive_dimension

end Hilbert16.CleanRoom.Route
