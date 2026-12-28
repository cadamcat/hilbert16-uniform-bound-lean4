import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledPositionNumber
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Uniqueness of a position from the length of its prefix -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {T : Type} {m₀ k₀ n₀ : ℕ} {F₀ : FlagSignature m₀ k₀} {b₀ : Space n₀}
  {P : RealPacketField T F₀ n₀ b₀} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A}


namespace ScheduledPreparedPosition

variable {E : ScheduledPreparedEndpoint source} {r : ScheduledPreparedPosition source (E.n+E.k)}

theorem determined (member : r ∈ E.path) {q : ScheduledPreparedPosition source (E.n+E.k)}
    (other : q ∈ E.path) (length : r.before.path.length = q.before.path.length) : r = q := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp other
  have eq := (Route.ScheduledPositions.index (E := E) hi).symm.trans
    (length.trans (Route.ScheduledPositions.index (E := E) hj))
  subst j
  exact Option.some.inj (hi.symm.trans hj)

#print axioms determined

end ScheduledPreparedPosition
end Hilbert16.CleanRoom
