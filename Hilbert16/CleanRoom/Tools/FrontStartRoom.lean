import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AmbientProjection
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FloorSelection
import Hilbert16.CleanRoom.FreeThrough
import Hilbert16.CleanRoom.HistoryCompose
import Hilbert16.CleanRoom.InputComparison
import Hilbert16.CleanRoom.Linked
import Hilbert16.CleanRoom.ReferenceClock
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.SegmentExtend
import Hilbert16.CleanRoom.StartComparison
import Hilbert16.CleanRoom.Tools.FrontPhysicalSection
import Hilbert16.CleanRoom.Tools.RestrictionRetested
import Hilbert16.CleanRoom.Tools.StartRoomAlong
import Hilbert16.CleanRoom.Tools.StartRoomTransport
/-! # The start room along the hits through a continuation and a front run

The start room of a calculation along its hits, in a floor read at its hits, is
the start room along the hits of every continuation which does not retest its
start. Before a calculation whose start follows a front run of selections and
product cuts, it is the start room of the start of that run along the hits of
the whole: the run carries the free inputs of the anchors unchanged.
Source: `05-elimination.tex:233–245,383–401,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

namespace Segment

/-- A continuation keeps the start room along the hits. -/
theorem startRoomAlong_extend {X I E E' : Endpoint source} (C : Segment X I E) (S : Segment E E E')
    (f : ℕ → ℝ) (room : C.retention.StartRoomAlong (I.indexAt E C.earlier) (fun a => f (C.index a))) :
    (C.extend S).retention.StartRoomAlong (I.indexAt E' (C.extend S).earlier)
      (fun a => f ((C.extend S).index a)) := by
  have h := room.comp (Endpoint.indexAt_strictMono S.earlier)
  change C.retention.StartRoomAlong (I.indexAt E' (C.earlier.trans S.earlier))
    (fun a => f ((C.extend S).index a))
  rw [Endpoint.indexAt_trans, Segment.extend_index]
  exact h

/-- Before a calculation which starts after a front run of selections and
product cuts, the start room of the calculation along its hits is the start
room of the start of the run along the hits of the whole. -/
theorem front_startRoomAlong {J K I Z D : Endpoint source} (C : Segment J K I) (S : Segment Z I D)
    (rest : List Instruction) (steps : I.instructions = K.instructions ++ rest)
    (front : ∀ i ∈ rest, i.Front)
    (hJZ : J.k = Z.k) (keep : J.KeepsFreeDomain Z)
    (same : ∀ j : Fin Z.k, (C.retention.free (Fin.cast hJZ.symm j)).val = (S.retention.free j).val)
    (starts : S.retention.Starts S.clock)
    {σ σ' : ℕ → ℝ} (nonneg : ∀ a, 0 ≤ σ a) (le : ∀ᶠ a in atTop, σ a ≤ σ' a)
    (le1 : ∀ᶠ a in atTop, σ' a ≤ 1)
    (room : S.retention.StartRoomAlong (I.indexAt D S.earlier) σ') :
    C.retention.StartRoomAlong (K.indexAt D (C.extend S.suffix).earlier) σ := by
  have hk : K.k = I.k := C.sameFree
  have freeAnchors : ∀ᶠ c in atTop, ∀ j : Fin K.k,
      K.field.freeInput (K.anchors.point (K.indexAt I C.earlier c)) j =
        I.field.freeInput (I.anchors.point c) (Fin.cast hk j) := by
    refine Eventually.of_forall fun c j => ?_
    rw [← C.earlier.front_only_anchors rest steps front c]
    exact C.earlier.read_free hk _ j
  have moved := Retention.StartRoomAlong.of_later_block (q := C.retention) (B := S.retention) C.earlier hk
    freeAnchors hJZ keep same starts.project_anchors S.clock_strict (Endpoint.indexAt_strictMono S.earlier)
    nonneg le le1 room
  change C.retention.StartRoomAlong (K.indexAt D (C.earlier.trans S.earlier)) σ
  rw [Endpoint.indexAt_trans]
  exact moved

end Segment

#print axioms Segment.startRoomAlong_extend
#print axioms Segment.front_startRoomAlong

end Hilbert16.CleanRoom
