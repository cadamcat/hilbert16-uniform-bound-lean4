import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundaryForward
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.LayoutThroughStores
import Hilbert16.CleanRoom.OrdinaryReadings
import Hilbert16.CleanRoom.PassiveBoundary
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.UnchangedSteps
/-! # Reusing a completed prefix at another store of the same block

Storing a scalar can restrict the domain. Carry the retained
positions to the new boundary and apply the forward estimates
on the ball transported from the final hit.
Source: `05-elimination.tex:408–435,495–506,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Segment

open Filter Set
open scoped Topology
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {D : PrefixData I} {ρ : ℕ → ℝ} {order j l pw : ℕ}

theorem Completed.transfer (prior : C.Completed j ρ order D)
    (same : (C.stage j).SameInputs (C.stage l))
    (index : C.structuralIndex l = C.structuralIndex j)
    (stored : (C.earlier_stage l).StoresOrdinary)
    (fixed : ∀ᶠ a in atTop, ∀ i,
      C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i))
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1)
    (le : pw ≤ (D.powers (C.structuralIndex j)).availableSource)
    (room : C.HitRoom (C.stage l) (C.stage_earlier l) ρ pw) :
    C.Completed l ρ order D := by
  apply (C.completed_iff_layout l fixed).mpr
  rw [index]
  obtain ⟨e, r, P, recs, exo, _⟩ := (C.completed_iff_layout j fixed).mp prior
  let Q := P.follow (C.atBoundary l) same rfl stored (C.same_shape_atBoundary index)
  exact ⟨e, r, Q, recs, exo, boundary_forward Q fixed unit room le⟩

#print axioms Completed.transfer

end Hilbert16.CleanRoom.Segment
