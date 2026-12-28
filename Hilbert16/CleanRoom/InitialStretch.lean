import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.PowerInverse
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.BoundaryPlacement
import Hilbert16.CleanRoom.BoundarySegment
import Hilbert16.CleanRoom.Changes
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.HitRoom
import Hilbert16.CleanRoom.InitialBall
import Hilbert16.CleanRoom.PassiveChanges
import Hilbert16.CleanRoom.PrefixBounds
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartBounds
import Hilbert16.CleanRoom.StartLayout
import Hilbert16.CleanRoom.StructuralList
import Hilbert16.CleanRoom.TransportedBall
import Hilbert16.CleanRoom.UnchangedLayout
import Hilbert16.CleanRoom.UnchangedSteps
/-! # The whole initial stretch before a coordinate replacement

The displayed source ball gives the same exponent for a cut ball at
each earlier boundary. In particular every store of the initial Taylor
calculation still has the identity square, regardless of Taylor depth.
Source: `05-elimination.tex:233–245,264–281,408–435,495–506,653–673`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric
open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m k n e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {X I E : Endpoint source}
  {C : Segment X I E} {ρ : ℕ → ℝ} {D : PrefixData I} {order pw : ℕ}

theorem Layout.cut_room (L : Layout C e r) {powers : Powers} {accuracy : Option ℕ}
    (bounds : L.Bounds (C.hitScale ρ) order powers accuracy)
    (center : ∀ᶠ i in atTop, L.assemble i (L.anchor i) = E.anchors.point i)
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) (le : powers.availableSource ≤ pw) :
    RoomIn E.anchors.point (C.hitScale ρ) pw (frozenSlice C.oldFree E.anchors.point)
      E.field.core.realDomain := by
  obtain ⟨c, _, _, _, hc, _, _, _, ball⟩ := bounds
  refine ⟨c, hc, ?_⟩
  filter_upwards [ball, center, unit] with i hi hcenter hu x hx
  refine L.includes_at i hi.1 hcenter ?_ hx.2
  exact (mem_ball.mp hx.1).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hu.1.le hu.2 le) hc.le)

theorem Layout.room_at_boundary (L : Layout C e r) {powers : Powers} {accuracy : Option ℕ}
    (bounds : L.Bounds (C.hitScale ρ) order powers accuracy)
    (center : ∀ᶠ i in atTop, L.assemble i (L.anchor i) = E.anchors.point i)
    (unit : ∀ᶠ i in atTop, 0 < C.hitScale ρ i ∧ C.hitScale ρ i ≤ 1) (le : powers.availableSource ≤ pw)
    (j : ℕ) : C.HitRoom (C.stage j) (C.stage_earlier j) ρ pw := by
  have final := L.cut_room bounds center unit le
  unfold Segment.HitRoom
  rw [funext (C.hitSlice_eq (C.stage_earlier j) (C.atBoundary j).sameFree)]
  exact (C.stage_earlier j).transported_ball (freeD := (C.atBoundary j).oldFree)
    (fun _ => rfl) unit final

theorem Segment.completed_initial {j : ℕ} (hj : j ≤ C.changes.length)
    (zero : C.structuralIndex j = 0)
    (fixed : ∀ᶠ a in atTop, ∀ i,
      C.atStart (E.anchors.point a) (Fin.natAdd I.n (C.retention.free i)) =
        X.anchors.point (C.index a) (Fin.natAdd X.n i))
    (data : D.recordOrder 0 = [] ∧ D.exogenousOrder 0 = List.ofFn C.retention.extra ∧
      D.powers 0 = Powers.start pw)
    (room : C.HitRoom (C.stage j) (C.stage_earlier j) ρ pw) :
    C.Completed j ρ order D := by
  let B := C.atBoundary j
  have same := C.sameInputs_initial hj zero
  have empty : B.shape = [] := List.length_eq_zero_iff.mp zero
  let L := B.unchangedLayout same empty
  apply (C.completed_iff_layout j fixed).mpr
  rw [zero, data.1, data.2.1, data.2.2]
  refine ⟨_, _, L, List.ofFn_zero, rfl, ?_⟩
  apply Layout.boundsAt.forward (accuracy := none)
  refine L.boundsAt_identity order (B.unchangedLayout_square same empty)
    (fixed.mono (C.assemble_atBoundary j L)) ?_
  unfold HitRoom at room
  rw [funext (C.hitSlice_eq (C.stage_earlier j) B.sameFree)] at room
  exact room

#print axioms Layout.cut_room
#print axioms Layout.room_at_boundary
#print axioms Segment.completed_initial

end Hilbert16.CleanRoom
