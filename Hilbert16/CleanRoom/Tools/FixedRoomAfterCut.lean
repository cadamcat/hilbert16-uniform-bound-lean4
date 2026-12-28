import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.FrozenInto
import Hilbert16.CleanRoom.History
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.ReadingSelection
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.ReplaySlots
import Hilbert16.CleanRoom.Room
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StableAdjustment
import Hilbert16.CleanRoom.Store
import Hilbert16.CleanRoom.StoreAnchors
import Hilbert16.CleanRoom.Tools.RoomAcrossLift
import Hilbert16.CleanRoom.Tools.RoomAcrossOfSlice
import Hilbert16.CleanRoom.Tools.RootReadingCut
/-! # The fixed original free slice of the selected member

A cut retaining a fixed neighborhood keeps the fixed original free slice.
The next lift reads that slice at the power of its chosen lower profile.
Source: 05-elimination.tex:495–506,624–626.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}

theorem Endpoint.selectedCut_fixed_room_of_near {E : Endpoint source} {s : ℕ → ℕ} (hs : StrictMono s)
    {U : Set (Space E.n)} {W : Set (Space E.k)} (cut : Stage.cuttable E.slots U W)
    (points : ∀ a, E.anchors.point (s a) ∈ productSet U W) {ε : ℝ} (hε : 0 < ε)
    (near : ∀ᶠ a in atTop, ∀ x ∈ E.field.core.realDomain,
      dist x (E.anchors.point (s a)) < ε → x ∈ productSet U W)
    (before : RoomIn E.anchors.point (fun _ => 1) 0 (frozenSlice E.oldFree E.anchors.point)
      E.field.core.realDomain) :
    let E' := (E.selectedCut hs cut points).endpoint
    RoomIn E'.anchors.point (fun _ => 1) 0 (frozenSlice E'.oldFree E'.anchors.point)
      E'.field.core.realDomain := by
  let R := E.readingSegment hs cut points
  let E' := (E.selectedCut hs cut points).endpoint
  have free (j : Fin k) : E'.oldFree j = E.oldFree j := (R.retained_original j).symm
  obtain ⟨c,hc,room⟩ := before.reindex hs.tendsto_atTop
  refine ⟨min c ε, lt_min hc hε, ?_⟩
  filter_upwards [room, near] with a old kept x hx
  have small : dist x (E.anchors.point (s a)) < min c ε := by
    have d := mem_ball.mp hx.1
    change dist x (E.anchors.point (s a)) < min c ε * (1 : ℝ) ^ 0 at d
    rwa [pow_zero, mul_one] at d
  change x ∈ productSet U W
  refine kept x (old ⟨mem_ball.mpr ?_, ?_⟩) (small.trans_le (min_le_right _ _))
  · change dist x (E.anchors.point (s a)) < c * (1 : ℝ) ^ 0
    rw [pow_zero, mul_one]
    exact small.trans_le (min_le_left _ _)
  · intro j
    rw [← free j]
    exact hx.2 j

namespace LiftRequest

variable {X I Y J D : Endpoint source} {C : Segment Y J D} {L : Layout C e r}
  {R : LiftRequest X I L} {w : ℕ → ℝ}

/-- The fixed room of the actual lower member supplies its selected source
slice at every power of the lower reference width. -/
theorem lowerRoomAcross_root_of_fixed_room (hits : C.Hits)
    (room : RoomIn D.anchors.point (fun _ => 1) 0 (frozenSlice D.oldFree D.anchors.point)
      D.field.core.realDomain)
    (unit : ∀ᶠ i in atTop, 0 < w i ∧ w i ≤ 1) (π : ℕ) :
    R.LowerRoomAcross X.oldFree w π := by
  obtain ⟨_, oldFree⟩ := R.center.2.2.2.1.oldFree
  have same (j : Fin k) : Fin.cast R.center.2.1 (X.oldFree j) = Y.oldFree j := oldFree j
  have held : (fun j => C.oldFree (Fin.cast R.center.2.1 (X.oldFree j))) = D.oldFree :=
    funext fun j => (congrArg C.oldFree (same j)).trans (C.retained_original j)
  refine ⟨L.roomAcross_of_roomIn hits ?_ (unit.mono fun _ h => h.1)⟩
  rw [held]
  exact room.of_fixed (unit.mono fun _ h => ⟨h.1.le, h.2⟩) (fun _ _ h => h)

end LiftRequest

#print axioms Endpoint.selectedCut_fixed_room_of_near
#print axioms LiftRequest.lowerRoomAcross_root_of_fixed_room

end Hilbert16.CleanRoom
