import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.OrdinaryPacketPackages.Coordinate.Core
import Hilbert16.OrdinaryPacketPackages.Coordinate.Data
import Hilbert16.OrdinaryPacketPackages.Coordinate.Map
import Hilbert16.OrdinaryPacketPackages.Coordinate.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.CoordinateStartRestrictionTransport.Test
set_option autoImplicit false
noncomputable section

namespace Hilbert16.OrdinaryPacketPackages.CoordinateStartRestrictionTransport

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  (P : RealPacketField Tag F n b) (j : Fin n)
  {R B : PacketRequest m n k b}
  (S : SelectedHistoryFamily (coordinateAvailability P j)
    P.data.uniform_forward_anchors.rateConstant R)
  (A : SelectedHistoryFamily P.data.availability P.data.uniform_forward_anchors.rateConstant B)
  (himage : A.ImageAlong OverlayHistory.baseHistory S)

include P j S A himage

/-- An overlay family's common request refines the certified source request. -/
theorem image_refines (q : ℕ) : R.Refines B := by
  let h := S.history q
  have hb : (P.data.availability.state h.baseHistory).request = B := by
    rw [himage.1 q]
    exact A.request q
  have hr : h.workingRequest = R := S.request q
  rw [← hr, ← hb]
  exact h.workingRequest_refines_base (fun R =>
    (coordinateMap P j).refines (coordinatePreplan P j R).working)

/-- Overlaying a source request retains its backstep. -/
theorem image_backstep : R.backstep = B.backstep := by
  have h := congrArg PacketRequest.backstep (S.request 0)
  change (P.data.availability.state (S.history 0).baseHistory).request.backstep = R.backstep at h
  rw [himage.1 0, A.request 0] at h
  exact h.symm

/-- The output test is the literal weakening of its certified source test. -/
theorem image_test (q : ℕ) :
    S.family.test q = (A.family.test q).weaken (image_refines P j S A himage q) := by
  let h := S.history q
  have hb : (P.data.availability.state h.baseHistory).request = B := by
    rw [himage.1 q]
    exact A.request q
  have ht : HEq ((P.data.availability.state h.baseHistory).family.test ())
      (A.family.test q) := by
    rw [himage.1 q]
    exact A.tests q
  exact eq_of_heq ((S.tests q).symm.trans (PacketTest.weaken_heq hb (S.request q) ht
    (h.workingRequest_refines_base (fun R =>
      (coordinateMap P j).refines (coordinatePreplan P j R).working))
    (image_refines P j S A himage q)))

/-- Changing the source history at the same source request keeps the overlay request. -/
def cutHistory
    (A' : SelectedHistoryFamily P.data.availability P.data.uniform_forward_anchors.rateConstant B)
    (q : ℕ) : (coordinateAvailability P j).History where
  request := (S.history q).request
  baseHistory := A'.history q
  prep_refines := by
    rw [A'.request q, ← A.request q, ← himage.1 q]
    exact (S.history q).prep_refines
  joins_eq := by
    rw [A'.request q, ← A.request q, ← himage.1 q]
    exact (S.history q).joins_eq

theorem cutHistory_request
    (A' : SelectedHistoryFamily P.data.availability P.data.uniform_forward_anchors.rateConstant B)
    (q : ℕ) :
    ((coordinateAvailability P j).state (cutHistory P j S A himage A' q)).request = R := by
  change (coordinatePreplan P j (S.history q).request).working.overlay
    (P.data.availability.state (A'.history q)).request = R
  rw [A'.request q, ← A.request q, ← himage.1 q]
  exact S.request q

theorem cutHistory_test
    (A' : SelectedHistoryFamily P.data.availability P.data.uniform_forward_anchors.rateConstant B)
    (q : ℕ) :
    HEq (((coordinateAvailability P j).state (cutHistory P j S A himage A' q)).family.test ())
      ((A'.family.test q).weaken (image_refines P j S A himage q)) := by
  exact PacketTest.weaken_heq (A'.request q) (cutHistory_request P j S A himage A' q)
    (A'.tests q)
    ((cutHistory P j S A himage A' q).workingRequest_refines_base (fun R =>
      (coordinateMap P j).refines (coordinatePreplan P j R).working))
    (image_refines P j S A himage q)

end Hilbert16.OrdinaryPacketPackages.CoordinateStartRestrictionTransport
