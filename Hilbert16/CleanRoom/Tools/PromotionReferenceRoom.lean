import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.QuantitativeInverse.NumericalWidth
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Chronology
import Hilbert16.CleanRoom.Conditioning
import Hilbert16.CleanRoom.CutRoom
import Hilbert16.CleanRoom.Endpoint
import Hilbert16.CleanRoom.LiftInputs
import Hilbert16.CleanRoom.Recursion
import Hilbert16.CleanRoom.RegionCalculus
import Hilbert16.CleanRoom.Retest
import Hilbert16.CleanRoom.Root
import Hilbert16.CleanRoom.Segment
import Hilbert16.CleanRoom.StartRoomTransfer
import Hilbert16.CleanRoom.Tools.PromotionCalibratedStart
import Hilbert16.CleanRoom.Tools.PromotionReferenceAlignment
import Hilbert16.CleanRoom.TrackAmbientHit
/-! # The power room at the selected physical reference

The reference and the corrected measured hit share the original
free coordinates. A displacement of higher power than the
fixed source radius gives the same power room about the selected
physical references. Source: `05-elimination.tex:383–401,649–673,847–861`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom
open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped Topology

/-- An error smaller than the prescribed power radius permits
recentering the retained-free ball at the original reference. -/
theorem RoomIn.recenter_power {n k l pw accuracy : ℕ} {x y : ℕ → Space (n+k)}
    {free : Fin l → Fin k} {ρ : ℕ → ℝ} {D : Set (Space (n+k))}
    (room : RoomIn x ρ pw (frozenSlice free x) D)
    (fixed : ∀ᶠ a in atTop, y a ∈ frozenSlice free x a)
    (distance : ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop, dist (y a) (x a) ≤ K * ρ a ^ accuracy)
    (pos : ∀ a, 0 < ρ a) (lim : Tendsto ρ atTop (𝓝 0)) (large : pw < accuracy) :
    RoomIn y ρ pw (frozenSlice free y) D := by
  obtain ⟨c,hc,inside⟩ := room
  obtain ⟨K,hK,err⟩ := distance
  have decay : Tendsto (fun a => K * ρ a ^ (accuracy-pw)) atTop (𝓝 0) := by
    simpa only [zero_pow (by omega : accuracy-pw ≠ 0),mul_zero] using
      (lim.pow (accuracy-pw)).const_mul K
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [inside,fixed,err,decay.eventually (gt_mem_nhds (half_pos hc))] with a ha hf he hd z hz
  have distBound : dist (y a) (x a) < (c/2) * ρ a^pw := by
    calc
      _ ≤ K * ρ a^accuracy := he
      _ = (K * ρ a^(accuracy-pw))*ρ a^pw := by rw [mul_assoc,← pow_add]; congr 2; omega
      _ < _ := mul_lt_mul_of_pos_right hd (pow_pos (pos a) _)
  apply ha
  refine ⟨mem_ball.mpr ?_,?_⟩
  · have near := mem_ball.mp hz.1
    calc
      dist z (x a) ≤ dist z (y a) + dist (y a) (x a) := dist_triangle _ _ _
      _ < (c/2)*ρ a^pw + (c/2)*ρ a^pw := add_lt_add near distBound
      _ = c*ρ a^pw := by ring
  · intro j
    exact (hz.2 j).trans (hf j)

/-- The selected reference room is read in its exact physical
width from the already chosen bound and measured record accuracy. -/
theorem LiftRequest.reference_room_of_bounds
    {T : Type} {m n k e r : ℕ} {F : FlagSignature m k} {b : Space n}
    {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core} {source : RootCertificate P A}
    {X I Y J E : Endpoint source} {C : Segment Y J E} {L : Layout C e r} (R : LiftRequest X I L)
    (hits : C.Hits) (kept : L.ExogenousAnchorsKept) (ref : NumericalWidth)
    {pw order precision : ℕ} {powers : Powers}
    (bounds : L.Bounds ref.value order powers none) (hpw : powers.availableSource ≤ pw)
    (far : pw < precision)
    (error : L.RecordError ref.value (fun a j => J.anchors.point (J.indexAt E C.earlier a) (L.records j)) precision) :
    RoomIn (I.anchors.point ∘ R.referenceIndex) ref.value pw
      (frozenSlice R.retention.free (I.anchors.point ∘ R.referenceIndex)) I.field.core.realDomain := by
  have room := R.ambientHit_room hits bounds (Eventually.of_forall fun a => ⟨ref.positive a,ref.small a⟩) hpw
  have same := R.ambientHit_fixed_reference_free hits
  have fixed : ∀ᶠ a in atTop, (I.anchors.point ∘ R.referenceIndex) a ∈ frozenSlice R.retention.free R.ambientHit a := by
    filter_upwards [same] with a ha j
    exact (ha j).symm
  obtain ⟨K,hK,err⟩ := R.ambientHit_error_of_exogenous_kept hits kept error
  have distance : ∃ K : ℝ, 0 < K ∧ ∀ᶠ a in atTop,
      dist ((I.anchors.point ∘ R.referenceIndex) a) (R.ambientHit a) ≤ K * ref.value a^precision :=
    ⟨K,hK,err.mono fun a h => by rw [dist_comm]; exact h⟩
  exact room.recenter_power fixed distance ref.positive ref.tends_zero far

#print axioms RoomIn.recenter_power
#print axioms LiftRequest.reference_room_of_bounds

end Hilbert16.CleanRoom
