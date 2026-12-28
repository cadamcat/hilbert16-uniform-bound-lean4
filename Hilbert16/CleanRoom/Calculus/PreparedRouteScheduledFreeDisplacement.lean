import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Positive.PacketFreeInput
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledChronology
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoom
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledFreeRoomHistory
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetentionCore
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdjustment
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestAdmittedCorrection
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestCorrectionLift
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledRetestFreeComponent
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Root
/-! # Admission of the lifted changes of inserted free inputs -/

set_option autoImplicit false
noncomputable section

variable [Hilbert16.CleanRoom.ScheduledRecords]

namespace Hilbert16.CleanRoom.ScheduledPreparedRetention

open Filter Set Metric Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open scoped Topology

variable {T : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {P : RealPacketField T F n b} {A : PacketRegimeWitness P.core}
  {source : RootCertificate P A} {E D : ScheduledPreparedEndpoint source}
  (p : ScheduledPreparedRetention E D) {sub : ℕ → ℕ} {compare : Fin (E.d + 1) → Prop}

/-- A common radius in the inserted coordinates gives one connected
open component containing the whole slice even when the radii of the
other free inputs shrink along the sequence.
Source: `05-elimination.tex:84–98,387–400,495–506`. -/
theorem connected_free_slice (same : p.SameStage sub compare)
    (old : FreeRoomAt (E.slots 0).core E.anchors E.oldFree)
    (new : FreeRoomAt (D.slots 0).core D.anchors D.oldFree) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop, ∀ z : Space D.k,
      dist z (D.field.freeInput (D.anchors.point a)) < r →
      (∀ j, z (D.oldFree j) = D.field.freeInput (D.anchors.point a) (D.oldFree j)) →
      z ∈ connectedComponentIn p.freeDomain (D.field.freeInput (D.anchors.point a)) := by
  obtain ⟨r, hr, lower⟩ := old
  obtain ⟨s, hs, upper⟩ := new
  refine ⟨min r s, lt_min hr hs, ?_⟩
  filter_upwards [same.anchors, same.strict.tendsto_atTop.eventually lower, upper] with a hit low high
  let y := D.field.freeInput (D.anchors.point a)
  let slice := ball y (min r s) ∩ {v : Space D.k | ∀ j, v (D.oldFree j) = y (D.oldFree j)}
  have here : y ∈ slice := ⟨mem_ball_self (lt_min hr hs), fun _ => rfl⟩
  have convex : Convex ℝ slice := by
    apply (convex_ball _ _).inter
    intro x hx z hz c d hc hd sum j
    change c * x (D.oldFree j) + d * z (D.oldFree j) = y (D.oldFree j)
    rw [hx j, hz j, ← add_mul, sum, one_mul]
  have atOld (i : Fin E.k) : y (p.free i) = E.anchors.point (sub a) (Fin.natAdd E.n i) := by
    have read := congrFun hit (Fin.natAdd E.n i)
    simp only [project, Fin.append_right] at read
    exact read
  have legal : slice ⊆ p.freeDomain := by
    intro z hz
    obtain ⟨near, small⟩ := lt_min_iff.mp (mem_ball.mp hz.1)
    refine ⟨high z small hz.2, low (z ∘ p.free) ?_ ?_⟩
    · apply (dist_pi_lt_iff hr).mpr
      intro i
      change dist (z (p.free i)) (E.anchors.point (sub a) (Fin.natAdd E.n i)) < r
      rw [← atOld]
      exact (dist_le_pi_dist z y (p.free i)).trans_lt near
    · intro i
      change z (p.free (E.oldFree i)) = _
      rw [← atOld, p.originalFree i]
      exact hz.2 i
  exact fun z near fixed => convex.isPreconnected.subset_connectedComponentIn here legal ⟨near, fixed⟩

/-- All sufficiently late lifted corrections fixing the original
coordinates fit the common component. The earlier inserted free
inputs may move by any increments tending to zero.
Source: `04-calculus.tex:1121–1133`, `05-elimination.tex:233–269,387–400`. -/
theorem correctionRoom_of_free_rooms (same : p.SameStage sub compare)
    (old : FreeRoomAt (E.slots 0).core E.anchors E.oldFree)
    (new : FreeRoomAt (D.slots 0).core D.anchors D.oldFree)
    (offset : ℕ → Space (E.n + E.k)) (small : Tendsto offset atTop (𝓝 0))
    (fixed : ∀ a i, offset a (Fin.natAdd E.n (E.oldFree i)) = 0) :
    p.CorrectionRoom (fun a => D.anchors.point a + p.liftCorrection (offset (sub a))) := by
  apply p.correctionRoom_of_component same
  obtain ⟨r, hr, slice⟩ := p.connected_free_slice same old new
  have bound : Tendsto (fun a => packetFreeInput (offset (sub a))) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact tendsto_pi_nhds.mp (small.comp same.strict.tendsto_atTop) (Fin.natAdd E.n j)
  filter_upwards [slice, bound.eventually (ball_mem_nhds _ hr)] with a room near
  refine room _ ((p.free_displacement_le _ _).trans_lt (mem_ball_zero_iff.mp near)) ?_
  intro i
  exact add_eq_left.mpr (p.liftCorrection_fixedOriginal _ (fixed _) i)

#print axioms connected_free_slice
#print axioms correctionRoom_of_free_rooms

end Hilbert16.CleanRoom.ScheduledPreparedRetention
