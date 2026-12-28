import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedRealPool
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.CertifiedThrough
import Hilbert16.CleanRoom.Calculus.PreparedWindowAdmission
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.ReservedWindowWorkingSeed
import Hilbert16.CleanRoom.Calculus.SingleTrackedStrip
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.Calculus.WindowTrackedPaths
import Hilbert16.CleanRoom.ListedLawDefs.ChartFrame
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.RequestRooms.AngularRooms
/-! # Marked seed families at one selected window

The selected admission pays the bounded trial at its own order and
ordinary room. It preserves the exact histories, angles, point values
and marks at the prescribed working distance.
Source: 03-separation.tex:91–112,142–172,1335–1392;
04-calculus.tex:42–77,735–817.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀}
  {V : ServedChart C} {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

set_option maxHeartbeats 6500000 in
/-- Only the reading answer's bounded service and the exact history
store enter the construction of its cofinal marked seeds. -/
theorem cofinalWindowSeedsWithControls_withRecording
    (P : PreparedScalarAnswers V.carrier C growth)
    {plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R}
    {availability : PacketAvailability C plan}
    (a : P.Answer) (regime : PacketRegimeWitness C₀)
    {depth : RayDepth V.chart} {side lead : ℝ} {jets : ℕ}
    (service : WindowServesRoomsAt V.chart V.mark V.order V.power near depth jets (P.admission a) side lead)
    (lead0 : 0 ≤ lead) (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (roomWithin : (P.admission a).ordinary.larger ⊆ near) (realRoom : RealNeighbourhood V.chart near)
    (outputTaylor : 10 ≤ (P.admission a).taylorOrder)
    (record : SelectedHistoryFamily availability 2 (P.working a) → Prop)
    (register : PreparedWindowRecording P near a record) :
    ∃ (need : ℕ) (Dfix : ℝ),
      ∀ {W : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b W ι} {carried : V.Carries A}
        {s : ℝ} {s0 : 0 < s}, WindowLiftReference depth A carried s0 →
        W.ordinary.larger ⊆ (P.admission a).ordinary.smaller → side ≤ W.minimumSideWeight →
        (∀ j, 4 * W.maximumJoinEpsilon j ≤ (P.admission a).maximumJoinEpsilon j) →
        need ≤ W.jetOrder → need ≤ W.taylorOrder → (∀ i, (A.test i).geometry.bufferPower ≤ 8) →
        (∀ i, ExplicitPath (A.test i).path ((A.test i).workingAnchor - W.backstep)) →
        ∀ marks : ι → Bool → Fin m → Tag, (∀ i, marks i = V.mark (A.test i).path.freeLog) →
        CofinalWindowSeedsWithControls availability 2 V near growth A marks (P.working a) (s + Dfix) side record := by
  obtain ⟨need, Dfix, make⟩ :=
    exists_controlledWindowSeeds_along_realPool_withRecording P regime a record register service lead0 backgrounds
      roomWithin realRoom outputTaylor
  refine ⟨need, Dfix, fun {_W} {_ι} {_A} {_carried} {_s} {_s0} reference fit weight angle jets taylor
    buffer explicit marks lifts => ?_⟩
  obtain ⟨bound, _, _, points⟩ := make reference fit weight angle jets taylor buffer explicit marks lifts
  refine ⟨bound, fun Lc sign j i z room height underSide past far => ?_⟩
  obtain ⟨ψ, S, mono, exactS, _, clock, stored, _, tracked, _, _, localHeld, withinBound, controls, behind, _, read, _⟩ :=
    points Lc sign j i z room height underSide past far
  obtain ⟨O, box, strip⟩ := localHeld.trackedWindow
  have within : box ⊆ (P.working a).ordinary.larger := strip.inside
  let enlarged : WindowTrackedPath V near S.family O box :=
    ⟨{ strip.toWindowTrackedPathRays with inside := within.trans roomWithin }, strip.explicit⟩
  have geometry : PreparedWindowSeedControls V near S.family side :=
    ⟨fun q => (controls q).1, fun q => (controls q).2.1, fun q => (controls q).2.2, O, box, enlarged, within⟩
  exact ⟨ψ, S, mono, exactS, clock, tracked, geometry, withinBound, behind, read, stored⟩

#print axioms cofinalWindowSeedsWithControls_withRecording

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
