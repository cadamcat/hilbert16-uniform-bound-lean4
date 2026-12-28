import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawRealWindowLift
import Hilbert16.CleanRoom.Tools.JointLawScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawWindowCertifiedHistories
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.CleanRoom.Tools.JointLawWindowReferenceService
import Hilbert16.RequestRooms.AngularRooms
/-! # The bounded point lift at the selected working answer -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint

variable {Tag T₀ : Type} {m n n₀ k : ℕ} {F : FlagSignature m k} {b : Space n} {b₀ : Space n₀}
  {C : PacketCore Tag F n b} {C₀ : PacketCore T₀ F n₀ b₀} {V : ServedChart C}
  {near : Set (ComplexSpace n)} {growth : PacketRequest m n k b → ℝ}

/-- The window service of the actual working request supplies its bounded
point lift. The reading width, angles and orders are fixed with the
answer before the carried family and its cofinal points.
Source: `03-separation.tex:91–112,142–172,1211–1299,1335–1392`;
`04-calculus.tex:46–77,695–817`. -/
theorem windowTrackedLiftAlong_of_frameService_withGeometry (P : OwnAnswers V growth) (a : P.answers.Answer)
    (regime : PacketRegimeWitness C₀) {depth : RayDepth V.chart} {side lead : ℝ} {jets : ℕ}
    (service : WindowServesRoomsAt V.chart V.mark V.order V.power near depth jets (P.answers.working a) side lead)
    (lead0 : 0 ≤ lead) (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (within : (P.answers.working a).ordinary.larger ⊆ near) (room : RealNeighbourhood V.chart near)
    (outputTaylor : 10 ≤ (P.answers.working a).taylorOrder) : WindowTrackedLiftAlongWithGeometry P near a := by
  let R := P.answers.working a
  obtain ⟨depthOrder, s, s0, _, reference⟩ :=
    exists_windowLiftReference_atService room regime R within (minimum := 0) lead0 service backgrounds
  obtain ⟨pointOrder, Dfix, points⟩ :=
    exists_windowTrackedPoints_along_realPool_withGeometry P a regime service lead0 backgrounds within room outputTaylor
  refine ⟨max depthOrder pointOrder, side, fun j => R.maximumJoinEpsilon j / 4, s + Dfix,
    fun j => div_pos (R.maximumJoinEpsilon_positive j) four_pos, ?_⟩
  intro W jet taylor weight angles fit ι A lift controls held carried marks
  let old := V.carrier_carries.mp carried
  have angular : A.InAngularRooms := ⟨controls.angles, held.hard.side, held.hard.rooms⟩
  obtain ⟨B⟩ := reference A old ((le_max_left _ _).trans jet) ((le_max_left _ _).trans taylor)
    fit angular held.explicit held.floor
  exact points B fit weight (fun j => by linarith [angles j]) ((le_max_right _ _).trans jet)
    ((le_max_right _ _).trans taylor) held.buffers held.explicit lift marks

/-- The same framed lift with a lead fixed along each subsequence. -/
theorem windowTrackedLiftThrough_of_frameService_withGeometry (P : OwnAnswers V growth) (a : P.answers.Answer)
    (regime : PacketRegimeWitness C₀) {depth : RayDepth V.chart} {side lead : ℝ} {jets : ℕ}
    (service : WindowServesRoomsAt V.chart V.mark V.order V.power near depth jets (P.answers.working a) side lead)
    (lead0 : 0 ≤ lead) (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (within : (P.answers.working a).ordinary.larger ⊆ near) (room : RealNeighbourhood V.chart near)
    (outputTaylor : 10 ≤ (P.answers.working a).taylorOrder) : WindowTrackedLiftThroughWithGeometry P near a :=
  WindowTrackedLiftAlongWithGeometry.fixed P near a
    (windowTrackedLiftAlong_of_frameService_withGeometry P a regime service lead0 backgrounds within room outputTaylor)

/-- The selected frame lift with its original comparison conclusions. -/
theorem windowTrackedLiftThrough_of_frameService (P : OwnAnswers V growth) (a : P.answers.Answer)
    (regime : PacketRegimeWitness C₀) {depth : RayDepth V.chart} {side lead : ℝ} {jets : ℕ}
    (service : WindowServesRoomsAt V.chart V.mark V.order V.power near depth jets (P.answers.working a) side lead)
    (lead0 : 0 ≤ lead) (backgrounds : WindowBackgroundsIn V.chart near V.order)
    (within : (P.answers.working a).ordinary.larger ⊆ near) (room : RealNeighbourhood V.chart near)
    (outputTaylor : 10 ≤ (P.answers.working a).taylorOrder) : WindowTrackedLiftThrough P near a :=
  WindowTrackedLiftThroughWithGeometry.forget P near a
    (windowTrackedLiftThrough_of_frameService_withGeometry P a regime service lead0 backgrounds within room outputTaylor)

#print axioms windowTrackedLiftAlong_of_frameService_withGeometry
#print axioms windowTrackedLiftThrough_of_frameService_withGeometry
#print axioms windowTrackedLiftThrough_of_frameService

end Hilbert16.CleanRoom.JointGrowth
