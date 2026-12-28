import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.PreparedBeforeData
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ReservedWindowPreparedRootRead
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.ScheduledCalibratedSeeds
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledWindowRecording
import Hilbert16.CleanRoom.Calculus.ScheduledWindowSampler
import Hilbert16.CleanRoom.Calculus.ScheduledWindowStore
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.TunedFreePath
import Hilbert16.CleanRoom.Calculus.WideFrame
import Hilbert16.CleanRoom.Calculus.WindowAngularControls
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawWindowLiftReference
import Hilbert16.CleanRoom.Tools.JointLawWindowReferenceService
import Hilbert16.RequestRooms.AngularRooms
/-! # Bounded sampled points of a scheduled datum

For the initial joinless demand fix a single answer and its
ordinary room. All later families entering the point test use the
orders and angular bounds of that answer. Its reserve is spent
before taking the prescribed lead.
Source: `03-separation.tex:91–112,142–172,1335–1354`,
`04-calculus.tex:42–77,735–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Filter Set Hilbert16.Blueprint Hilbert16.Separation Cleanup
open private ScheduledWindowRecording.castRate from Hilbert16.CleanRoom.Calculus.ScheduledWindowStore

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)}
  {growth : PacketRequest m n k b → ℝ} {D : PacketData C}

theorem CalibratedWindowSeeds.ofRateEq {plan : ∀ L, PlannedPacketRequest C L}
    {supply : PacketAvailability C plan} {old rate : ℝ} {R W : PacketRequest m n k b} {ι : Type}
    {A : ControlledPacketTests F b W ι} {marks : ι → Bool → Fin m → Tag} {width side : ℝ}
    {record : SelectedHistoryFamily supply rate R → Prop} (equal : rate = old)
    (sample : CalibratedWindowSeeds supply old V near growth A marks R width side
      (fun S => record (S.castRate equal.symm))) :
    CalibratedWindowSeeds supply rate V near growth A marks R width side record := by
  subst old
  exact sample

def ScheduledScalarData.JoinlessRecordings
    (P : ScheduledScalarData V.carrier C growth) (D : PacketData C) : Prop :=
  ∀ L : PacketRequest m n k b, L.retainedJoins = ∅ →
    ∃ (a : P.Answer) (area : Set (ComplexSpace n)) (depth : RayDepth V.chart) (jets : ℕ),
      L.Refines (P.working a) ∧ (P.working a).retainedJoins = ∅ ∧ 10 ≤ (P.admission a).taylorOrder ∧
      RealNeighbourhood V.chart area ∧ (P.admission a).ordinary.larger ⊆ area ∧
      WindowBackgroundsIn V.chart area V.order ∧
      WindowServesRoomsWith V.chart V.mark V.order V.power area depth jets (P.admission a) ∧
      ScheduledWindowRecording P area a (D.uniform_forward_anchors.certified (P.working a))

set_option maxHeartbeats 2600000 in
theorem ScheduledScalarData.JoinlessRecordings.bounded
    {P : ScheduledScalarData V.carrier C growth}
    (recordings : P.JoinlessRecordings D)
    (frame : D.carrier = V.carrier) (rate : D.uniform_forward_anchors.rateConstant = 2)
    (measured : D.uniform_forward_anchors.growthBound = growth) :
    CertifiedBoundedThrough D V.mark := by
  subst growth
  intro L joinless
  obtain ⟨a, area, depth, jets, paid, joins, ten, real, within, backgrounds, windows, registered⟩ :=
    recordings L joinless
  let R := P.admission a
  obtain ⟨lead, lead0, service⟩ := windows
  obtain ⟨side, serves⟩ := service R (PacketRequest.SameBeforeCeiling.refl _) (fun _ => le_rfl)
  obtain ⟨depthOrder, s, s0, _, reference⟩ :=
    exists_windowLiftReference_atService real D.regime R within (minimum := 0) lead0 serves backgrounds
  let record := D.uniform_forward_anchors.certified (P.working a)
  obtain ⟨pointOrder, lag, points⟩ := ScheduledWindowRecording.calibrated P a D.regime serves
    lead0 backgrounds within real ten (fun T => record (T.castRate rate.symm))
    (ScheduledWindowRecording.castRate rate.symm registered)
  refine ⟨P.working a, R.ordinary.smaller, max depthOrder pointOrder, side,
    fun j => R.maximumJoinEpsilon j / 4, s + lag, R.ordinary.smaller_open, R.ordinary.contains_germ,
    fun j => div_pos (R.maximumJoinEpsilon_positive j) four_pos, paid, joins, ?_⟩
  intro W jet taylor weight angles fit ι A marks controls held carried lifts
  rw [frame] at carried
  have angular : A.InAngularRooms := ⟨controls.angles, held.hard.side, held.hard.rooms⟩
  obtain ⟨B⟩ := reference A (V.carrier_carries.mp carried) ((le_max_left _ _).trans jet)
    ((le_max_left _ _).trans taylor) fit angular held.explicit held.floor
  exact CalibratedWindowSeeds.bounded (D := D) (CalibratedWindowSeeds.ofRateEq rate
    (points B fit weight (fun j => by linarith [angles j]) ((le_max_right _ _).trans jet)
      ((le_max_right _ _).trans taylor) held.buffers held.explicit marks lifts))

#print axioms ScheduledScalarData.JoinlessRecordings.bounded

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
