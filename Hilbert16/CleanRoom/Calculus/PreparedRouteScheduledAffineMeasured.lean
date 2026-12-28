import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.AffineAnswers
import Hilbert16.CleanRoom.AffineListed
import Hilbert16.CleanRoom.AffineServed
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineAnswers
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineControls
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineFamily
import Hilbert16.CleanRoom.Calculus.PreparedRouteScheduledAffineWindowService
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredRecord
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.Calculus.WindowRoomService
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAffineFrame
import Hilbert16.OrdinaryPacketPackages.Affine.Core
import Hilbert16.OrdinaryPacketPackages.Affine.LabelGrowth
import Hilbert16.OrdinaryPacketPackages.Affine.Requests
/-! # The common frame and measured precision on an affine chart -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Set Hilbert16.Blueprint Hilbert16.OrdinaryPacketPackages
open Hilbert16.CleanRoom.AffineListed Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b c : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C}
  {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} (L : Space n ≃L[ℝ] Space n)

/-- A single neighbourhood and a single cap still serve the affine
chart for every order and every permitted power.
Source: `04-calculus.tex:95–127,223–231,795–869`. -/
theorem affine_commonFrameRooms {area : Set (ComplexSpace n)} (rooms : CommonFrameRooms V area) :
    CommonFrameRooms (affineServedChart (c := c) L V) (complexAffineOrdinary b c L ⁻¹' area) := by
  obtain ⟨real, background, ray, cap, pos, through⟩ := rooms
  refine ⟨realNeighbourhood_affine L real, fun J => windowBackgroundsIn_affine L (background J),
    affineDepth L ray, cap, pos, fun B => ?_⟩
  obtain ⟨jets, serve⟩ := through B
  exact ⟨jets, fun p low high Q jet taylor below =>
    windowServesRoomsWith_affine L (W := Q) (serve p low high (pushRequest b c L Q) jet taylor below)⟩

/-- An affine change carries the full power of the chart to its
pulled chart. For each numerical family we use the transformed
quantitative bounds with the original precision.
Source: `04-calculus.tex:95–127,407–429`. -/
theorem affine_fullFloor (S : PreparedListAnswerData V Y G) (short : S.ShortWindows)
    {a : S.Answer} {part : Set (Fin v)} {r : ℝ} {pos : 0 < r}
    (paid : S.FullFloor a part r pos) :
    (affinePreparedAnswerData (c := c) L S short).FullFloor a part r pos := by
  intro family
  exact affine_repliesAtControls (c := c) L S short (family := family)
    (controls := ⟨r, pos, V.power, V.room, le_rfl⟩) (paid (affineFamilyBounds b c L family))

/-- Both the initial and later classes use the original measured
answer at the pushed finite request. The lift leaves each item owner
and transition unchanged.
Source: `04-calculus.tex:34–77,95–127,223–241,407–429`. -/
theorem affine_uniformFloors (S : PreparedListAnswerData V Y G) (short : S.ShortWindows)
    (measured : S.UniformFloors) :
    (affinePreparedAnswerData (c := c) L S short).UniformFloors where
  initial R := by
    obtain ⟨old, r, pos, choose⟩ := measured.initial (pushRequest b c L R)
    refine ⟨affineScheduledInitialClass L S short old, r, pos, ?_⟩
    intro Q same below
    obtain ⟨a, W, on, common, advances, joins, fits, jets, taylor, model, reserve, floor⟩ :=
      choose (pushRequest b c L Q) (sameBeforeCeiling_push L same) below
    exact ⟨a, pullRequest b c L W, on, fun e => congrArg (pullRequest b c L) (common e),
      later_pull_push L advances, joins, preimage_mono fits, jets, taylor, sameBeforeCeiling_pull L model,
      reserve, fun _ => affine_fullFloor (c := c) L S short (floor False.elim)⟩
  later a part some on R₀ T := by
    obtain ⟨bound, r, pos, serve⟩ := measured.later a part some on (liftList L (S.working a) R₀) T
    refine ⟨bound, r, pos, fun R joins items jet taylor advance covered prefixes => ?_⟩
    obtain ⟨next, ⟨onNext, paid, nextJoins, keep⟩, floor, bounded, reserve⟩ := serve
      (liftList L (S.working a) R) joins
      (fun e he => congrArg (liftRequest L ((S.working a).items e)) (items e he))
      jet taylor (fun e he => later_lift L (W₀ := (S.working a).member e) (advance e he))
      (fun e he => ⟨(covered e he).labels, (covered e he).uses, (covered e he).normalizations,
        (covered e he).transitions, (covered e he).earlierTransitions⟩)
      (fun e he j hj => prefixes e he j hj)
    refine ⟨next, ⟨onNext, fun e he => ⟨pays_lift L (W₀ := (S.working a).member e)
      (R := R.member e) (paid e he).1, later_pull L (paid e he).2⟩, nextJoins, ?_⟩,
      affine_fullFloor (c := c) L S short floor, bounded, reserve⟩
    intro fit
    obtain ⟨hl, hf⟩ := keep (fun e he => fits_lift L (W₀ := (S.working a).member e) (fit e he))
    exact ⟨larger_lift L (O := R.controls.ordinary) hl,
      fun e he => fits_pull L (W₀ := (S.working a).member e) (O := R.controls.ordinary) (hf e he)⟩

/-- The measured precision, growth classes and common rooms are
transported on the very same list of transformed members.
Source: `04-calculus.tex:95–127,223–241,1077–1087`. -/
theorem MeasuredOn.affine (measured : MeasuredOn V Y) :
    MeasuredOn (affineServedChart (c := c) L V) (fun e => affineFrameAtom L (Y e)) := by
  obtain ⟨⟨area, rooms⟩, growth, shape, answers, short, full⟩ := measured
  exact ⟨⟨_, affine_commonFrameRooms (c := c) L rooms⟩, _, pulledGrowth_shape L shape,
    affinePreparedAnswerData (c := c) L answers short,
    affinePreparedAnswerData_short (c := c) L answers short,
    affine_uniformFloors (c := c) L answers short full⟩

#print axioms affine_commonFrameRooms
#print axioms affine_fullFloor
#print axioms affine_uniformFloors
#print axioms MeasuredOn.affine

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
