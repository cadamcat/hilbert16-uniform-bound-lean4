import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularPreparedCutoffLater
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.ReservedPreparedWordValues
import Hilbert16.CleanRoom.Calculus.ReservedRetainedNativeFrame
import Hilbert16.CleanRoom.Calculus.ReservedWindowPhaseSelection
import Hilbert16.CleanRoom.Calculus.RetainedWordListReframe
import Hilbert16.CleanRoom.Calculus.RoomService
import Hilbert16.CleanRoom.Calculus.SelectedPreparedListReframe
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.ServedRestrict
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendRequests
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Cutoff sources on the fitted native word frame

The restriction, phase word and earlier admission leave the selected
answer's original source terms on the same working family.
Source: 03-separation.tex:91–112,1236–1299;
04-calculus.tex:42–77,223–241,356–402,795–817.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft

open Set Hilbert16.Blueprint Cleanup

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier C}
  {growth : PacketRequest m n k b → ℝ}
  {V : ServedChart C} {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  {near : Set (ComplexSpace n)}

theorem PreparedScalarAnswers.PreciseAtWithCutoffs.withReserveFloor
    {P : PreparedScalarAnswers carrier Out growth} {a : P.Answer}
    {angles : Fin m → ℝ} {source join : ℝ} (precise : P.PreciseAtWithCutoffs a angles source join) (floor : ℝ) :
    P.withReserveFloor.PreciseAtWithCutoffs (a, floor) angles source join := by
  intro ι B rooms carried fixed seeds
  let fit := replyReferenceRequest_mono (P.working a) (P.reserve_nonnegative a)
    (le_max_left (P.reserve a) floor)
  let earlier := B.weaken fit rfl
  have same : P.reading a earlier = P.withReserveFloor.reading (a, floor) B :=
    family_weaken_trans B (refines_replyReference (P.working a) (P.reserve_nonnegative a)) fit rfl rfl
  have read (A : ControlledPacketTests F b (P.working a) ι) (eq : P.reading a earlier = A)
      (seed : ∀ i, PacketFlagEvaluation Out (A.test i)) :
      ScalarReplyWithCutoffs A (P.cuts a) seed growth source join := by
    subst A
    exact precise ι earlier (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) rooms)
      (CarriedFamily.weaken carried fit (fun _ => rfl)) fixed seed
  exact read _ same seeds

private theorem cutoffAnswers_congr {X X' : FamilyCarrier C}
    {P : PreparedScalarAnswers X Out growth} {P' : PreparedScalarAnswers X' Out growth}
    (carriers : X = X') (same : HEq P P')
    (cutoffs : ∀ a angles, P.PreciseAtWithCutoffs a angles 0 0) :
    ∀ a angles, P'.PreciseAtWithCutoffs a angles 0 0 := by
  subst X'
  cases eq_of_heq same
  exact cutoffs

/-- All answers of the fitted frame read the cutoff sources of the
actual selected list occurrence. -/
theorem PreparedListAnswers.fittedFrame_cutoffs (S : PreparedListAnswers V L G)
    (shape : ∀ i R Q, R.SameGrowthShape Q → G i R = G i Q) (e : Fin v)
    (cut : PacketRestriction C (L e).core) (free : (L e).core.freeDomain = C.freeDomain)
    (service : RoomService (V.restrict cut) near) (P : PreparedWindowWordFrame (L e).core (G e))
    (chart : P.chart = V.restrict cut)
    (answers : HEq P.answers ((((S.onRestrictedBase cut free).scalar shape
      (X := (V.restrict cut).carrier) rfl e).below (service.ceiling 0)).withReservedPhaseWord).withReserveFloor) :
    ∀ a angles, P.answers.PreciseAtWithCutoffs a angles 0 0 := by
  apply cutoffAnswers_congr (congrArg ServedChart.carrier chart.symm) answers.symm
  intro a angles
  let list := S.onRestrictedBase cut free
  let scalar := list.scalar shape (X := (V.restrict cut).carrier) rfl e
  let selected := (scalar.below (service.ceiling 0)).withReservedPhaseWord
  let answer : selected.Answer := a.1
  have paid : selected.PreciseAtWithCutoffs answer angles 0 0 :=
    list.scalar_cutoffs shape e answer.val.val angles
  exact paid.withReserveFloor a.2

#print axioms PreparedScalarAnswers.PreciseAtWithCutoffs.withReserveFloor
#print axioms PreparedListAnswers.fittedFrame_cutoffs

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft
