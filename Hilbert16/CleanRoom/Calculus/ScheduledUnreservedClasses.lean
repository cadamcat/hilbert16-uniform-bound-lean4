import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.PreparedSelectedList
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleControls
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedLaterOnCoveredRoom
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRoot
import Hilbert16.CleanRoom.Calculus.ScheduledRequestAngles
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Source floors fixed by the finite primitive demands -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListAnswers

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open LaterWordsDraft ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  (S : ListAnswers V Y G)

/-- The finite initial request, including the derivative words and
both orders, determines a floor before the numerical controls.
Source: `03-separation.tex:91–112,174–205`; `04-calculus.tex:34–77,505–537`. -/
def MeasuredInitial : Prop :=
  ∀ R : PacketRequest m n k b,
    ∃ (ceiling : Fin m → ℝ) (room : Set (ComplexSpace n)) (bound : ℕ) (model : PacketRequest m n k b)
      (floor : ℝ), (∀ j, 0 < ceiling j) ∧ IsOpen room ∧ Hilbert16.Blueprint.complexify b ∈ room ∧ 0 < floor ∧
      ∀ Q, R.SameBeforeCeiling Q → (∀ j ∈ Q.retainedJoins, Q.maximumJoinEpsilon j ≤ ceiling j) →
        ∃ a W, S.On a univ ∧ (∀ e, (S.working a).member e = W) ∧ LaterRequestExtension Q W ∧
          W.retainedJoins = Q.retainedJoins ∧ room ⊆ W.ordinary.larger ∧
          W.jetOrder ≤ bound ∧ W.taylorOrder ≤ bound ∧ model.SameBeforeCeiling W ∧ S.ShortSourceFloor a floor

/-- The unreserved primitive production gives the stronger ordinary
preservation on its initial chart. -/
def MeasuredLaterSelection (a : S.Answer) (part : Set (Fin v)) (R : ListRequest m n k v b) (next : S.Answer) : Prop :=
  S.On next part ∧
    (∀ e ∈ part, PaysFiniteRequest (R.member e) ((S.working next).member e) ∧
      LaterRequestExtension ((S.working a).member e) ((S.working next).member e)) ∧
    (S.working next).controls.retainedJoins = R.controls.retainedJoins ∧
    ((∀ e ∈ part, OrdinaryRoomFits (Y e).core (((S.working a).member e).withRoom R.controls.ordinary)
      (R.member e)) →
      R.controls.ordinary.larger ⊆ (S.working next).controls.ordinary.larger ∧
      ∀ e ∈ part, OrdinaryRoomFits (Y e).core (((S.working a).member e).withRoom R.controls.ordinary)
        ((S.working next).member e))

theorem MeasuredLaterSelection.scheduled {S : ListAnswers V Y G} {a part R next}
    (h : S.MeasuredLaterSelection a part R next) :
    LaterAnswerSelected (ReserveDraft.ListAnswers.withPreparedReply S).answerData a part R next :=
  ⟨h.1, h.2.1, h.2.2.1, fun fit _ => h.2.2.2 fit⟩

/-- At later requests the finitely many item lists and an order bound
fix the source floor. The answer has bounded orders even when
some join angles are already fixed. Source: `04-calculus.tex:34–77,223–241,505–537`. -/
def MeasuredLater : Prop :=
  ∀ a (part : Set (Fin v)), part.Nonempty → S.On a part → ∀ (R₀ : ListRequest m n k v b) (T : ℕ),
    ∃ (bound : ℕ) (floor : ℝ), 0 < floor ∧
      ∀ R : ListRequest m n k v b, R.controls.retainedJoins = R₀.controls.retainedJoins →
        (∀ e ∈ part, R.items e = R₀.items e) → R.controls.jetOrder ≤ T → R.controls.taylorOrder ≤ T →
        (∀ e ∈ part, LaterRequestExtension ((S.working a).member e) (R.member e)) →
        ∃ next, S.MeasuredLaterSelection a part R next ∧
          S.ShortSourceFloor next floor ∧
          ((S.working next).controls.jetOrder ≤ bound ∧ (S.working next).controls.taylorOrder ≤ bound)

theorem ShortSourceFloor.replies {S : ListAnswers V Y G} {a : S.Answer} {floor : ℝ}
    (paid : S.ShortSourceFloor a floor) (positive : 0 < floor) (part : Set (Fin v)) (family : ScheduledFamilyBounds m) :
    (ReserveDraft.ListAnswers.withPreparedReply S).answerData.RepliesAtControls a part family
      ⟨floor, positive, V.power, V.room, le_rfl⟩ := by
  intro u index on _ ι reference _ angular carried A seed lifts δ hδ
  let fit := refines_replyReference (S.working a).controls (reserve := 0) le_rfl
  exact paid index on ι A
    (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
    (CarriedFamily.weaken (V.carries_of_atPower V.room le_rfl carried) fit (fun _ => rfl)) seed lifts δ hδ

/-- A common power suffices for the three selectors, even when the
source floor varies with the labels of the request. -/
theorem announces_of_measuredClasses (law : FiniteListLaw V near order Y) (windows : ChartWindowService V)
    (shape : ∀ e Q R, Q.SameGrowthShape R → G e Q = G e R)
    (short : S.ShortWindows) (initials : S.MeasuredInitial) (continuations : S.MeasuredLater) :
    (SelectedPreparedList.ofUnreserved law windows shape S short).scheduledAnswers.AnnouncesControls where
  initial R family := by
    obtain ⟨ceiling, room, bound, model, floor, low, opened, centre, positive, serve⟩ := initials R
    let cls : ScheduledInitialClass (ReserveDraft.ListAnswers.withPreparedReply S).answerData R :=
      ⟨ceiling, low, room, opened, centre, bound, model, 0, le_rfl, by
        intro Q same below
        obtain ⟨a, W, on, common, advances, joins, fits, jets, taylor, shaped, _⟩ := serve Q same below
        exact ⟨a, W, on, common, advances, joins, fits, jets, taylor, shaped, le_rfl⟩⟩
    refine ⟨cls, ⟨floor, positive, V.power, V.room, le_rfl⟩, ?_⟩
    intro Q same below
    obtain ⟨a, W, on, common, advances, joins, fits, jets, taylor, shaped, paid⟩ := serve Q same.toSameBeforeCeiling below
    exact ⟨a, W, on, common, advances, joins, fits, jets, taylor, shaped, le_rfl, paid.replies positive univ family⟩
  held a part R some on family := by
    obtain ⟨_, floor, positive, serve⟩ := continuations a part some on R
      (max R.controls.jetOrder R.controls.taylorOrder)
    refine ⟨⟨floor, positive, V.power, V.room, le_rfl⟩, (S.working a).controls.maximumJoinEpsilon,
      (S.working a).controls.maximumJoinEpsilon_positive, fun _ _ => le_rfl, ?_⟩
    intro Q items same _ later _
    obtain ⟨next, selected, paid, _⟩ := serve Q same.retainedJoins (fun e _ => congrFun items e)
      (same.jetOrder.le.trans (le_max_left _ _)) (same.taylorOrder.le.trans (le_max_right _ _)) later
    exact ⟨next, selected.scheduled, paid.replies positive part family⟩
  joinless a part some on free R₀ T family := by
    obtain ⟨bound, floor, positive, serve⟩ := continuations a part some on R₀ T
    refine ⟨bound, ⟨floor, positive, V.power, V.room, le_rfl⟩, ?_⟩
    intro R same items jet taylor advance
    obtain ⟨next, selected, paid, bounded⟩ := serve R same.retainedJoins items jet taylor advance
    exact ⟨next, selected.scheduled, (bounded).1, (bounded).2, paid.replies positive part family⟩

#print axioms ShortSourceFloor.replies
#print axioms announces_of_measuredClasses

end Hilbert16.CleanRoom.JointGrowth.ListAnswers
