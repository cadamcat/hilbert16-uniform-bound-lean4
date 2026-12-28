import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.PreparedSelectedList
import Hilbert16.CleanRoom.Calculus.RequestCeiling
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledFrameRooms
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleControls
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredRecord
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRoot
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.Calculus.ScheduledUnreservedClasses
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
/-! # The constant floor and the scheduled chart record -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ListAnswers

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open LaterWordsDraft ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : Set (ComplexSpace n)} {order : ℕ}
  {Y : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ}
  (S : ListAnswers V Y G)

/-- At the constant context all finite classes can take the same
source floor. The constant answer keeps both requested orders.
Source: `04-calculus.tex:34–77,141–158,223–241`. -/
theorem measured_of_uniform {floor : ℝ} (positive : 0 < floor)
    (paid : ∀ a, S.ShortSourceFloor a floor)
    (exactOrders : ∀ a (part : Set (Fin v)) (R : ListRequest m n k v b), part.Nonempty → S.On a part →
      (∀ e ∈ part, LaterRequestExtension ((S.working a).member e) (R.member e)) →
      ∃ next, S.MeasuredLaterSelection a part R next ∧
        (S.working next).controls.jetOrder = R.controls.jetOrder ∧
        (S.working next).controls.taylorOrder = R.controls.taylorOrder) :
    S.MeasuredInitial ∧ S.MeasuredLater := by
  constructor
  · intro R
    obtain ⟨ceiling, low, classes⟩ := S.initial R
    obtain ⟨room, opened, centre, bound, model, serve⟩ := classes R (PacketRequest.SameItems.refl R)
    refine ⟨ceiling, room, bound, model, floor, low, opened, centre, positive, ?_⟩
    intro Q same below
    obtain ⟨a, W, on, common, advances, joins, fits, jets, taylor, shaped⟩ := serve Q same below
    exact ⟨a, W, on, common, advances, joins, fits, jets, taylor, shaped, paid a⟩
  · intro a part some on R₀ T
    refine ⟨T, floor, positive, ?_⟩
    intro R _ _ jet taylor advance
    obtain ⟨next, selected, hjet, htaylor⟩ := exactOrders a part R some on advance
    exact ⟨next, selected, paid next, hjet.le.trans jet, htaylor.le.trans taylor⟩

/-- All three selectors use the actual measured replies of this list
on its chart, so the resulting record survives product cuts.
Source: `04-calculus.tex:34–77,223–241,505–537,662–673`. -/
theorem scheduledRecord_of_measuredClasses (law : FiniteListLaw V near order Y)
    (fixed : CommonFrameRooms V near)
    (one : OneCeilingRooms V near) (windows : ChartWindowService V)
    (regime : Nonempty (PacketRegimeWitness C)) (frame : ∃ e, (Y e).core = C)
    (covers : ∀ e, C.realDomain ⊆ (Y e).core.realDomain)
    (shape : ∀ e Q R, Q.SameGrowthShape R → G e Q = G e R)
    (short : S.ShortWindows) (initials : S.MeasuredInitial) (continuations : S.MeasuredLater) :
    ScheduledPreparedRecorded C (fun e => (Y e).core) := by
  let selected := SelectedPreparedList.ofUnreserved law windows shape S short
  have controls := S.announces_of_measuredClasses law windows shape short initials continuations
  have scheduled : ScheduledPreparedListedLaw C Y :=
    ⟨V, fun _ => near, order, selected.scheduledLaw controls, regime,
      ⟨⟨near, fixed⟩, G, shape, _, ⟨short.fits, short.orders, selected.short.reply⟩,
        S.uniformFloors initials continuations⟩, frame⟩
  exact ScheduledPreparedRecorded.of_law covers scheduled (S.uniformMembers shape law one regime frame)

#print axioms measured_of_uniform
#print axioms scheduledRecord_of_measuredClasses

end Hilbert16.CleanRoom.JointGrowth.ListAnswers
