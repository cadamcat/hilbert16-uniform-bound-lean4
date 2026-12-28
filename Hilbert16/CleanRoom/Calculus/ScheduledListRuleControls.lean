import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularListPrecision
import Hilbert16.CleanRoom.Calculus.AngularOperandPrecisionTransport
import Hilbert16.CleanRoom.Calculus.FiniteListLaw
import Hilbert16.CleanRoom.Calculus.LegacyFamilyAdmission
import Hilbert16.CleanRoom.Calculus.ListedLaw
import Hilbert16.CleanRoom.Calculus.ListedPower
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.OneCeilingFrameDatum
import Hilbert16.CleanRoom.Calculus.OperandRulePrecision
import Hilbert16.CleanRoom.Calculus.PreparedChartWindowService
import Hilbert16.CleanRoom.Calculus.PreparedSelectedList
import Hilbert16.CleanRoom.Calculus.ScheduledFamilyBounds
import Hilbert16.CleanRoom.Calculus.ScheduledListRuleReply
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredRecord
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedReply
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRoot
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.RoomService
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAnsweredDatumLaw
import Hilbert16.CleanRoom.Tools.JointLawFrameDatumLeaves
import Hilbert16.CleanRoom.Tools.JointLawFrameReplyInputs
import Hilbert16.CleanRoom.Tools.JointLawListRule
import Hilbert16.CleanRoom.Tools.JointLawListRuleAnswers
import Hilbert16.CleanRoom.Tools.JointLawOperandMap
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.WeightedCurves.SweptListAnswers
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.RequestRooms.AngularRooms
import Hilbert16.RequestRooms.AngularRoomsControls
/-! # Announcing the source precision of an unreserved list -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Set Hilbert16.Blueprint Hilbert16.FramePolynomial
open LaterWordsDraft ReserveDraft

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {Y : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {Z : FrameAtom C} {near : Set (ComplexSpace n)} {order : ℕ}

/-- A one-operand operation keeps the smaller of the old precision
and the guaranteed share of that precision in the new output.
Source: `04-calculus.tex:223–241,249–285,315–354,407–432`. -/
theorem OperandMap.shortSourceFloor_extend {x : Fin v} (f : OperandMap (Y x) Z) (S : ListAnswers V Y G)
    (shape : ∀ Q Q', Q.SameGrowthShape Q' → G x Q = G x Q')
    (factor : ℝ) (nonnegative : 0 ≤ factor)
    (estimates : f.EstimatesWithPrecision (fun _ _ source join source' join' =>
      factor * source ≤ source' ∧ join' = join))
    (place : Fin w → Option (Fin v)) (injective : Function.Injective place)
    (a : LongAnswer S w) {floor : ℝ} (old : S.ShortSourceFloor a.inner floor) :
    ((f.rule (V := V) G shape).extend S place injective).ShortSourceFloor a (min floor (factor * floor)) := by
  let rule := f.rule (V := V) G shape
  let precision : rule.ReplyPrecision := fun _ _ source join => (factor * source (), join ())
  have reply : rule.ReplyWithPrecision precision :=
    f.rule_replyWithPrecision G shape (fun _ _ => factor) (fun _ _ => nonnegative) (@estimates)
  apply rule.shortSourceFloor_extend S place injective (precision := precision) (@reply) a old
  intro e
  cases h : place e with
  | none => exact min_le_right _ _
  | some i => exact min_le_left _ _

/-- At reserve zero the short column estimates on the actual answers
supply all three selectors at full chart power.
Source: `04-calculus.tex:34–77,223–241,505–537`. -/
theorem ListAnswers.announces_of_shortSourceFloor (answers : ListAnswers V Y G)
    (law : FiniteListLaw V near order Y) (windows : ChartWindowService V)
    (shape : ∀ e Q R, Q.SameGrowthShape R → G e Q = G e R)
    (short : answers.ShortWindows) {floor : ℝ} (positive : 0 < floor)
    (paid : ∀ a, answers.ShortSourceFloor a floor) :
    (SelectedPreparedList.ofUnreserved law windows shape answers short).scheduledAnswers.AnnouncesControls := by
  apply ScheduledPreparedListAnswers.announcesControls_of_uniform _ ⟨floor, positive, V.power, V.room, le_rfl⟩
  intro family a part _ u index on _ ι reference _ angular carried A seed lifts δ hδ
  let fit := refines_replyReference (answers.working a).controls (reserve := 0) le_rfl
  exact paid a index on ι A
    (ControlledPacketTests.InAngularRooms.of_refines fit (fun _ => rfl) angular)
    (CarriedFamily.weaken (V.carries_of_atPower V.room le_rfl carried) fit (fun _ => rfl)) seed lifts δ hδ

/-- Use the frame occurrence to select a datum for each primitive
member. Its own planned bounds suffice for the uniform law.
Source: `04-calculus.tex:46–77,95–127,223–241,662–673`. -/
theorem ListAnswers.uniformMembers (S : ListAnswers V Y G)
    (shape : ∀ e Q R, Q.SameGrowthShape R → G e Q = G e R)
    (law : FiniteListLaw V near order Y) (one : OneCeilingRooms V near)
    (regime : Nonempty (PacketRegimeWitness C)) (frame : ∃ e, (Y e).core = C) :
    ∀ e, UniformDatumLaw (Y e).core := by
  obtain ⟨i, core⟩ := frame
  have coherence : ∀ plan : ∀ R : PacketRequest m n k b, PlannedPacketRequest C R,
      PacketCoherence C order plan := by
    rw [← core]
    exact law.coherent i
  have marks : TerminalMarksFree C.toPacketAtlas := core ▸ law.marks i
  obtain ⟨ctx, datum, level, _, _, admissions⟩ :=
    S.frameDatum_exists_one_withWorkingAdmissions shape i core regime.some order coherence law.service one
      (roomServicePaths_of_marks law.reads.1 marks law.background_marks)
  subst order
  obtain ⟨D, receipts, _⟩ := S.datums_exist datum admissions shape law.background_marks law.marks
    law.reads.2 law.coherent
  exact fun e => ⟨D e, receipts e⟩

#print axioms ListAnswers.uniformMembers

/-- A common frame list with measured short-window replies supplies
the scheduled record on its literal members.
Source: `04-calculus.tex:34–77,141–158,223–241,662–673`. -/
theorem FiniteListLaw.scheduledRecord_of_shortSourceFloor (law : FiniteListLaw V near order Y)
    (measured : MeasuredOn V Y)
    (one : OneCeilingRooms V near) (windows : ChartWindowService V)
    (regime : PacketRegimeWitness C) (frame : ∃ e, (Y e).core = C)
    (covers : ∀ e, C.realDomain ⊆ (Y e).core.realDomain)
    (answers : ListAnswers V Y G) (shape : ∀ e Q R, Q.SameGrowthShape R → G e Q = G e R)
    (short : answers.ShortWindows) {floor : ℝ} (positive : 0 < floor)
    (paid : ∀ a, answers.ShortSourceFloor a floor) :
    ScheduledPreparedRecorded C (fun e => (Y e).core) := by
  let selected := SelectedPreparedList.ofUnreserved law windows shape answers short
  have controls := answers.announces_of_shortSourceFloor law windows shape short positive paid
  have scheduled : ScheduledPreparedListedLaw C Y :=
    ⟨V, fun _ => near, order, selected.scheduledLaw controls, ⟨regime⟩, measured, frame⟩
  exact ScheduledPreparedRecorded.of_law covers scheduled (answers.uniformMembers shape law one ⟨regime⟩ frame)

#print axioms OperandMap.shortSourceFloor_extend
#print axioms ListAnswers.announces_of_shortSourceFloor
#print axioms FiniteListLaw.scheduledRecord_of_shortSourceFloor

end Hilbert16.CleanRoom.JointGrowth
