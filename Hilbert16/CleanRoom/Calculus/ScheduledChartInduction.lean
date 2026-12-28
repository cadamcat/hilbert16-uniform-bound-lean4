import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularFiniteMarkedReduction
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.NonnegativeWindowCleanup
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedBoundedMarkedAdmission
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.ScheduledJointPlans
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedRead
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredInstance
import Hilbert16.CleanRoom.Calculus.ScheduledMeasuredRecord
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecorded
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedRecordedRoot
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The common chart of a finite packet calculation -/

set_option autoImplicit false

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

variable {Tag : Type} {m n k v s : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)}
  {order : ℕ} {L : Fin v → FrameAtom C}

/-- At a positive occurrence, only deletion of a negative nonterminal
child needs a marked separation calculation. The other transitions
already have their differentiated remainders.
Source: `04-calculus.tex:494–537,561–586`. -/
def PreparedCleanupAt (V : ServedChart C) (D : PacketData K) (S : RoomComplexPathSupply K D) : Prop :=
  (∀ sign (j : Fin m), j.val + 1 < m → ∀ a ∈ K.tree.children sign j 0, 0 ≤ a) ∨
    PreparedMarkedRead V D S ∨ ScheduledMarkedRead V D S

/-- All the local calculations on a stack use one chart and one
coherence order. The selected replies give the actual datum plans
after a common ordinary restriction. Their announced controls include
the side power and source precision before the numerical angles.
A marked deletion uses its native histories on these determinations.
Source: `04-calculus.tex:34–77,223–241,505–537,662–673,927–939,1077–1087`. -/
structure ScheduledChartInduction (V : ServedChart C) (near : ℕ → Set (ComplexSpace n))
    (order : ℕ) (L : Fin v → FrameAtom C) where
  law : ScheduledPreparedFiniteListLaw V near order L
  covers : ∀ e, C.realDomain ⊆ (L e).core.realDomain
  head : ∃ e, (L e).core = C
  context : PacketData C
  carrier : context.carrier = V.carrier
  context_order : context.coherenceOrder = order
  receipts : DatumReceipts context
  retained : RetainedContinuation context V.mark
  context_rate : context.uniform_forward_anchors.rateConstant = 2
  context_classes : ScheduledPlanClasses context
  context_inputs : ∃ S : RoomComplexPathSupply C context,
    MarkedSamples V.mark S.rooms S.evaluations S.ready ∧ ScheduledHalfInputs S
  growth : Fin v → PacketRequest m n k b → ℝ
  shape : ∀ e Q R, Q.SameGrowthShape R → growth e Q = growth e R
  answers : ReserveDraft.ScheduledPreparedListAnswers V L growth
  short : answers.toPreparedListAnswerData.ShortWindows
  announced : answers.AnnouncesControls
  datum : ∀ e, PacketData (L e).core
  levels : ∀ e, (datum e).coherenceOrder = order
  measured : ∀ e, (datum e).uniform_forward_anchors.growthBound = growth e
  plans : ∀ R : PacketRequest m n k b, ∃ (a : answers.Answer) (W : PacketRequest m n k b)
    (room : OrdinaryRoom n b), answers.On a univ ∧ (∀ e, (answers.working a).member e = W) ∧
      room.smaller ⊆ W.ordinary.smaller ∧ room.larger ⊆ W.ordinary.larger ∧
      PaysFiniteRequest R W ∧ ∀ e, ((datum e).plan R).working = W.withRoom room
  paths : ∀ e, RoomComplexPathSupply (L e).core (datum e)
  at_marks : ∀ e, MarkedSamples V.mark (paths e).rooms (paths e).evaluations (paths e).ready
  forward : ∀ e, ForwardContinuation (datum e) (paths e)
  cleanup : ∀ e, (L e).core.tree.array.IsPositive → PreparedCleanupAt V (datum e) (paths e)

namespace ScheduledChartInduction

variable (H : ScheduledChartInduction V near order L)

include H

/-- Read a finite list, allowing several uses of a single occurrence.
Source: `04-calculus.tex:191–209,223–241`. -/
theorem listed (index : Fin s → Fin v) :
    ScheduledPreparedListedOn V near order (fun i => (L (index i)).core) :=
  ⟨v, L, index, fun _ => rfl, H.covers,
    { H.law with answered := ⟨H.growth, H.shape, H.answers, H.short, H.announced⟩ }⟩

/-- Restrict each occurrence of the measured list together with its
own datum. Source: `04-calculus.tex:223–241,1068–1087`. -/
theorem recorded (index : Fin s → Fin v) (measured : MeasuredOn V L)
    (data : ∀ e, DatumReceipts (H.datum e)) :
    ScheduledPreparedRecorded C (fun i => (L (index i)).core) := by
  have law : ScheduledPreparedListedLaw C L :=
    ⟨V, near, order, { H.law with answered := ⟨H.growth, H.shape, H.answers, H.short, H.announced⟩ },
      ⟨H.context.regime⟩, measured, H.head⟩
  exact (ScheduledPreparedRecorded.of_law H.covers law (fun e => ⟨H.datum e, data e⟩)).select index

/-- The selected datum, with its own order and growth, is read on
the given scheduled list using its actual working plans.
Source: `04-calculus.tex:42–77,223–241,663–713,751–817`. -/
theorem listedDatum (e : Fin v) : ScheduledListedDatumOn V (H.datum e) := by
  refine ⟨v, L, e, near, order, H.law, rfl, H.levels e, H.growth, H.answers, H.datum,
    H.short, H.announced, HEq.rfl, H.shape, H.measured, fun R => ?_⟩
  obtain ⟨a, common, room, on, same, small, large, pays, working⟩ := H.plans R
  exact ⟨⟨a, common, room, on, same, small, large, pays, working⟩⟩

/-- The rate applies to the actual controlled reply, at the announced
cutoff floor. Source: `04-calculus.tex:407–432,505–537`. -/
theorem negativeRate (values : PreparedNegativePrefixValues) (e : Fin v)
    (positive : (L e).core.tree.array.IsPositive) :
    NegativeRateBelowLastAfterWithSourceLosses (H.datum e) (H.paths e) V.mark := by
  rcases H.cleanup e positive with children | marked | scheduled
  · exact NegativeRateBelowLastAfter.withSourceLosses (V := V)
      (negativeRateBelowLastAfter_of_nonnegativeChildren children)
  · exact values V _ _ ((Nat.zero_le _).trans_lt C.firstBand.isLt) marked
  · exact scheduled.negativeRate ((Nat.zero_le _).trans_lt C.firstBand.isLt)

end ScheduledChartInduction

#print axioms ScheduledChartInduction.listed
#print axioms ScheduledChartInduction.recorded
#print axioms ScheduledChartInduction.listedDatum
#print axioms ScheduledChartInduction.negativeRate

end Hilbert16.CleanRoom.Route
