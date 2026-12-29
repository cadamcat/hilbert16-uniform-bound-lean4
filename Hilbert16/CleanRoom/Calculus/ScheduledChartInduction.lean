import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.Preparation.CarriedWeakening
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.NonnegativeWindowCleanup
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedRead
import Hilbert16.CleanRoom.Calculus.ScheduledSweptMember
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
/-! # The common chart of a finite packet calculation -/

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

/-- Restrict each occurrence of the measured list together with its
own datum. Source: `04-calculus.tex:223–241,1068–1087`. -/
theorem recorded (index : Fin s → Fin v) (measured : MeasuredOn V L)
    (data : ∀ e, DatumReceipts (H.datum e)) :
    ScheduledPreparedRecorded C (fun i => (L (index i)).core) := by
  have law : ScheduledPreparedListedLaw C L :=
    ⟨V, near, order, { H.law with answered := ⟨H.growth, H.shape, H.answers, H.short, H.announced⟩ },
      ⟨H.context.regime⟩, measured, H.head⟩
  exact (ScheduledPreparedRecorded.of_law H.covers law (fun e => ⟨H.datum e, data e⟩)).select index

end ScheduledChartInduction

end Hilbert16.CleanRoom.Route
