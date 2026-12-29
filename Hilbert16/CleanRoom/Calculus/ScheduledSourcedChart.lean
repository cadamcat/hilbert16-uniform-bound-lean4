import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessExtension
/-! # Local sources carried by a scheduled chart

A finite calculation may lower the angular ceiling and shrink the
ordinary neighbourhood of the occurrence it reads. The earlier datum
on that cap registers the calculation's marked strips. A list rule
reads the very same answers at its distinguished operand.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,291–313,356–432,505–537,795–817`. -/

open scoped Hilbert16.CleanRoom.MeasuredCalculation
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.CleanRoom.JointGrowth Hilbert16.InversePackets.DatumEstimates

variable {Tag : Type} {m n k v w : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {L : Fin v → FrameAtom C} {Z : FrameAtom C} {g : PacketRequest m n k b → ℝ}

structure ScheduledSourcedChart (V : ServedChart C) (near : ℕ → Set (ComplexSpace n))
    (order : ℕ) (L : Fin v → FrameAtom C) extends ScheduledChartInduction V near order L where
  sources : ∀ e, answers.toPreparedListAnswerData.LocalSources shape e (law.inside e)
  joinless : ∀ e, (answers.toPreparedListAnswerData.memberScalar shape law.inside e).JoinlessSources context
  floors : answers.toPreparedListAnswerData.UniformFloors
  width : ∀ e R, ((datum e).plan R).working.safeIntervalLength ≤ 1
  calibrated : ∀ e, CertifiedBoundedThrough (datum e) V.mark
  carriers : ∀ e, (datum e).carrier = (V.toMember (L e) (law.inside e)).carrier
  data : ∀ e, DatumReceipts (datum e)
  prepared : ∀ e, (L e).core.tree.array.IsPositive →
    PreparedRetainedReplyInputsInReservedClasses (datum e) (paths e)

theorem ScheduledSourcedChart.recorded (H : ScheduledSourcedChart V near order L)
    (index : Fin w → Fin v) (fixed : ∃ U, CommonFrameRooms V U) :
    LaterWordsDraft.ScheduledPreparedRecorded C (fun i => (L (index i)).core) :=
  H.toScheduledChartInduction.recorded index
    ⟨fixed, H.growth, H.shape, H.answers.toPreparedListAnswerData, H.short, H.floors⟩ H.data

theorem ScheduledSourcedChart.extendedSources (H : ScheduledSourcedChart V near order L)
    (rule : ListRule V L H.growth Z g) (place : Fin w → Option (Fin v))
    (inside : ∀ e, (extendedList L Z (place e)).core.realDomain ⊆ C.realDomain)
    (shapes : ∀ e R Q, R.SameGrowthShape Q →
      extendedGrowth H.growth g (place e) R = extendedGrowth H.growth g (place e) Q) (e : Fin w) :
    (rule.extendScheduledData H.answers.toPreparedListAnswerData place).LocalSources shapes e (inside e) :=
  rule.extendedLocalSources _ place e (rule.member (place e) rule.top)
    ⟨e, mem_singleton e, rule.top, rfl⟩ _ _ _ _ (H.sources _)

end Hilbert16.CleanRoom.Route
