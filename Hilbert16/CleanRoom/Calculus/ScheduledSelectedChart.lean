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
import Hilbert16.CleanRoom.Calculus.CertifiedBoundedInterface
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartCarriedPlans
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.PreparedNegativePrefixValues
import Hilbert16.CleanRoom.Calculus.PreparedRetainedReplyInputs
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledChartInduction
import Hilbert16.CleanRoom.Calculus.ScheduledContextSelection
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessSelection
import Hilbert16.CleanRoom.Calculus.ScheduledJointFit
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledJointPlans
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSourceRead
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedNativeHistories
import Hilbert16.CleanRoom.Calculus.ScheduledMarkedRead
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedMember
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
import Hilbert16.CleanRoom.Calculus.ScheduledWorkingPlans
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
/-! # The common chart of a scheduled list on a native context

Select the initial answers before using any tests. The marked paths
use the plans of the corresponding fitted member data. Nonterminal
negative children require the recorded derivative histories on the
actual occurrence of this list.
Source: `03-separation.tex:91–112,142–147,191–205,1211–1255`;
`04-calculus.tex:34–77,223–241,407–432,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {ctx : PacketData C}

set_option maxHeartbeats 4200000 in
theorem scheduledChart_of_selected
    (law : ScheduledPreparedFiniteListLaw V near order L)
    (covers : ∀ e, C.realDomain ⊆ (L e).core.realDomain) (head : ∃ e, (L e).core = C)
    (frame : ctx.carrier = V.carrier) (level : ctx.coherenceOrder = order) (receipts : DatumReceipts ctx)
    (retained : RetainedContinuation ctx V.mark) (rate : ctx.uniform_forward_anchors.rateConstant = 2)
    (classes : ScheduledPlanClasses ctx)
    (inputs : ∃ U : RoomComplexPathSupply C ctx, MarkedSamples V.mark U.rooms U.evaluations U.ready ∧ ScheduledHalfInputs U)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q)
    (answers : ScheduledPreparedListAnswers V L G)
    (short : answers.toPreparedListAnswerData.ShortWindows) (floors : answers.toPreparedListAnswerData.UniformFloors)
    (evolves : ∀ (select : ∀ R, ScheduledContextAnswer answers.toPreparedListAnswerData ctx R) e,
      (answers.toPreparedListAnswerData.selectedMemberPlan shape law.inside frame retained.histories select e).Evolves)
    (sources : ∀ e, answers.toPreparedListAnswerData.LocalSources shape e (law.inside e))
    (joinless : ∀ e, (answers.toPreparedListAnswerData.memberScalar shape law.inside e).JoinlessSources ctx)
    (native : ∀ e (D : PacketData (L e).core), (L e).core.tree.array.IsPositive →
      D.carrier = (V.toMember (L e) (law.inside e)).carrier → D.coherenceOrder = order →
      D.uniform_forward_anchors.growthBound = G e → DatumReceipts D →
      (∀ sign (j : Fin m), j.val + 1 < m → ∀ a ∈ (L e).core.tree.children sign j 0, 0 ≤ a) ∨
        ∀ hm : 0 < m, WordContinuations
          ⟨v, L, e, rfl, G, shape, answers.toPreparedListAnswerData⟩ (law.inside e) D hm) :
    Nonempty (ScheduledSourcedChart V near order L) := by
  let S := answers.toPreparedListAnswerData
  obtain ⟨U, marked, half⟩ := inputs
  obtain ⟨select, width, bounded⟩ := selectScheduledPlans ctx classes S answers.initial
  choose D paths carriers orders measured plans calibrated data samples forward prepared using fun e =>
    S.memberData shape law frame retained select e answers.initial (joinless e) rate bounded level receipts
      classes U marked half (evolves select e)
  have safe (e : Fin v) (R : PacketRequest m n k b) : ((D e).plan R).working.safeIntervalLength ≤ 1 := by
    rw [plans e]
    change ((S.working (select R).answer).member e).safeIntervalLength ≤ 1
    rw [(select R).common e]
    exact width R
  have joint (R : PacketRequest m n k b) : Nonempty (ScheduledJointPlan S D R) := by
    obtain ⟨p, _⟩ := S.jointPlan shape law.inside frame retained.histories select D plans R
    exact ⟨p⟩
  refine ⟨⟨⟨law, covers, head, ctx, frame, level, receipts, retained, rate, classes, ⟨U, marked, half⟩,
    G, shape, answers, short, floors.announces, D, orders, measured, ?_, paths, samples, forward, ?_⟩, sources,
    joinless, floors, safe, calibrated, carriers, data, prepared⟩⟩
  · intro R
    obtain ⟨p⟩ := joint R
    exact ⟨p.answer, p.common, p.room, p.on, p.same, p.small, p.large, p.pays, p.datum_working⟩
  · intro e positive
    rcases native e (D e) positive (carriers e) (orders e) (measured e) (data e) with children | histories
    · exact Or.inl children
    have read : ScheduledListedDatumOn V (D e) :=
      ⟨v, L, e, near, order, law, rfl, orders e, G, answers, D, short, floors.announces, HEq.rfl, shape, measured, joint⟩
    have carried : CarriedOn (D e) V.chart V.power := by
      unfold CarriedOn
      rw [carriers]
      exact ⟨rfl, rfl, rfl⟩
    refine Or.inr (Or.inr ⟨read, carried.onPlans, fun _ _ _ h => carried.carries h,
      data e, forward e, prepared e positive, samples e, ?_⟩)
    intro hm
    let M : ScheduledWordData V (L e).core := ⟨v, L, e, rfl, G, shape, S⟩
    have side : (D e).carrier.sidePower ≤ V.power := by rw [carriers]; exact le_rfl
    exact ScheduledMarkedNativeHistories.of_localSources hm M ⟨answers, rfl, short, floors.announces⟩
      (law.inside e) side law.windows order (law.coherent e) (sources e) (histories hm)

#print axioms scheduledChart_of_selected

end Hilbert16.CleanRoom.Route
