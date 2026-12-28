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
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.MemberFrame
import Hilbert16.CleanRoom.Calculus.PreparedAnswerDataShortWindows
import Hilbert16.CleanRoom.Calculus.RetainedDerivativePackets
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorAvailability
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorProduction
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledContextSelection
import Hilbert16.CleanRoom.Calculus.ScheduledFloorData
import Hilbert16.CleanRoom.Calculus.ScheduledGuardedEvolution
import Hilbert16.CleanRoom.Calculus.ScheduledJoinlessSelection
import Hilbert16.CleanRoom.Calculus.ScheduledJointNative
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSourceRead
import Hilbert16.CleanRoom.Calculus.ScheduledLocalSources
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedAnnouncements
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListAnswers
import Hilbert16.CleanRoom.Calculus.ScheduledPreparedListedOn
import Hilbert16.CleanRoom.Calculus.ScheduledReadySelection
import Hilbert16.CleanRoom.Calculus.ScheduledSampleSupply
import Hilbert16.CleanRoom.Calculus.ScheduledScalarContinuation
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedChart
import Hilbert16.CleanRoom.Calculus.ScheduledSelectedMember
import Hilbert16.CleanRoom.Calculus.ScheduledSourceExtension
import Hilbert16.CleanRoom.Calculus.ScheduledSourcedChart
import Hilbert16.CleanRoom.Calculus.ScheduledUniformFloors
import Hilbert16.CleanRoom.Calculus.ScheduledWordData
import Hilbert16.CleanRoom.Calculus.ScheduledWordSelection
import Hilbert16.CleanRoom.Calculus.WindowBackgrounds
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawAdditionalSampleHistories
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
/-! # The common chart from paid finite services

The initial class and every held request use the same scalar answers
as the original scheduled list. At a retained word place the cap of
the particular finite calculation over this scalar, before asking
the native chart to continue the samples and certified families.
Source: `03-separation.tex:91–112,142–172,191–205,1211–1255,1335–1354`;
`04-calculus.tex:34–77,223–241,291–313,356–432,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.Route

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates
open Hilbert16.CleanRoom.JointGrowth Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
open Hilbert16.CleanRoom.JointGrowth.ReserveDraft

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C K : PacketCore Tag F n b} {V : ServedChart C} {near : ℕ → Set (ComplexSpace n)} {order : ℕ}
  {L : Fin v → FrameAtom C} {G : Fin v → PacketRequest m n k b → ℝ} {ctx : PacketData C}

/-- Identification of the continuation clauses on the same state
space, with the held demands and ordinary fits in force. -/
def UsesPaidContinuations (C : PacketCore Tag F n b) : Prop :=
  ∀ {K : PacketCore Tag F n b} {carrier : FamilyCarrier K}
    {growth : PacketRequest m n k b → ℝ} {area : Set (ComplexSpace n)}
    {ctx : PacketData C} {P : ScheduledScalarData carrier K growth},
      ∀ B : ScheduledNativePlan ctx P area, B.PaidContinuations → B.Evolves

theorem wordContinuations_of_paid (close : UsesPaidContinuations C)
    (operands : DerivativeRule.PreparedOperands C)
    (M : ScheduledWordData V K) (selected : M.Selected) (floors : M.answers.UniformFloors)
    (inside : K.realDomain ⊆ C.realDomain)
    (D : PacketData K) (hm : 0 < m) : WordContinuations M inside D hm := by
  intro w area cap positive real backgrounds word smaller P ctx frame domains B
  have serve : word.answers.EntryContinuations :=
    (M.selected_word selected floors operands D hm w).2.later
  have original : ((word.answers.scheduledScalar word.shapes word.selected).withCarrier
      (V.toMember (word.atoms word.selected) (word.core.symm ▸ smaller)).carrier rfl rfl rfl).ItemContinuation :=
    serve.scalar word.shapes word.selected
  have service : P.ItemContinuation := original.atCap (word.shapes word.selected) cap positive
  obtain ⟨step, rebase, _⟩ := close B (B.paidContinuations service domains)
  exact ⟨step, rebase⟩

set_option maxHeartbeats 4200000 in
theorem scheduledChart_of_paid (close : UsesPaidContinuations C) (operands : DerivativeRule.PreparedOperands C)
    (law : ScheduledPreparedFiniteListLaw V near order L)
    (covers : ∀ e, C.realDomain ⊆ (L e).core.realDomain) (head : ∃ e, (L e).core = C)
    (frame : ctx.carrier = V.carrier) (level : ctx.coherenceOrder = order) (receipts : DatumReceipts ctx)
    (retained : RetainedContinuation ctx V.mark) (rate : ctx.uniform_forward_anchors.rateConstant = 2)
    (classes : ScheduledPlanClasses ctx)
    (inputs : ∃ U : RoomComplexPathSupply C ctx, MarkedSamples V.mark U.rooms U.evaluations U.ready ∧ ScheduledHalfInputs U)
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q)
    (answers : ScheduledPreparedListAnswers V L G)
    (short : answers.toPreparedListAnswerData.ShortWindows) (floors : answers.toPreparedListAnswerData.UniformFloors)
    (sources : ∀ e, answers.toPreparedListAnswerData.LocalSources shape e (law.inside e))
    (joinless : ∀ e, (answers.toPreparedListAnswerData.memberScalar shape law.inside e).JoinlessSources ctx) :
    Nonempty (ScheduledSourcedChart V near order L) := by
  apply scheduledChart_of_selected law covers head frame level receipts retained rate classes inputs shape
    answers short floors _ sources joinless
  · intro e D _ _ _ _ _
    let M : ScheduledWordData V (L e).core := ⟨v, L, e, rfl, G, shape, answers.toPreparedListAnswerData⟩
    exact Or.inr (wordContinuations_of_paid close operands M ⟨answers, rfl, short, floors.announces⟩ floors (law.inside e) D)
  · intro select e
    exact close _ (answers.paidMembers shape law.inside frame retained receipts select floors.later e)

#print axioms wordContinuations_of_paid
#print axioms scheduledChart_of_paid

end Hilbert16.CleanRoom.Route
