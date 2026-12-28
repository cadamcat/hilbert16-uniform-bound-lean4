import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ChartCarried
import Hilbert16.CleanRoom.Calculus.ChartCarriedPlans
import Hilbert16.CleanRoom.Calculus.FormationPreparedJoint
import Hilbert16.CleanRoom.Calculus.FormationPreparedRecordReplay
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedBoundedMarkedForward
import Hilbert16.CleanRoom.Calculus.PreparedBoundedNativeProduction
import Hilbert16.CleanRoom.Calculus.PreparedBoundedNativeRebases
import Hilbert16.CleanRoom.Calculus.PreparedDatumTrialCarriage
import Hilbert16.CleanRoom.Calculus.PreparedRouteCanonicalRecord
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.FramePolynomial.RebaseWithRoomInclusions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RequestRooms.AngularRooms
/-! # Chart admission of the marked native forward replies -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)

/-- The native preparation carries both cuts of the marked reply on the input chart.
Source: `02-flags.tex:597–617,659–697`; `04-calculus.tex:42–77,223–241,663–817`. -/
theorem nativeBoundedMarkedRead_of_context {V : ServedChart C}
    (carrier : Ctx.carrier = V.carrier) (regime : PacketRegimeWitness Out)
    (rebases : CertifiedFamilyRebaseDomains Ctx.uniform_forward_anchors)
    (coherence : PacketCoherence Out Ctx.coherenceOrder S.plan) (retained : RetainedContinuation Ctx V.mark)
    (forward : FullForwardData Ctx) (atMarks : ReadsAtMarks Ctx.carrier V.mark Out)
    (main : TerminalMarksFree Out.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l))
    (fits : ∀ Q, (Ctx.plan Q).working.Refines ((S.plan Q).working.withItems (Ctx.plan Q).working))
    (reserveCovered : ∀ Q, Ctx.familyReserve Q ≤ S.reserve Q) :
    let bounded := S.nativeBoundedPreparedRebases rebases
    let D := S.nativeBoundedDatum regime bounded Ctx.coherenceOrder coherence
    CarriedOnPlans D V.chart V.power ∧
    (∀ Q {ι : Type} (A : ControlledPacketTests F b
      ((D.plan Q).working.familyAdmission (D.familyReserve Q) (D.familyReserve_nonnegative Q)) ι),
      ChartCarries V.chart V.power A → D.carrier.Carries A) ∧
    DatumReceipts D ∧ RetainedContinuation D V.mark ∧
    ∃ paths : RoomComplexPathSupply Out D,
      MarkedSamples V.mark paths.rooms paths.evaluations paths.ready ∧ ForwardContinuation D paths := by
  intro bounded D
  let original := S.preparedRebases rebases
  have room : Ctx.carrier.room = V.chart.realDomain := congrArg FamilyCarrier.room carrier
  have background : Ctx.carrier.background = V.chart.realBackgroundFunction := congrArg FamilyCarrier.background carrier
  have side : V.power ≤ Ctx.carrier.sidePower := (congrArg FamilyCarrier.sidePower carrier).ge
  obtain ⟨paths, marked⟩ := retained.continued
  obtain ⟨output, samples, estimates⟩ := S.nativeBoundedForward_of_context regime coherence paths rebases rfl
    marked atMarks retained.angular main backgrounds forward fits reserveCovered
  refine ⟨S.carriedOnPlans_of_context regime original _ coherence room background side, ?_,
    S.nativeBoundedDatum_receipts regime bounded _ coherence ⟨output⟩, ?_, output, samples, estimates⟩
  · intro Q ι A carried
    exact S.carries_admission_of_context regime original _ coherence room background side Q A carried
  · exact ⟨fun _ _ _ rooms => ⟨rooms.1, rooms.2.1⟩, S.nativeBoundedDatum_histories regime bounded _ coherence,
      output, samples⟩

#print axioms nativeBoundedMarkedRead_of_context

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

namespace Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k v : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ} {near : ℕ → Set (ComplexSpace n)} {Ctx : PacketData C}

/-- The joint plans and every member's marked continuation use the given
common answer, including its reserve and the earlier reserve of the context.
Source: `03-separation.tex:91–112,142–172,1211–1254`; `04-calculus.tex:42–77,223–241,663–817`. -/
theorem PreparedFiniteListLaw.markedMemberPlans_of_commonAnswers
    (law : PreparedFiniteListLaw (fun _ _ => True) V near Ctx.coherenceOrder L)
    (answers : PreparedListAnswers V L G (fun _ _ => True))
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (carrier : Ctx.carrier = V.carrier)
    (retained : RetainedContinuation Ctx V.mark) (receipts : DatumReceipts Ctx)
    (select : ∀ R, ReserveDraft.CommonPreparedAnswer answers.toCanonical R)
    (fits : ∀ R, (Ctx.plan R).working.Refines ((select R).working.withItems (Ctx.plan R).working)) :
    ∃ D : ∀ e, PacketData (L e).core,
      (∀ e, (D e).coherenceOrder = Ctx.coherenceOrder) ∧
      (∀ e, (D e).uniform_forward_anchors.growthBound = G e) ∧
      (∀ e R, (D e).familyReserve R = answers.reserve (select R).answer + Ctx.familyReserve R) ∧
      (∀ R, ∃ plan : PreparedListJointPlan answers D R, plan.answer = (select R).answer) ∧
      (∀ e, (D e).carrier.sidePower = V.power) ∧
      (∀ e, Hilbert16.FramePolynomial.RebaseWithRoomInclusions (D e).availability
        (D e).uniform_forward_anchors.rateConstant (D e).uniform_forward_anchors.growthBound
        (D e).uniform_forward_anchors.certified True) ∧
      ∀ e, CarriedOnPlans (D e) V.chart V.power ∧
        (∀ Q {ι : Type} (A : ControlledPacketTests F b
          (((D e).plan Q).working.familyAdmission ((D e).familyReserve Q) ((D e).familyReserve_nonnegative Q)) ι),
          ChartCarries V.chart V.power A → (D e).carrier.Carries A) ∧
        DatumReceipts (D e) ∧ RetainedContinuation (D e) V.mark ∧
        ∃ paths : RoomComplexPathSupply (L e).core (D e),
          MarkedSamples V.mark paths.rooms paths.evaluations paths.ready ∧ ForwardContinuation (D e) paths := by
  classical
  let S := answers.toCanonical
  let extra := fun R => S.reserve (select R).answer + Ctx.familyReserve R
  let setup := ReserveDraft.preparedMemberSetupWithReserveFloor S shape carrier retained.histories select extra
  let rebases := receipts.2.2.1
  let prepare e := (setup e).nativeBoundedPreparedRebases rebases
  let regime (e : Fin v) := Classical.choice ((setup e).same.regime_exists Ctx.regime)
  let coherence (e : Fin v) := law.coherent e (setup e).plan
  let D (e : Fin v) := (setup e).nativeBoundedDatum (regime e) (prepare e) Ctx.coherenceOrder (coherence e)
  have reserve_eq (e : Fin v) (R : PacketRequest m n k b) :
      (setup e).reserve R = S.reserve (select R).answer + Ctx.familyReserve R :=
    ReserveDraft.preparedMemberSetupWithReserveFloor_covers S shape carrier retained.histories select
      Ctx.familyReserve Ctx.familyReserve_nonnegative e R
  refine ⟨D, fun _ => rfl, fun _ => rfl, reserve_eq, ?_,
    fun _ => congrArg FamilyCarrier.sidePower carrier, fun e => (prepare e).withDomains (setup e), ?_⟩
  · intro R
    let chosen := select R
    let reserve := max (S.reserve chosen.answer) (extra R)
    let nonnegative : 0 ≤ reserve := (S.reserve_nonnegative chosen.answer).trans (le_max_left _ _)
    let native := nativeAnchorDemand (ReserveDraft.replyReferenceRequest chosen.working reserve nonnegative)
    let room := (Ctx.plan native).working.ordinary
    have fitsRoom : chosen.working.Refines (Ctx.plan native).working :=
      ((ReserveDraft.refines_replyReference chosen.working nonnegative).trans (nativeAnchorDemand_refines _)).trans
        (Ctx.plan native).refines
    exact ⟨⟨chosen.answer, chosen.working, room, chosen.on, chosen.common,
      fitsRoom.2.2.2.2.2.2.2.2.2.2.2.1, fitsRoom.2.2.2.2.2.2.2.2.2.2.2.2.1, chosen.paid,
      fun e => ReserveDraft.preparedMemberSetupWithReserveFloor_working S shape carrier retained.histories select extra e R⟩, rfl⟩
  · intro e
    have fitted (Q : PacketRequest m n k b) :
        (Ctx.plan Q).working.Refines (((setup e).plan Q).working.withItems (Ctx.plan Q).working) :=
      ReserveDraft.preparedMemberSetupWithReserveFloor_contextFits S shape carrier retained.histories select
        fits extra e Q
    have reserveCovered (Q : PacketRequest m n k b) : Ctx.familyReserve Q ≤ (setup e).reserve Q := by
      rw [reserve_eq]
      linarith [S.reserve_nonnegative (select Q).answer]
    have backgrounds (l : Fin m) : TerminalMarksFree ((L e).core.backgroundAtlas l) := by
      rw [(L e).backgroundAtlas_frame]
      exact law.background_marks l
    exact (setup e).nativeBoundedMarkedRead_of_context carrier (regime e) rebases (coherence e) retained
      receipts.2.2.2.2 (carrier.symm ▸ law.reads.2 e) (law.marks e) backgrounds fitted reserveCovered

/-- The literal native datum of each member uses the same answer when its marked forward reply is read.
Source: `03-separation.tex:91–112,142–172,1211–1254`; `04-calculus.tex:42–77,223–241,663–817`. -/
theorem PreparedFiniteListLaw.markedMemberPlans_of_selectedContext
    (law : PreparedFiniteListLaw (fun _ _ => True) V near Ctx.coherenceOrder L)
    (answers : PreparedListAnswers V L G (fun _ _ => True))
    (shape : ∀ e R Q, R.SameGrowthShape Q → G e R = G e Q) (carrier : Ctx.carrier = V.carrier)
    (retained : RetainedContinuation Ctx V.mark) (receipts : DatumReceipts Ctx) :
    ∃ D : ∀ e, PacketData (L e).core,
      (∀ e, (D e).coherenceOrder = Ctx.coherenceOrder) ∧
      (∀ e, (D e).uniform_forward_anchors.growthBound = G e) ∧
      (∀ R, Nonempty (PreparedListJointPlan answers D R)) ∧
      ∀ e, CarriedOnPlans (D e) V.chart V.power ∧
        (∀ Q {ι : Type} (A : ControlledPacketTests F b
          (((D e).plan Q).working.familyAdmission ((D e).familyReserve Q) ((D e).familyReserve_nonnegative Q)) ι),
          ChartCarries V.chart V.power A → (D e).carrier.Carries A) ∧
        DatumReceipts (D e) ∧ RetainedContinuation (D e) V.mark ∧
        ∃ paths : RoomComplexPathSupply (L e).core (D e),
          MarkedSamples V.mark paths.rooms paths.evaluations paths.ready ∧ ForwardContinuation (D e) paths := by
  let select := ReserveDraft.commonPreparedAnswerAtContext (Ctx := Ctx) answers.toCanonical
  obtain ⟨D, level, growth, _, plans, _, _, members⟩ :=
    law.markedMemberPlans_of_commonAnswers answers shape carrier retained receipts select
      (fun R => (ReserveDraft.commonPreparedAnswer_overPlan (Ctx := Ctx) answers.toCanonical R).choose_spec)
  exact ⟨D, level, growth, fun R => ⟨(plans R).choose⟩, members⟩

#print axioms PreparedFiniteListLaw.markedMemberPlans_of_commonAnswers
#print axioms PreparedFiniteListLaw.markedMemberPlans_of_selectedContext

end Hilbert16.CleanRoom.JointGrowth.LaterWordsDraft
