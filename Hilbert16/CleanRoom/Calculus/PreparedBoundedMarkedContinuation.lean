import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ContinuationNewCertification
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedBoundedNativeProduction
import Hilbert16.CleanRoom.Calculus.PreparedBoundedNativeRebases
import Hilbert16.CleanRoom.Calculus.PreparedCarriedNativeHistories
import Hilbert16.CleanRoom.Calculus.PreparedMarkedNativeSampleLifts
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.WideFrame
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPlanNativeRoom
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPreparedListAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarSelection
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.RequestRooms.AngularRooms
/-! # Marked continuation on the bounded native histories -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}

/-- Changing the chosen certified histories preserves the markings and the histories of each sample.
Source: `03-separation.tex:91–112,1236–1299`; `04-calculus.tex:46–77,223–241,663–817`. -/
theorem MarkedSamples.withPathProduction {D : PacketData C} {S : RoomComplexPathSupply C D}
    (marked : MarkedSamples mark S.rooms S.evaluations S.ready) {availability : PacketAvailability C D.plan}
    (production : UniformForwardAnchorProduction C D.plan availability)
    (growth : production.growthBound = D.uniform_forward_anchors.growthBound) :
    let paths := S.withPathProduction production growth
    MarkedSamples mark paths.rooms paths.evaluations paths.ready := by
  intro paths R Q ready ι A E accepted covers room taylor atoms order μ
  obtain ⟨K, H, threshold, serve⟩ := marked R Q ready ι A E accepted covers room taylor atoms order μ
  refine ⟨K, H, threshold, fun points sample => ?_⟩
  obtain ⟨L, req, inRoom, accepts, extended, carried, marks, zero, affine⟩ := serve points
    ⟨sample.anchor, sample.jets, sample.ready, sample.domain, sample.inside, sample.occurs, sample.nonreal,
      sample.incident, sample.ordinary⟩
  let retained : ComplexPacketLiftFamily (D := D.withPathProduction production growth) (R := Q) A E atoms points K :=
    { L with }
  exact ⟨retained, req, inRoom, accepts, ⟨growth.symm ▸ extended.growth, extended.bands⟩, carried, marks, zero, affine⟩

namespace ReserveDraft.PreparedAnsweredSetup

variable {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)

/-- The marked continuation of the prepared datum uses the bounded native anchor and successor certification. -/
theorem nativeBoundedContinued (regime : PacketRegimeWitness Out) (prepare : S.NativeBoundedPreparedRebases)
    (original : S.PreparedRebases) {order : ℕ} (coherence : PacketCoherence Out order S.plan)
    (paths : RoomComplexPathSupply Out (S.datum regime original order coherence))
    (marked : MarkedSamples mark paths.rooms paths.evaluations paths.ready) :
    RetainedContinuation (S.nativeBoundedDatum regime prepare order coherence) mark := by
  let production := S.nativeBoundedProduction regime prepare
  let continued : RoomComplexPathSupply Out (S.nativeBoundedDatum regime prepare order coherence) :=
    paths.withPathProduction production rfl
  exact ⟨fun _ _ _ rooms => ⟨rooms.1, rooms.2.1⟩, S.nativeBoundedDatum_histories regime prepare order coherence,
    continued, marked.withPathProduction production rfl⟩

/-- The selected native replies give marked samples, the carried histories and all the receipts of the same datum. -/
theorem nativeBoundedContinued_of_context (regime : PacketRegimeWitness Out)
    (rebases : CertifiedFamilyRebaseDomains Ctx.uniform_forward_anchors)
    (coherence : PacketCoherence Out Ctx.coherenceOrder S.plan) (retained : RetainedContinuation Ctx mark)
    (forward : FullForwardData Ctx) (atMarks : ReadsAtMarks Ctx.carrier mark Out)
    (main : TerminalMarksFree Out.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l))
    (fits : ∀ Q, (Ctx.plan Q).working.Refines ((S.plan Q).working.withItems (Ctx.plan Q).working))
    (reserveCovered : ∀ Q, Ctx.familyReserve Q ≤ S.reserve Q) :
    let prepare := S.nativeBoundedPreparedRebases rebases
    let data := S.nativeBoundedDatum regime prepare Ctx.coherenceOrder coherence
    RetainedContinuation data mark ∧ DatumReceipts data := by
  intro prepare data
  obtain ⟨paths, marked⟩ := retained.continued
  have original := S.preparedRebases rebases
  have responses := S.reservedNativeControlledReplies_of_context regime original coherence
    (V := paths) forward fits reserveCovered
  obtain ⟨output, samples⟩ := S.exists_markedComplexPathsOfReservedNativeControlledReplies regime original coherence paths
    rfl marked atMarks retained.angular main backgrounds responses
  have continued := S.nativeBoundedContinued regime prepare original coherence output samples
  obtain ⟨complex, _⟩ := continued.continued
  exact ⟨continued, S.nativeBoundedDatum_receipts regime prepare Ctx.coherenceOrder coherence ⟨complex⟩⟩

#print axioms Hilbert16.CleanRoom.JointGrowth.MarkedSamples.withPathProduction
#print axioms nativeBoundedContinued
#print axioms nativeBoundedContinued_of_context

end ReserveDraft.PreparedAnsweredSetup

namespace ReserveDraft

variable {v : ℕ} {V : ServedChart C} {L : Fin v → FrameAtom C}
  {G : Fin v → PacketRequest m n k b → ℝ}

/-- The marked member datums use the common prepared answers in their native ordinary room. -/
theorem preparedMarkedMemberDatumPlans_from_native (S : PreparedListAnswers V L G)
    (shape : ∀ e P Q, P.SameGrowthShape Q → G e P = G e Q) (carrier : Ctx.carrier = V.carrier)
    (carried : CarriedHistories Ctx Ctx.availability) (e₀ : Fin v) (retained : RetainedContinuation Ctx V.mark)
    (forward : FullForwardData Ctx) (rebases : CertifiedFamilyRebaseDomains Ctx.uniform_forward_anchors)
    (atMarks : ∀ e, ReadsAtMarks Ctx.carrier V.mark (L e).core)
    (main : ∀ e, TerminalMarksFree (L e).core.toPacketAtlas)
    (backgrounds : ∀ e l, TerminalMarksFree ((L e).core.backgroundAtlas l)) :
    let select := commonPreparedAnswerAtContext (Ctx := Ctx) S
    let extra := fun R => S.reserve (select R).answer + Ctx.familyReserve R
    let setup := preparedMemberSetupWithReserveFloor S shape carrier carried select extra
    (∀ e, PacketCoherence (L e).core Ctx.coherenceOrder (setup e).plan) →
    ∃ D : ∀ e, PacketData (L e).core,
      (∀ e, RetainedContinuation (D e) V.mark ∧ DatumReceipts (D e) ∧ (D e).coherenceOrder = Ctx.coherenceOrder) ∧
      (∀ e, (D e).uniform_forward_anchors.growthBound = G e) ∧
      (∀ {Q : PacketRequest m n k b} {ι : Type} (A : ControlledPacketTests F b Q ι),
        (D e₀).carrier.Carries A → V.carrier.Carries A) ∧
      ∀ R, Nonempty (PreparedListJointPlan S D R) := by
  classical
  intro select extra setup coherence
  let prepare e := (setup e).nativeBoundedPreparedRebases rebases
  let regime (e : Fin v) := Classical.choice ((setup e).same.regime_exists Ctx.regime)
  let D (e : Fin v) := (setup e).nativeBoundedDatum (regime e) (prepare e) Ctx.coherenceOrder (coherence e)
  have fits (e : Fin v) (Q : PacketRequest m n k b) :
      (Ctx.plan Q).working.Refines (((setup e).plan Q).working.withItems (Ctx.plan Q).working) :=
    preparedMemberSetupWithReserveFloor_contextFits S shape carrier carried select
      (fun R => (commonPreparedAnswer_overPlan (Ctx := Ctx) S R).choose_spec) extra e Q
  have reserveCovered (e : Fin v) (Q : PacketRequest m n k b) : Ctx.familyReserve Q ≤ (setup e).reserve Q := by
    have exact := preparedMemberSetupWithReserveFloor_covers S shape carrier carried select Ctx.familyReserve
      Ctx.familyReserve_nonnegative e Q
    change (setup e).reserve Q = S.reserve (select Q).answer + Ctx.familyReserve Q at exact
    rw [exact]
    linarith [S.reserve_nonnegative (select Q).answer]
  refine ⟨D, fun e => ?_, fun _ => rfl, ?_, ?_⟩
  · obtain ⟨continued, receipts⟩ := (setup e).nativeBoundedContinued_of_context (regime e) rebases
      (coherence e) retained forward (atMarks e) (main e) (backgrounds e) (fits e) (reserveCovered e)
    exact ⟨continued, receipts, rfl⟩
  · intro Q ι A held
    exact carrier ▸ (setup e₀).chart_projects held
  · intro R
    let chosen := select R
    let reserve := max (S.reserve chosen.answer) (extra R)
    let nonnegative : 0 ≤ reserve := (S.reserve_nonnegative chosen.answer).trans (le_max_left _ _)
    let native := nativeAnchorDemand (replyReferenceRequest chosen.working reserve nonnegative)
    let room := (Ctx.plan native).working.ordinary
    have fitsRoom : chosen.working.Refines (Ctx.plan native).working :=
      ((refines_replyReference chosen.working nonnegative).trans (nativeAnchorDemand_refines _)).trans (Ctx.plan native).refines
    exact ⟨⟨chosen.answer, chosen.working, room, chosen.on, chosen.common,
      fitsRoom.2.2.2.2.2.2.2.2.2.2.2.1, fitsRoom.2.2.2.2.2.2.2.2.2.2.2.2.1, chosen.paid,
      fun e => preparedMemberSetupWithReserveFloor_working S shape carrier carried select extra e R⟩⟩

#print axioms preparedMarkedMemberDatumPlans_from_native

end ReserveDraft

end Hilbert16.CleanRoom.JointGrowth
