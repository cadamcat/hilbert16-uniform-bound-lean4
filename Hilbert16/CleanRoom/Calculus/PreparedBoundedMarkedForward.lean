import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.ContinuationNewCertification
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedBoundedMarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedBoundedNativeProduction
import Hilbert16.CleanRoom.Calculus.PreparedBoundedNativeRebases
import Hilbert16.CleanRoom.Calculus.PreparedCarriedNativeHistories
import Hilbert16.CleanRoom.Calculus.PreparedMarkedNativeSampleLifts
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.ListedLawDefs.FiniteListLaw
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.Tools.JointLawAdmittedMarkedHistories
import Hilbert16.CleanRoom.Tools.JointLawAskedGrowth
import Hilbert16.CleanRoom.Tools.JointLawFrameContinuation
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPositiveAngularReplies
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.RequestRooms.AngularRooms
/-! # Forward estimates of the marked native replies -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)
  {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
  (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  {order : ℕ} (coherence : PacketCoherence Out order S.plan) (V : RoomComplexPathSupply C Ctx)

/-- A forward reply is the marked native reply with the estimates of every finite demand it pays.
Source: `03-separation.tex:91–112,142–172`; `04-calculus.tex:42–77,95–127,223–241,288–310,695–817`. -/
theorem markedForward_of_nativeWorkingReplies
    (level : order = Ctx.coherenceOrder)
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready)
    (atMarks : ReadsAtMarks Ctx.carrier mark Out)
    (contextRooms : ∀ R ι (A : ControlledPacketTests F b (Ctx.plan R).working ι), Ctx.familyRooms R ι A →
      A.InAngularRooms ∧ Ctx.carrier.Carries A)
    (main : TerminalMarksFree Out.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l))
    (responses : S.ReservedNativeWorkingReplies regime prepare coherence V) :
    ForwardContinuation (S.datum regime prepare order coherence)
      (S.markedComplexPathsOfReservedNativeControlledReplies regime prepare coherence V level marked atMarks
        contextRooms main backgrounds (ReservedNativeWorkingReplies.to_native S regime prepare coherence responses)) := by
  intro R Q ready ι A seed cover room taylor rates
  have admitted := (S.reservedSampleRooms regime prepare coherence).family_of Q ι A room
  obtain ⟨O, offer, rooms, retainedTaylor, ordinary, anchor, cuts, grows, joins⟩ :=
    responses R Q ready ι A seed cover admitted taylor
  have outputRates := O.rateGap rates
  obtain ⟨H, numerical, targets, losses⟩ := response_forward_of_rate_family O rates
  have continued := (S.reservedSampleRooms regime prepare coherence).selected_angular Q ι O.family rooms
    (fun i => (O.evaluation i).flag)
  exact ⟨O, joins, Or.inl offer, continued, outputRates, retainedTaylor, ordinary, anchor, cuts,
    fun L ext => (grows L (ext.refines.trans (S.plan Q).refines)).rateGap outputRates,
    fun _ labels uses words transitions => (labelGrowth_of_asked S.shape grows labels uses words transitions).rateGap outputRates,
    ⟨H, numerical, targets⟩, losses⟩

/-- The marked continuation of the bounded datum answers on forward rate-gap targets. -/
theorem nativeBoundedForward_of_context (rebases : CertifiedFamilyRebaseDomains Ctx.uniform_forward_anchors)
    (level : order = Ctx.coherenceOrder)
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready)
    (atMarks : ReadsAtMarks Ctx.carrier mark Out)
    (contextRooms : ∀ R ι (A : ControlledPacketTests F b (Ctx.plan R).working ι), Ctx.familyRooms R ι A →
      A.InAngularRooms ∧ Ctx.carrier.Carries A)
    (main : TerminalMarksFree Out.toPacketAtlas) (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l))
    (forward : FullForwardData Ctx)
    (fits : ∀ Q, (Ctx.plan Q).working.Refines ((S.plan Q).working.withItems (Ctx.plan Q).working))
    (reserveCovered : ∀ Q, Ctx.familyReserve Q ≤ S.reserve Q) :
    let bounded := S.nativeBoundedPreparedRebases rebases
    let data := S.nativeBoundedDatum regime bounded order coherence
    ∃ paths : RoomComplexPathSupply Out data,
      MarkedSamples mark paths.rooms paths.evaluations paths.ready ∧ ForwardContinuation data paths := by
  intro bounded data
  let original := S.preparedRebases rebases
  have answers := S.reservedNativeWorkingReplies_of_context regime original coherence (V := V) forward fits reserveCovered
  let base := S.markedComplexPathsOfReservedNativeControlledReplies regime original coherence V level marked atMarks
    contextRooms main backgrounds (ReservedNativeWorkingReplies.to_native S regime original coherence answers)
  have samples : MarkedSamples mark base.rooms base.evaluations base.ready :=
    S.reservedMarkedSamples regime original coherence V level marked atMarks contextRooms main backgrounds
  have estimates : ForwardContinuation (S.datum regime original order coherence) base :=
    S.markedForward_of_nativeWorkingReplies regime original coherence V level marked atMarks contextRooms main backgrounds answers
  let production := S.nativeBoundedProduction regime bounded
  let paths : RoomComplexPathSupply Out data := base.withPathProduction production rfl
  exact ⟨paths, samples.withPathProduction production rfl, estimates.withPathProduction⟩

#print axioms markedForward_of_nativeWorkingReplies
#print axioms nativeBoundedForward_of_context

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup
