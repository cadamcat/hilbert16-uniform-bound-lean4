import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.ComplexPathLifts
import Hilbert16.Blueprint.FlagCalculus.OrdinaryTaylorControl
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagCalculus.PreparedAdmission
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MarkedContinuation
import Hilbert16.CleanRoom.Calculus.PreparedMarkedMemberSamples
import Hilbert16.CleanRoom.ListedLawDefs.MarkReads
import Hilbert16.CleanRoom.ListedLawDefs.Requests
import Hilbert16.CleanRoom.Tools.JointLawAdmittedMarkedHistories
import Hilbert16.CleanRoom.Tools.JointLawFrameTransfer
import Hilbert16.CleanRoom.Tools.JointLawPreparedScalarAnswers
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.CleanRoom.Tools.PreparedNativeSampleInput
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.RequestRooms.AngularRooms
/-! # Marked lifts of prepared native and continued members -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup

open Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.CleanRoom.JointGrowth

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {growth : PacketRequest m n k b → ℝ} {Ctx : PacketData C}
  {P : PreparedScalarAnswers Ctx.carrier Out growth} (S : PreparedAnsweredSetup Ctx P)
  (regime : PacketRegimeWitness Out) (prepare : S.PreparedRebases)
  {order : ℕ} (coherence : PacketCoherence Out order S.plan) (V : RoomComplexPathSupply C Ctx)

/-- Accept a native evaluation or an evaluation already stored at its marks. -/
def reservedMarkedOffers (mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag) :
    DatumEvaluationRooms Out (S.datum regime prepare order coherence) where
  accepts Q ι A E := (S.reservedOffers regime prepare coherence V).accepts Q ι A E ∨
    MarkedHistories (data := S.datum regime prepare order coherence) mark Q A E

/-- Both an actual native offer and an existing marked history lift at the selected ready request.
Source: `03-separation.tex:91–112,142–172,1211–1287`; `04-calculus.tex:36–77,223–241,663–817`. -/
theorem reservedMarkedSamples {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    (level : order = Ctx.coherenceOrder)
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready)
    (atMarks : ReadsAtMarks Ctx.carrier mark Out)
    (contextRooms : ∀ R ι (A : ControlledPacketTests F b (Ctx.plan R).working ι), Ctx.familyRooms R ι A →
      A.InAngularRooms ∧ Ctx.carrier.Carries A)
    (main : TerminalMarksFree Out.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l)) :
    MarkedSamples mark (S.reservedSampleRooms regime prepare coherence)
      (S.reservedMarkedOffers regime prepare coherence V mark)
      (PreparedComplexReady (S.datum regime prepare order coherence) V S.native) := by
  intro R Q ready ι A E accepted _ room _ atoms jets μ
  let rooms := S.reservedSampleRooms regime prepare coherence
  let offers := S.reservedMarkedOffers regime prepare coherence V mark
  have again {κ : Type} (B : ControlledPacketTests F b (S.plan R).working κ)
      (G : ∀ i, PacketEvaluation Out (B.test i))
      (held : MarkedHistories (data := S.datum regime prepare order coherence) mark R B G) :
      offers.accepts R κ B G := Or.inr held
  rcases accepted with ⟨q, pays, same, enough, ⟨offer⟩⟩ | existing
  · have nativeQ := V.ready_enlarge (S.native R) Q q ready.2.2.2.2
      pays.refines same pays.buffers pays.safe pays.collar
    have admitted : FamilyAdmittedAt S.chart A (S.reserve Q) := rooms.family_of Q ι A room
    have carried : Ctx.carrier.Carries A := S.chart_projects admitted.2.1
    exact S.liftOfReservedOffer_marked regime prepare level coherence marked atMarks contextRooms main backgrounds
      rooms offers nativeQ enough A admitted.1 carried E offer atoms jets μ again
  · exact S.reservedMarkedLifts_onExistingHistories regime prepare coherence ready existing offers again atoms jets μ

/-- The selected native replies and their marked lifts give the prepared complex path supply. -/
def markedComplexPathsOfReservedNativeControlledReplies {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    (level : order = Ctx.coherenceOrder)
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready)
    (atMarks : ReadsAtMarks Ctx.carrier mark Out)
    (contextRooms : ∀ R ι (A : ControlledPacketTests F b (Ctx.plan R).working ι), Ctx.familyRooms R ι A →
      A.InAngularRooms ∧ Ctx.carrier.Carries A)
    (main : TerminalMarksFree Out.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l))
    (responses : S.ReservedNativeControlledReplies regime prepare coherence V) :
    RoomComplexPathSupply Out (S.datum regime prepare order coherence) := by
  let base := S.complexPathsOfReservedControlledReplies regime prepare coherence V level marked atMarks
    contextRooms main backgrounds
    (ReservedNativeControlledReplies.to_reserved S regime prepare coherence V responses)
  let rooms := S.reservedSampleRooms regime prepare coherence
  have samples := S.reservedMarkedSamples regime prepare coherence V level marked atMarks contextRooms main backgrounds
  exact {
    base with
    evaluations := S.reservedMarkedOffers regime prepare coherence V mark
    controlled_response := by
      intro R Q ready ι A seed covers room taylor
      obtain ⟨O, offer, admitted, rest⟩ := responses R Q ready ι A seed covers
        (rooms.family_of Q ι A room) taylor
      exact ⟨O, Or.inl offer, rooms.selected_angular Q ι O.family admitted (fun i => (O.evaluation i).flag), rest⟩
    lifts := by
      intro R Q ready ι A E accepted covers room taylor atoms jets μ
      obtain ⟨K, H, names, lift⟩ := samples R Q ready ι A E accepted covers room taylor atoms jets μ
      refine ⟨K, H, names, fun points anchor small far domain inside occurs nonreal incident ordinary => ?_⟩
      obtain ⟨L, request, newRoom, again, kept, _, _, zero, affine⟩ :=
        lift points ⟨anchor, small, far, domain, inside, occurs, nonreal, incident, ordinary⟩
      exact ⟨L, request, newRoom, again, kept, zero, affine⟩ }

/-- The marked lift is available on exactly the rooms and ready requests of the constructed supply. -/
theorem exists_markedComplexPathsOfReservedNativeControlledReplies {mark : (ℂ → Fin k → ℂ) → Bool → Fin m → Tag}
    (level : order = Ctx.coherenceOrder)
    (marked : MarkedSamples mark V.rooms V.evaluations V.ready)
    (atMarks : ReadsAtMarks Ctx.carrier mark Out)
    (contextRooms : ∀ R ι (A : ControlledPacketTests F b (Ctx.plan R).working ι), Ctx.familyRooms R ι A →
      A.InAngularRooms ∧ Ctx.carrier.Carries A)
    (main : TerminalMarksFree Out.toPacketAtlas)
    (backgrounds : ∀ l, TerminalMarksFree (Out.backgroundAtlas l))
    (responses : S.ReservedNativeControlledReplies regime prepare coherence V) :
    ∃ U : RoomComplexPathSupply Out (S.datum regime prepare order coherence),
      MarkedSamples mark U.rooms U.evaluations U.ready :=
  ⟨S.markedComplexPathsOfReservedNativeControlledReplies regime prepare coherence V level marked atMarks
    contextRooms main backgrounds responses,
    S.reservedMarkedSamples regime prepare coherence V level marked atMarks contextRooms main backgrounds⟩

#print axioms markedComplexPathsOfReservedNativeControlledReplies
#print axioms exists_markedComplexPathsOfReservedNativeControlledReplies
#print axioms reservedMarkedSamples

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.PreparedAnsweredSetup
