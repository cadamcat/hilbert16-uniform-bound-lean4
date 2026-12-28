import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.CarriedFamilies
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PlannedCuts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.AngularSelectedCutoffReply
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorPlan
import Hilbert16.CleanRoom.Calculus.ScheduledAnchorStates
import Hilbert16.CleanRoom.Calculus.ScheduledGuardedAdvance
import Hilbert16.CleanRoom.Calculus.ScheduledScalarData
import Hilbert16.CleanRoom.Calculus.TargetEstimatesFrom
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.Tools.JointLawReserveRequests
import Hilbert16.CleanRoom.Tools.JointLawWorkingCuts
import Hilbert16.CleanRoom.Tools.PreparedMemberContinuation
import Hilbert16.CleanRoom.Tools.PreparedMemberDatum
import Hilbert16.RequestRooms.AngularRooms
/-! # Literal responses on the reserved fitted room

The selected cutoff response retains its planned cuts after fitting
the native ordinary room. Its actual evaluation has the prescribed
marks and all label bounds of the paid working request.
Source: `03-separation.tex:91–112,142–147,191–205`;
`04-calculus.tex:34–77,223–241,505–537,795–817`. -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledNativePlan

open Set Hilbert16.Blueprint Hilbert16.InversePackets.DatumEstimates Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom.JointGrowth Hilbert16.FramePolynomial

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {carrier : FamilyCarrier Out}
  {growth : PacketRequest m n k b → ℝ} {near : Set (ComplexSpace n)} {ctx : PacketData C}
  {P : ScheduledScalarData carrier Out growth} (S : ScheduledNativePlan ctx P near)

include S in
theorem projects {R : PacketRequest m n k b} {ι : Type} {A : ControlledPacketTests F b R ι}
    (held : carrier.Carries A) : ctx.carrier.Carries A := by
  change CarriedFamily ctx.carrier.room ctx.carrier.background ctx.carrier.sidePower A
  rw [S.room, S.background, S.power]
  exact held

theorem literalReplies (R : PacketRequest m n k b) (ι : Type)
    (B : ControlledPacketTests F b (replyReferenceRequest (S.fitted R).working (S.reserve R) (S.reserve_nonnegative R)) ι)
    (angular : B.InAngularRooms) (held : ctx.carrier.Carries B) :
    let A := B.weaken (refines_replyReference (S.fitted R).working (S.reserve_nonnegative R)) rfl
    ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i),
      ∃ V : FlagPacketResponse A seed, V.family = A ∧ PlannedCuts (S.fitted R) V ∧ V.KeepsJoins ∧
          (∀ L, L.Refines (S.fitted R).working → PacketLabelGrowth V.family V.evaluation L (growth L)) ∧
          ∃ H, CommonFar A H ∧ ResponseAtTargets V H ∧ ResponseSourceLosses V := by
  have fit := (planOnReservedNativeAnchorRoom_controls (S.firstPlan R) ctx (S.reserve R) (S.reserve_nonnegative R)).1
  refine reservedLiteralReply_inOrdinaryRoom (Ctx := ctx) (S.firstPlan R) (S.fitted R).working.ordinary
    fit.2.2.2.2.2.2.2.2.2.2.2.1 fit.exceptAngles.larger
    (S.reserve R) (S.reserve_nonnegative R) S.shape ?_ ι B angular held
  intro indices earlier rooms carried
  dsimp only
  intro seed
  obtain ⟨O, _, _, same, cuts, grows, far⟩ := P.reply (S.first R) indices earlier rooms (S.carries carried) seed
  exact ⟨O, same, cuts, O.keepsJoins_of_family_eq same, grows, far⟩

theorem fittedEvaluation (R : PacketRequest m n k b) {ι : Type}
    (B : ControlledPacketTests F b (replyReferenceRequest (S.fitted R).working (S.reserve R) (S.reserve_nonnegative R)) ι)
    (angular : B.InAngularRooms) (held : ctx.carrier.Carries B) :
    let A := B.weaken (refines_replyReference (S.fitted R).working (S.reserve_nonnegative R)) rfl
    ∀ seed : ∀ i, PacketFlagEvaluation Out (A.test i),
      ∃ (E : ∀ i, PacketEvaluation Out (A.test i)) (_ : DifferentiatedPacketBounds A E),
        (∀ i, (E i).lift = (seed i).lift) ∧
        ∀ Q, Q.Refines (S.fitted R).working → PacketLabelGrowth A E Q (growth Q) := by
  intro A seed
  obtain ⟨O, same, _, _, grows, _⟩ := S.literalReplies R ι B angular held seed
  have move {T : ControlledPacketTests F b (S.fitted R).working ι} (eq : T = A)
      (G : ∀ i, PacketEvaluation Out (T.test i)) (bounds : DifferentiatedPacketBounds T G)
      (lifts : ∀ i sign j, (G i).lift sign j = (seed i).lift sign j)
      (measured : ∀ Q, Q.Refines (S.fitted R).working → PacketLabelGrowth T G Q (growth Q)) :
      ∃ (E : ∀ i, PacketEvaluation Out (A.test i)) (_ : DifferentiatedPacketBounds A E),
        (∀ i, (E i).lift = (seed i).lift) ∧
        ∀ Q, Q.Refines (S.fitted R).working → PacketLabelGrowth A E Q (growth Q) := by
    cases eq
    exact ⟨G, bounds, fun i => funext fun sign => funext (lifts i sign), measured⟩
  exact move same O.evaluation O.bounds O.lifts grows

#print axioms projects
#print axioms literalReplies
#print axioms fittedEvaluation

end Hilbert16.CleanRoom.JointGrowth.ReserveDraft.ScheduledNativePlan
