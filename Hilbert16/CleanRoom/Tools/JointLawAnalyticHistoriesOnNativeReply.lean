import Hilbert16.Blueprint.FlagCalculus.AffineSourceEvaluation
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.RateFamilyPreparation
import Hilbert16.CleanRoom.Calculus.ResponseNumerical
import Hilbert16.CleanRoom.Calculus.ResponseRateWindow
import Hilbert16.CleanRoom.Calculus.Targets
import Hilbert16.CleanRoom.FlagSeeds
import Hilbert16.CleanRoom.JointLaw
import Hilbert16.CleanRoom.Tools.JointLawAnalyticNativeHistories
import Hilbert16.CleanRoom.Tools.JointLawAnchorsFromReadyReply
import Hilbert16.CleanRoom.Tools.JointLawAppendFrame
import Hilbert16.CleanRoom.Tools.JointLawAppendMonomial
import Hilbert16.CleanRoom.Tools.JointLawContextAngularCut
import Hilbert16.CleanRoom.Tools.JointLawContextLowerTaylor
import Hilbert16.CleanRoom.Tools.JointLawContextRoomConstant
import Hilbert16.CleanRoom.Tools.JointLawContextStartRecut
import Hilbert16.CleanRoom.Tools.JointLawCutoffCoverage
import Hilbert16.CleanRoom.Tools.JointLawFiniteDemand
import Hilbert16.CleanRoom.Tools.JointLawLowerNativeAnchors
import Hilbert16.CleanRoom.Tools.JointLawNativeLaterDemand
import Hilbert16.CleanRoom.Tools.JointLawOperationFrame
import Hilbert16.CleanRoom.Tools.JointLawOperationPlans
import Hilbert16.CleanRoom.Tools.JointLawOperationProducers
import Hilbert16.CleanRoom.Tools.JointLawOperationResponse
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomBounds
import Hilbert16.CleanRoom.Tools.JointLawOrdinaryRoomChange
import Hilbert16.CleanRoom.Tools.JointLawOverlayAdmission
import Hilbert16.CleanRoom.Tools.JointLawPolynomialAvailability
import Hilbert16.CleanRoom.Tools.JointLawPolynomialHistoryAdvance
import Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors
import Hilbert16.CleanRoom.Tools.JointLawPolynomialNumericalAnchors
import Hilbert16.CleanRoom.Tools.JointLawPolynomialSeededReply
import Hilbert16.CleanRoom.Tools.JointLawProfiledAnchorTaylor
import Hilbert16.FramePolynomial.Pending.LabelGrowthReindex
import Hilbert16.OrdinaryPacketPackages.RequestRooms
/-! # Linked histories of an actual measured native reply -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom.JointGrowth

open Hilbert16.Blueprint Hilbert16.FramePolynomial
open private polynomialStateOnContext_of_heq from Hilbert16.CleanRoom.Tools.JointLawPolynomialLinkedAnchors

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C Out : PacketCore Tag F n b} {R W : PacketRequest m n k b} {Ctx : PacketData C} {ι : Type}
  {growth : PacketRequest m n k b → ℝ}

/-- The measured analytic response on a fitted native trial gives each
continuing analytic history with its exact original native history.
The actual path, determinations, angles, good contours and every paid
request's growth are read from this same response.
Source: 03-separation.tex:91–112,142–147,191–205,1211–1287;
04-calculus.tex:34–77,95–158,223–241,623–652. -/
theorem analyticHistories_onNativeReply
    (nativeFamily : ControlledPacketTests F b W ι)
    (native : ι → Ctx.availability.History)
    (nativeRequest : ∀ i, (Ctx.availability.state (native i)).request = W)
    (nativeTest : ∀ i, HEq ((Ctx.availability.state (native i)).family.test ()) (nativeFamily.test i))
    (backstep : R.backstep ≤ W.backstep)
    (A : ControlledPacketTests F b R ι) (seed : ∀ i, PacketFlagEvaluation Out (A.test i))
    (same : ∀ i, SamePacketPath (nativeFamily.test i) (A.test i))
    (anchor : ∀ i, (nativeFamily.test i).workingAnchor ≤ (A.test i).workingAnchor)
    (lifts : ∀ i, (seed i).lift = ((Ctx.availability.state (native i)).evaluation ()).lift)
    (angles : ∀ i, (A.test i).geometry.epsilon = (nativeFamily.test i).geometry.epsilon)
    (good : ∀ i sign j u, (A.test i).geometry.commonStart < u →
      ((A.test i).geometry.room sign j).good u = ((nativeFamily.test i).geometry.room sign j).good u)
    (O : FlagPacketResponse A seed) (keeps : O.KeepsJoins)
    (grows : ∀ L, L.Refines R → PacketLabelGrowth O.family O.evaluation L (growth L)) :
    ∃ history : ι → AnalyticNativeHistory (K := Out) Ctx growth,
      (∀ i, (history i).native = native i) ∧
      ∀ i, (history i).state =
        ⟨R, O.family.reindex (fun _ => i), fun _ => O.evaluation i, O.bounds.reindex (fun _ => i)⟩ := by
  let state (i : ι) : PacketPathState Out :=
    ⟨R, O.family.reindex (fun _ => i), fun _ => O.evaluation i, O.bounds.reindex (fun _ => i)⟩
  have mark (i : ι) : PolynomialStateOnContext (state i) (nativeFamily.test i)
      ((Ctx.availability.state (native i)).evaluation ()).lift := by
    have afterAnchor := Hilbert16.CleanRoom.FlagPacketResponse.workingAnchor_le_of_domain O i
    have afterStart : (A.test i).geometry.commonStart ≤ (O.family.test i).geometry.commonStart := by
      rw [(A.test i).geometry_backstep, (O.family.test i).geometry_backstep]
      exact sub_le_sub_right afterAnchor _
    have beforeStart : (nativeFamily.test i).geometry.commonStart ≤ (A.test i).geometry.commonStart := by
      rw [(nativeFamily.test i).geometry_backstep, (A.test i).geometry_backstep]
      exact sub_le_sub (anchor i) backstep
    have onFit : PolynomialStateOnContext (state i) (A.test i) (seed i).lift := by
      refine ⟨O.same_inputs i, afterAnchor, afterStart, funext fun sign => funext (O.lifts i sign), keeps.1 i, ?_⟩
      intro sign j u past
      have startO : ((O.family.test i).geometry.room sign j).start < u := by
        rw [(O.family.test i).geometry.common_start]
        exact past
      have startA : ((A.test i).geometry.room sign j).start < u := by
        rw [(A.test i).geometry.common_start]
        exact afterStart.trans_lt past
      exact keeps.2 i sign j u startO startA
    exact onFit.of_context_readback (same i) (anchor i) beforeStart (lifts i) (congrFun (angles i)) (good i)
  let history (i : ι) : AnalyticNativeHistory (K := Out) Ctx growth := {
    state := state i
    native := native i
    origin := polynomialStateOnContext_of_heq (nativeRequest i) (nativeTest i) rfl (mark i)
    growth := fun L paid => framePolyLabelGrowth_reindex O.family O.evaluation (fun _ => i) L _ (grows L paid) }
  exact ⟨history, fun _ => rfl, fun _ => rfl⟩

#print axioms analyticHistories_onNativeReply

end Hilbert16.CleanRoom.JointGrowth
