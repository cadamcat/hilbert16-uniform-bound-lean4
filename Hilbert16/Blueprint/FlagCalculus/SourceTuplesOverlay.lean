import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.OverlayBackgroundFit
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparationRoomFitClause
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedRoomFit
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.SourceTuplesBase
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OrdinaryAnchorProfileTransport
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.RequestShape
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.CertifiedBackground
/-! # Overlay anchor production of tuples with prepared evaluations -/

noncomputable section

namespace Hilbert16.Blueprint

/-- Transport `UniformAnchorGeometry` along `IndependentAnchorTests.ofPreparedEvaluationMap`.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def UniformAnchorGeometry.ofPreparedEvaluationMap
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b} {S W O : PacketRequest m n k b}
    {targets : PacketTargets Q W} {expressions : List (RateExpression m)}
    (P : PacketRestriction C Q) (M : PreparedPacketEvaluationMap C Q)
    (hMO : (M.prepare S).Refines O) (hWO : W.Refines O)
    (htaylor : W.taylorOrder = O.taylorOrder)
    (hsmall : W.ordinary.smaller ⊆ O.ordinary.smaller)
    (hlabels : W.labels ⊆ S.labels)
    (huses : ∀ u ∈ W.domainUses, u ∈ S.domainUses)
    {I : IndependentAnchorTests (targets.ofRestrictionSmaller P hsmall) expressions}
    (G : UniformAnchorGeometry I)
    (hM : PreparedCoverageTransport M.prepare M.refines M.evaluateOn) (hB : W.backstep = O.backstep) :
    UniformAnchorGeometry
      (I.ofPreparedEvaluationMap P M hMO hWO htaylor hsmall hlabels huses hM) :=
  G.ofSameGeometry (fun q => (I.family.test q).weaken_commonStart_of_backstep hWO hB) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) hWO.2.2.2.2.2.2.2.2.2.2.1

/-- Transport `UniformAnchorGeometry` along `IndependentAnchorTests.ofOverlayEvaluationMap`.
See 03-separation.tex:91–112 and 04-calculus.tex:46–77,95–109. -/
def UniformAnchorGeometry.ofOverlayEvaluationMap
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b} {S O : PacketRequest m n k b}
    {targets : PacketTargets Q (S.overlay O)}
    {expressions : List (RateExpression m)}
    (P : PacketRestriction C Q) (M : PreparedPacketEvaluationMap C Q)
    (hMO : (M.prepare S).Refines O)
    {I : IndependentAnchorTests
      (targets.ofRestrictionSmaller P
        (show (S.overlay O).ordinary.smaller ⊆ O.ordinary.smaller from Set.Subset.rfl))
      expressions}
    (G : UniformAnchorGeometry I)
    (hM : PreparedCoverageTransport M.prepare M.refines M.evaluateOn) :
    UniformAnchorGeometry (I.ofOverlayEvaluationMap P M hMO hM) :=
  G.ofSameGeometry (fun q => (I.family.test q).weaken_commonStart_of_backstep
      (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)) rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
    (PacketRequest.overlay_refines_right ((M.refines S).trans hMO)).2.2.2.2.2.2.2.2.2.2.1

/-- Availability for a planned request family constructed via
`PlannedPacketRequest.ofOverlay` and `M : PreparedPacketEvaluationMap C Q`,
from a base-bounds lift `boundsOfBase` that receives
`B_base : DifferentiatedPacketBounds A_base E_base` on `C`.
Source: `03-separation.tex:132–147,1107–1115`, `04-calculus.tex:291–313`. -/
def PlannedPacketRequest.ofOverlay_availability_of_baseBounds
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {C Q : PacketCore Tag F n b}
    {plan_C : ∀ R, PlannedPacketRequest C R}
    (V : PacketAvailability C plan_C)
    (P : PacketRestriction C Q)
    (M : PreparedPacketEvaluationMap C Q)
    (P₀ : ∀ R : PacketRequest m n k b, PlannedPacketRequest Q R)
    (prep_controlsSame : ∀ R : PacketRequest m n k b, (M.prepare (P₀ R).working).ControlsSame R)
    (src_transitions : ∀ R, PacketRequest.KeepsJoinedTransitions R (P₀ R).working)
    (origins : OverlayHistory.ItemReceipt V (fun R => (P₀ R).working)
      (fun R => M.prepare (P₀ R).working))
    (boundsOfBase : ∀ (ι : Type) {R O : PacketRequest m n k b}
      (hPO : (M.prepare (P₀ R).working).Refines O)
      (A_base : ControlledPacketTests F b O ι)
      (E_base : ∀ i, PacketEvaluation C (A_base.test i)),
      DifferentiatedPacketBounds A_base E_base →
      Nonempty (DifferentiatedPacketBounds
        (A_base.weaken
          (PacketRequest.overlay_refines_right ((M.refines (P₀ R).working).trans hPO)) rfl)
        (fun i => M.evaluateOverlay hPO (E_base i))))
    (hM : PreparedCoverageTransport M.prepare M.refines M.evaluateOn) :
    PacketAvailability Q (fun R =>
      (P₀ R).ofOverlay (plan_C (M.prepare (P₀ R).working))
        ((M.refines (P₀ R).working).trans (plan_C (M.prepare (P₀ R).working)).refines)
        (prep_controlsSame R)) :=
  PlannedPacketRequest.ofOverlay_availability V P M P₀ prep_controlsSame src_transitions origins
    (fun h =>
      (boundsOfBase Unit h.prep_refines
        (V.state h.baseHistory).family
        (V.state h.baseHistory).evaluation
        (V.state h.baseHistory).bounds).some)
    hM

end Hilbert16.Blueprint
