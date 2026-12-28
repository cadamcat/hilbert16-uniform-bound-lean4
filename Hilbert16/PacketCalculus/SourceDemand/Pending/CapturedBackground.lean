import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.LooseSourceTuples
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.SourceControlledBounds
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.Pending.PolyPlannedEstimates
import Hilbert16.PacketCalculus.PolyAvailability
import Hilbert16.PacketCalculus.PolyBounds
import Hilbert16.PacketCalculus.PolyRawInput
import Hilbert16.PacketCalculus.PolySources
import Hilbert16.PacketCalculus.PolynomialNextRequest
import Hilbert16.PacketCalculus.PreparedEvaluation
import Hilbert16.PacketCalculus.SourceDemand.CapSensitivity
import Hilbert16.PacketCalculus.SourceDemand.PolynomialPlan
import Hilbert16.PacketCalculus.SourceDemand.PolynomialRequests
import Hilbert16.PacketCalculus.SourceDemand.PolynomialResponse
import Hilbert16.PacketCalculus.SourceDemand.PolynomialSeeds
namespace Hilbert16.PacketCalculus.SourceDemand

open Hilbert16.Blueprint

/- Differentiated polynomial bounds copy the base background truncation.
The copied truncation is the base transition at the overlay's transition
membership. Source: 04-calculus.tex:245–313. -/
private theorem polyDifferentiatedBoundsOfBase_background_truncation
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) {S Q : PacketRequest m n k b}
    (hPO : (polyPrepReq A evalMap p S).Refines Q)
    (ι : Type) (A₂ : ControlledPacketTests F b Q ι)
    (E₂ : ∀ i, PacketEvaluation C (A₂.test i))
    (B₂ : DifferentiatedPacketBounds A₂ E₂)
    (H : PolyRawInput A evalMap p hPO ι A₂ E₂ B₂)
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ (S.overlay Q).transitions) (matchAt : t.Matches sign j 0) :
    ((polyDifferentiatedBoundsOfBase A evalMap p hPO ι A₂ E₂ B₂ H).background_transition
        l sign j t ht matchAt).truncation =
      (B₂.background_transition l sign j t
        ((PacketRequest.overlay_refines_right
          (((polyOrdinaryEvaluationMap { A with evaluationMap := evalMap } p).refines S).trans
            hPO)).2.2.2.2.2.2.1 t ht) matchAt).truncation := rfl

/-
Unfold polyCapturedPlannedResponse and polyCapturedPreparedPlan.
The output background truncation is the SAME named base response's
truncation. Rewrite D.planned_background at polyCapturedBaseRequest
on polyTestsRetype A' and polynomialSeedToBase A' E; proof irrelevance
identifies the two transition-membership arguments.
Source: 04-calculus.tex:245–313.
-/
set_option maxHeartbeats 8000000 in
theorem polyCapturedPlannedBackground {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} {C : PacketCore Tag F n b} {s : ℕ}
    (A : PacketTuple C s) (evalMap : ∀ i, LooseEvaluationMap C (A.core i))
    (p : PacketPolynomial s) (D : PacketData C)
    (R : PacketRequest m n k b) (ι : Type)
    (A' : ControlledPacketTests F b (polyCapturedPreparedPlan A evalMap p D R).working ι)
    (h : A'.Covers (polyCapturedPreparedPlan A evalMap p D R).comparisons)
    (hr : polyCapturedFamilyRooms A evalMap p D R ι A')
    (E : ∀ i, PacketFlagEvaluation (polyOrdinaryTerminalCore A p) (A'.test i))
    (l : Fin m) (sign : Bool) (j : Fin m) (t : TransitionRequest m)
    (ht : t ∈ (polyCapturedPreparedPlan A evalMap p D R).working.transitions) (matchAt : t.Matches sign j 0) :
    ((polyCapturedPlannedResponse A evalMap p D R ι A' h hr E).bounds.background_transition
      l sign j t ht matchAt).truncation =
      (polyCapturedPreparedPlan A evalMap p D R).backgroundTruncation l sign j t ht matchAt := by
  let base := polyCapturedBaseRequest A evalMap p D R
  apply Eq.trans
  · apply polyDifferentiatedBoundsOfBase_background_truncation
  · apply Eq.trans
    · apply D.planned_background
    · exact congrArg (fun hh => (D.plan base).backgroundTruncation l sign j t hh matchAt)
        (Subsingleton.elim _ _)

end Hilbert16.PacketCalculus.SourceDemand
