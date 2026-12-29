import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.FramePolynomial.Pending.GuardedLibraryEstimates
import Hilbert16.FramePolynomial.PayloadAnchorCopy
/-! # Histories and anchors on polynomial cores with retained payloads

Source: 03-separation.tex:78–112,1211–1287;
04-calculus.tex:46–77,95–158,245–313.
-/

noncomputable section
namespace Hilbert16.FramePolynomial.PayloadAvailability
open Hilbert16.Blueprint Hilbert16.PacketCalculus
variable {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}

private def pathStateWithEvaluation {P Q : PacketCore Tag F n b}
    (S : PacketPathState P) (evaluation : ∀ i, PacketEvaluation Q (S.family.test i))
    (bounds : DifferentiatedPacketBounds S.family evaluation) : PacketPathState Q where
  request := S.request
  family := S.family
  evaluation := evaluation
  bounds := bounds

/-- Keep the entire finite state while copying its differentiated bounds. -/
def pathState {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (S : PacketPathState (framePolyCore A p))
    (bounds : DifferentiatedPacketBounds S.family
      (fun u => framePolyPayloadEvaluation A p Z (framePolyGuardedEvaluation A p (S.evaluation u)))) :
    PacketPathState (framePolyPayloadCore A p Z) :=
  pathStateWithEvaluation S _ bounds

/-- Payload lists do not change the working request. -/
theorem working_eq {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (D : PacketData C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (R : PacketRequest m n k b) :
    (framePolyPayloadPlan A p Z D prepare refines Q hQ R).working =
      (framePolyPlan A p D prepare refines Q hQ R).working :=
  (itemGuardPlan_working (framePolyPayloadLists A p Z) (framePolyGuardedPlan A p D prepare refines Q hQ R)).trans
    (itemGuardPlan_working (framePolyInitialSourceDomains A p) (framePolyPlan A p D prepare refines Q hQ R))

/-- Payload lists do not change the finite numerical comparisons. -/
theorem comparisons_eq {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (D : PacketData C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (R : PacketRequest m n k b) :
    (framePolyPayloadPlan A p Z D prepare refines Q hQ R).comparisons =
      (framePolyPlan A p D prepare refines Q hQ R).comparisons :=
  (itemGuardPlan_comparisons (framePolyPayloadLists A p Z) (framePolyGuardedPlan A p D prepare refines Q hQ R)).trans
    (itemGuardPlan_comparisons (framePolyInitialSourceDomains A p) (framePolyPlan A p D prepare refines Q hQ R))

/-- Copy the original availability to the actual payload plan. -/
def ofSource {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (D : PacketData C)
    (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (V : PacketAvailability (framePolyCore A p) (framePolyPlan A p D prepare refines Q hQ))
    (bounds : ∀ S : PacketPathState (framePolyCore A p),
      DifferentiatedPacketBounds S.family
        (fun u => framePolyPayloadEvaluation A p Z (framePolyGuardedEvaluation A p (S.evaluation u)))) :
    PacketAvailability (framePolyPayloadCore A p Z)
      (framePolyPayloadPlan A p Z D prepare refines Q hQ) :=
  ItemGuard.availabilityTwice (framePolyCore A p) (framePolyInitialSourceDomains A p)
    (framePolyPayloadLists A p Z) V bounds

end Hilbert16.FramePolynomial.PayloadAvailability
