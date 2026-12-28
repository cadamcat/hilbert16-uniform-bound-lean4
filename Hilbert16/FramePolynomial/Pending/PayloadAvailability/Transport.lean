import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedAvailability
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.GuardedPlan
import Hilbert16.FramePolynomial.ItemGuardAnchorCopy
import Hilbert16.FramePolynomial.ItemGuardCore
import Hilbert16.FramePolynomial.PayloadAnchorCopy
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Plan
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-! # Histories and anchors on polynomial cores with retained payloads

Source: 03-separation.tex:78–112,1211–1287;
04-calculus.tex:46–77,95–158,245–313.
-/

set_option autoImplicit false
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

/-- The transport retains every source history and every later choice. -/
theorem retainsSource {C : PacketCore Tag F n b}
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
    let V' := ofSource A p Z D prepare refines Q hQ V bounds
    let V₀ := framePolyGuardedAvailabilityOf A p D prepare refines Q hQ V
    V'.History = V₀.History ∧
      ∃ projection : V'.History → V₀.History,
        Function.Bijective projection ∧
        (∀ h, (V'.state h).request = (V₀.state (projection h)).request ∧
          HEq (V'.state h).family (V₀.state (projection h)).family ∧
          HEq (V'.state h).evaluation
            (fun u => framePolyPayloadEvaluation A p Z ((V₀.state (projection h)).evaluation u))) ∧
        ∀ h (R' : PacketRequest m n k b)
          (hr : LaterRequestExtension (V'.state h).request R')
          (hr₀ : LaterRequestExtension (V₀.state (projection h)).request R')
          (held : HeldDemandsKept (V'.state h).request R')
          (held₀ : HeldDemandsKept (V₀.state (projection h)).request R'),
          projection (V'.next h R' hr held) = V₀.next (projection h) R' hr₀ held₀ := by
  exact ItemGuard.availabilityTwice_retains (framePolyCore A p) (framePolyInitialSourceDomains A p)
    (framePolyPayloadLists A p Z) V bounds

#print axioms ofSource
#print axioms retainsSource

end Hilbert16.FramePolynomial.PayloadAvailability
