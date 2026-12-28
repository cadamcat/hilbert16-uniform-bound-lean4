import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextBaseGuardCore
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GuardedCore
import Hilbert16.FramePolynomial.ItemGuardCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.SourceItemPlanFit
import Hilbert16.FramePolynomial.SourceItemCore
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.Retest.FormalArray
/-! # Later fits for payload polynomial control plans

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–158.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus Set
open Hilbert16.OrdinaryPacketPackages (fittedSourcePlan)
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- The fitted plan of a core with one more layer of item domains has the same working request. -/
private theorem fittedSourcePlan_itemGuard_working (C : PacketCore Tag F n b)
    (X : ItemDomainLists m n b) (R : PacketRequest m n k b) :
    (fittedSourcePlan (itemGuardCore C X) R 1 one_pos).working =
      (fittedSourcePlan C R 1 one_pos).working := rfl

/-- The fit of a frame overlay on the later room is the fit of the overlay whose second
request has that room: both read the same items and the same room. -/
private theorem ordinaryRoomFits_overlay_withRoom (C : PacketCore Tag F n b)
    (X K O R' : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits C ((X.frameOverlay O).withRoom R'.ordinary) R') :
    OrdinaryRoomFits C (X.overlay (O.withRoom R'.ordinary)) (R'.withRoom K.ordinary) :=
  ⟨hfit.1, hfit.2.1, hfit.2.2⟩

/-- Payload guards preserve the original control request exactly.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–158. -/
theorem framePolyPayloadControlPlan_working_eq {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (D : PacketData C) (R : PacketRequest m n k b) :
    (framePolyPayloadControlPlan A p Z R).working =
      (framePolyControlPlan A p D R).working :=
  (itemGuardPlan_working (framePolyPayloadLists A p Z) (framePolyGuardedControlPlan A p R)).trans
    (itemGuardPlan_working (framePolyInitialSourceDomains A p) (framePolyControlPlan A p D R))

private theorem framePolyPayloadControlPlan_working_fitted {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (R : PacketRequest m n k b) :
    (framePolyPayloadControlPlan A p Z R).working =
      (fittedSourcePlan (framePolyPayloadCore A p Z) R 1 one_pos).working :=
  ((itemGuardPlan_working (framePolyPayloadLists A p Z) (framePolyGuardedControlPlan A p R)).trans
    (itemGuardPlan_working (framePolyInitialSourceDomains A p)
      (fittedSourcePlan (framePolyCore A p) R 1 one_pos).toPlannedPacketRequest)).trans
    ((fittedSourcePlan_itemGuard_working (framePolyGuardedCore A p) (framePolyPayloadLists A p Z) R).trans
      (fittedSourcePlan_itemGuard_working (framePolyCore A p) (framePolyInitialSourceDomains A p) R)).symm

/-- The actual payload fit also fits the generated source items at the
restored later control. Completion retains the same finite item provenance,
including the guards of the whole context payload.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–158. -/
theorem framePolyPayloadControlPlan_later_fit {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (K O R' : PacketRequest m n k b)
    (hfit : OrdinaryRoomFits (framePolyPayloadCore A p Z)
      (((framePolyPayloadControlPlan A p Z K).working.frameOverlay O).withRoom R'.ordinary) R') :
    OrdinaryRoomFits (framePolyPayloadCore A p Z)
      ((framePolyPayloadControlPlan A p Z K).working.overlay (O.withRoom R'.ordinary))
      (framePolyPayloadControlPlan A p Z (R'.withRoom K.ordinary)).working := by
  rw [framePolyPayloadControlPlan_working_fitted A p Z K] at hfit ⊢
  rw [framePolyPayloadControlPlan_working_fitted A p Z (R'.withRoom K.ordinary)]
  exact frameSourceItemCore_plan_fit
    (frameContextBaseGuardCore (framePolyGuardedCore A p) (framePolyPayloadLists A p Z))
    K (R'.withRoom K.ordinary) (O.withRoom R'.ordinary)
    (ordinaryRoomFits_overlay_withRoom (framePolyPayloadCore A p Z) _ K O R' hfit)

end Hilbert16.FramePolynomial
