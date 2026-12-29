import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.Pending.SourceItemPlanFit
/-! # Later fits for payload polynomial control plans

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–158.
-/

noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus Set
open Hilbert16.OrdinaryPacketPackages (fittedSourcePlan)
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Payload guards preserve the original control request exactly.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–158. -/
theorem framePolyPayloadControlPlan_working_eq {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) (Z : ItemDomainLists m n b)
    (D : PacketData C) (R : PacketRequest m n k b) :
    (framePolyPayloadControlPlan A p Z R).working =
      (framePolyControlPlan A p D R).working :=
  (itemGuardPlan_working (framePolyPayloadLists A p Z) (framePolyGuardedControlPlan A p R)).trans
    (itemGuardPlan_working (framePolyInitialSourceDomains A p) (framePolyControlPlan A p D R))

end Hilbert16.FramePolynomial
