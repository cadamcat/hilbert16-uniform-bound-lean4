import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Plan
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# The ordinary room of the frame polynomial plan

Source: 04-calculus.tex:59–63,245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/- The overlay takes its room from the planned context request. Its larger
box lies in the polynomial control room by framePolyControl_refines_base.
The fitted source plan places that room in the same core's ordinary domain. -/
/-- **The ordinary room of the frame polynomial plan** lies in the polynomial core's ordinary domain.
Source: 04-calculus.tex:59–63,245–313. -/
theorem framePolyPlan_ordinaryRoom {C : PacketCore Tag F n b} (A : PacketTuple C s) (p : PacketPolynomial s)
    (D : PacketData C) (prepare : PacketRequest m n k b → PacketRequest m n k b)
    (refines : ∀ R : PacketRequest m n k b, R.Refines (prepare R))
    (Q : PacketRequest m n k b → PacketRequest m n k b)
    (hQ : ∀ R, (polyOrdinarySourceRequest A p (polyTransitionClosure A p R)).Refines (Q R))
    (R : PacketRequest m n k b) (t : Space n)
    (ht : (fun j => (t j : ℂ)) ∈ (framePolyPlan A p D prepare refines Q hQ R).working.ordinary.larger) :
    t ∈ (framePolyCore A p).ordinaryDomain := by
  rcases framePolyControl_refines_base A p D prepare refines Q hQ R with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hlarge, _⟩
  exact (Hilbert16.OrdinaryPacketPackages.fittedSourcePlan
    (framePolyCore A p) R 1 one_pos).ordinary_source t (hlarge ht)

end Hilbert16.FramePolynomial
