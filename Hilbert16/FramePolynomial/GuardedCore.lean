import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FiniteSourcePlans
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.ContextBaseGuardCore
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.GeneratedSourceRequest
import Hilbert16.FramePolynomial.ItemGuardCore
import Hilbert16.FramePolynomial.SourceItemCore
import Hilbert16.OrdinaryPacketPackages.Pending.FittedSourcePlan
/-! # Polynomial cores with fixed guards and completed source lists

Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109,245–313.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- Add the guards of the complete original base lists, then complete source
lists for that guarded core. The tuple, polynomial and original domain
assignment are retained. Source: 04-calculus.tex:46–77,95–109,245–313. -/
def framePolyGuardedCore (A : PacketTuple C s) (p : PacketPolynomial s) :
    PacketCore Tag F n b :=
  frameSourceItemCore
    (frameContextBaseGuardCore (framePolyCore A p) (framePolyInitialSourceDomains A p))

/-- The fitted control plan of the guarded polynomial core uses its unchanged
source trees and original ordinary domain.
Source: 03-separation.tex:91–112; 04-calculus.tex:46–77,95–109. -/
def framePolyGuardedControlPlan (A : PacketTuple C s) (p : PacketPolynomial s)
    (R : PacketRequest m n k b) : PlannedPacketRequest (framePolyGuardedCore A p) R :=
  itemGuardPlan (framePolyInitialSourceDomains A p)
    (fittedSourcePlan (framePolyCore A p) R 1 one_pos).toPlannedPacketRequest

/-- Copy every evaluation field of the original polynomial core to the guarded
core, retaining the same raw functions, lifts and cutoff evaluations.
Source: 04-calculus.tex:95–109,245–313. -/
def framePolyGuardedEvaluation (A : PacketTuple C s) (p : PacketPolynomial s)
    {R : PacketRequest m n k b} {T : PacketTest F n b R}
    (E : PacketEvaluation (framePolyCore A p) T) :
    PacketEvaluation (framePolyGuardedCore A p) T :=
  itemGuardEvaluation (framePolyCore A p) (framePolyInitialSourceDomains A p) E

end Hilbert16.FramePolynomial
