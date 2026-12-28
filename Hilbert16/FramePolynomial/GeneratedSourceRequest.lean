import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.BackgroundPreparation
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
set_option autoImplicit false
noncomputable section
namespace Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.PacketCalculus
  Hilbert16.OrdinaryPacketPackages
variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- The original transition closure followed by polynomial and background
source preparation. Source: 04-calculus.tex:46–77,95–109. -/
def framePolyGeneratedSourceRequest {C : PacketCore Tag F n b} (A : PacketTuple C s)
    (p : PacketPolynomial s) (R : PacketRequest m n k b) : PacketRequest m n k b :=
  frameBackgroundSourceRequest C (polyOrdinarySourceRequest A p (polyTransitionClosure A p R))
end Hilbert16.FramePolynomial
