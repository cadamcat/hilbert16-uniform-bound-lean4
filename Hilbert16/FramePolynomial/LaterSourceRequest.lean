import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.Plan
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.RequestUnion
/-!
# Later context requests with a prescribed ordinary room

Source: 03-separation.tex:91–112,1211–1287; 04-calculus.tex:34–77,101–109.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint

variable {m n k : ℕ} {b : Space n}

/-- Combine the old context request, later output and its prepared demands,
while keeping the later output's ordinary room and angular buffer powers.
Source: 03-separation.tex:91–112; 04-calculus.tex:34–77,101–109. -/
def frameLaterSourceRequest (O R' B : PacketRequest m n k b) : PacketRequest m n k b :=
  { OwningSymbols.unionReq O (OwningSymbols.unionReq R' B) with
    ordinary := R'.ordinary
    angularBufferPowers := R'.angularBufferPowers }

end Hilbert16.FramePolynomial
