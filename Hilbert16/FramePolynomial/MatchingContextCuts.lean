import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.CleanRoom.Calculus.MatchingPrefixCuts
import Hilbert16.FramePolynomial.HeldContextItems
import Hilbert16.OwningSymbols.FiniteRequestUnion
/-! # Matching cuts at a selected frame context

Source: 03-separation.tex:132–147,191–205; 04-calculus.tex:141–158,291–313.
-/

set_option autoImplicit false

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint
open Hilbert16.CleanRoom.Series (closeNewChildren closeNewChildren_held)
open Hilbert16.OwningSymbols (unionReq)

/-- Extending the frame output by its matching
new cuts preserves the paid demands of the selected context. -/
theorem heldDemandsKept_matchingContext {T : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : PacketCore T F n b}
    {S O Q : PacketRequest m n k b}
    (refines : S.Refines O)
    (held : HeldDemandsKept (S.frameOverlay O) Q) :
    HeldDemandsKept O (unionReq O (unionReq Q (closeNewChildren C O Q))) :=
  heldDemandsKept_contextUnion refines held
    (closeNewChildren_held (heldDemandsKept_of_frameOverlay refines held))

#print axioms heldDemandsKept_matchingContext

end Hilbert16.FramePolynomial
