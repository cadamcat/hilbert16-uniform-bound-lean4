import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.FrameOverlay
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Plan
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus Set

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n} {s : ℕ}

/-- Polynomial targets on a frame overlay give context targets on its unchanged
ordinary room, with the same points, branches and flag sequence.
Source: 03-separation.tex:78–112; 04-calculus.tex:95–127,245–313. -/
def framePolyTargetsToContext {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s)
    (R O : PacketRequest m n k b)
    (T : PacketTargets (framePolyCore A p) (R.frameOverlay O)) : PacketTargets C O := by
  let T' : PacketTargets (polyOrdinaryTerminalCore A p) (R.frameOverlay O) := { T with }
  exact PacketTargets.ofRestrictionSmaller (W := R.frameOverlay O) (O := O)
    (polyOrdinaryCentralOperation A p).restriction Subset.rfl T'

end Hilbert16.FramePolynomial
