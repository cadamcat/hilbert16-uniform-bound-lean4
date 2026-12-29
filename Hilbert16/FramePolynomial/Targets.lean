import Hilbert16.Blueprint.FlagCalculus.Arithmetic.OfRestrictionSmaller
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.FramePolynomial.Plan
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
