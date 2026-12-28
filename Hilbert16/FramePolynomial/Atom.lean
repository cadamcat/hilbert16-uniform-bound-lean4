import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
/-!
# The polynomial core of a frame tuple

The polynomial core of a tuple on the context's frame keeps the context's background atlas,
backgrounds, logarithms, real lift and free domain. Its cutoff rules include the context's and
each input's, so every differentiated input defect retains its own cutoff mechanism.
Source: 04-calculus.tex:245–313.
-/

noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.PacketCalculus

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
  {C : PacketCore Tag F n b} {s : ℕ}

/-- The polynomial core of a tuple as a packet on the context's frame.
Source: 04-calculus.tex:245–313. -/
def framePolyAtom (A : PacketTuple C s) (p : PacketPolynomial s) : FrameAtom C where
  core := framePolyCore A p
  backgroundAtlas_frame := rfl
  background_frame := rfl
  logarithm_frame := rfl
  realLift_frame := rfl
  freeDomain_frame := polyOrdinaryTerminalCore_free_domain A p

end Hilbert16.FramePolynomial
