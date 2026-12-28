import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems

/-!
# `atom`

One declaration of `Hilbert16.Blueprint.FlagCalculus.FramePackage`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace FramePolynomialPacket

variable {s : ℕ} {C : PacketCore Tag F n b} {A : PacketTuple C s} {p : PacketPolynomial s}

/-- The polynomial packet as a frame packet. -/
def atom (P : FramePolynomialPacket A p) : FrameAtom C where
  core := P.core
  backgroundAtlas_frame := P.backgroundAtlas
  background_frame := P.background
  logarithm_frame := P.logarithm
  realLift_frame := P.lift
  freeDomain_frame := P.free_domain
