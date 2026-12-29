import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket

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
