import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems

/-!
# `FrameAtom.context`

One declaration of `Hilbert16.Blueprint.FlagCalculus.FramePackage`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- The context's own packet as a packet on its frame. -/
def FrameAtom.context (C : PacketCore Tag F n b) : FrameAtom C where
  core := C
  backgroundAtlas_frame := rfl
  background_frame := rfl
  logarithm_frame := rfl
  realLift_frame := rfl
  freeDomain_frame := rfl
