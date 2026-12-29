import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow

/-!
# `FramePolynomialPacket`

One declaration of `Hilbert16.Blueprint.FlagCalculus.FramePackage`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A real polynomial in packets on the context's frame: an actual packet, again on the frame,
with packet data and path supply, the stated central and real identity, and exactly the finite
formal convolution. It carries no evaluation map from the context; its estimates are those of a
frame library packet.
Source: 04-calculus.tex:245–313. -/
structure FramePolynomialPacket {s : ℕ} {C : PacketCore Tag F n b}
    (A : PacketTuple C s) (p : PacketPolynomial s) where
  core : PacketCore Tag F n b
  data : PacketData core
  path_supply : PacketPathSupply core data
  backgroundAtlas : core.backgroundAtlas = C.backgroundAtlas
  background : core.background = C.background
  logarithm : core.logarithm = C.logarithm
  lift : core.realLift = C.realLift
  free_domain : core.freeDomain = C.freeDomain
  actual : PacketCentralOperation A core p.eval
  formal : ∀ sign, (core.tree.array sign).toHahnSeries =
    p.series (fun i => (A.core i).tree.array sign)
