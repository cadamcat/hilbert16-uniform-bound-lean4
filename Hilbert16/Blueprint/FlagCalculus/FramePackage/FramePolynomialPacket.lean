import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport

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
