import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.OverlayRequests
import Hilbert16.Blueprint.FlagCalculus.PacketFamilyWeakening
import Hilbert16.Blueprint.FlagCalculus.PreparedBoundsOutputData
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.PreparedWeakening
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketBounds
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Pending.OverlayRefinesRight
import Hilbert16.Blueprint.Systems

/-!
# `PreparedScaleLossTransport`

One declaration of `Hilbert16.Blueprint.FlagCalculus.FramePackage`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace FramePolynomialPacket

variable {s : ℕ} {C : PacketCore Tag F n b} {A : PacketTuple C s} {p : PacketPolynomial s}

end FramePolynomialPacket

/-- A full map transports the factor bounds at every modulus: on every controlled base family with
differentiated bounds, whose prepared labels grow at `K` and whose request has side weight at least
the map's need, the output evaluations on the overlay family have bounds that keep the base's safe
columns, losses, sources and joins (`PreparedBoundsOutput`), and whose factors are bounded
wherever the base's factors and the current scales are, at every modulus, with the same join
weight (`CrossFactorTransport`). This carries the cross clause of a joint tuple from the map's
source packet to its output in both directions of a pair: the output's factors at another
member's sources from the source packet's factors there, and another member's factors at the
output's sources from those at the base sources containing them (the cost is kept at a cutoff,
the reserved join precision at a join). It is a property of a map beside
`PreparedPacketEvaluationMap.boundsOfBase`, whose `losses` holds only at the base bounds' own
modulus.
Source: 03-separation.tex:174–204; 04-calculus.tex:245–313,407–429. -/
def PreparedScaleLossTransport {C Q : PacketCore Tag F n b}
    (M : PreparedPacketEvaluationMap C Q) : Prop :=
  ∀ (ι : Type) (R O : PacketRequest m n k b) (hPO : (M.prepare R).Refines O)
    (A_base : ControlledPacketTests F b O ι)
    (E_base : ∀ i, PacketEvaluation C (A_base.test i)) (K : ℝ)
    (B : DifferentiatedPacketBounds A_base E_base),
    PacketLabelGrowth A_base E_base (M.prepare R) K →
    M.sideNeed R K ≤ R.minimumSideWeight →
    ∃ B' : DifferentiatedPacketBounds
      (A_base.weaken (PacketRequest.overlay_refines_right ((M.refines R).trans hPO)) rfl)
      (fun i => preparedOverlayEvaluation M.prepare M.refines M.evaluateOn hPO (E_base i)),
      PreparedBoundsOutput B B' ∧ CrossFactorTransport B B'
