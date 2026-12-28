import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.PacketCalculus.PolyPacket

/-!
# `packet_polynomial_calculus`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Arithmetic`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace PacketPolynomial

end PacketPolynomial

namespace Packages

/-- Finite unions and successive-prefix convolution control the supports;
extra finite transition depth pays products with raw growing factors. All
sources and safe-column bounds retain controlled-family uniformity.
Source: 04-calculus.tex:245–313. -/
theorem packet_polynomial_calculus (C : PacketCore Tag F n b) (D : PacketData C)
    (V : PacketPathSupply C D) {s : ℕ} (A : PacketTuple C s)
    (evalMap : ∀ i, PreparedPacketEvaluationMap C (A.core i)) (p : PacketPolynomial s) :
    Nonempty (PolynomialPacket A p) := by apply (config := {allowSynthFailures := true}) @_root_.Hilbert16.Blueprint.Packages.packet_polynomial_calculus_proof <;> assumption
