import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.MonomialPacket

/-!
# `packet_exponential_monomial`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Symbols`, in its own module so that it can import the module that proves it.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Packages

/-- Translate only strictly later dependent rates, reduce their powers by
the exact triangular flag equations, and use finite Taylor coefficients to
construct the raw monomial's differentiated packet tree.
Source: 04-calculus.tex:315–354. -/
theorem packet_exponential_monomial (C : PacketCore Tag F n b) (D : PacketData C)
    (V : PacketPathSupply C D) (γ : Space m) : Nonempty (MonomialPacket C γ) := by apply (config := {allowSynthFailures := true}) @_root_.Hilbert16.Blueprint.Packages.packet_exponential_monomial_proof <;> assumption
