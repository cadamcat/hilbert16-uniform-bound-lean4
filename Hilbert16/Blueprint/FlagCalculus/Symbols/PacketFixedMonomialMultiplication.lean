import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomialCalculus
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacketTuple
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacketTupleEvalMap
import Hilbert16.Blueprint.FlagCalculus.Symbols.PacketExponentialMonomial
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport

/-!
# `packet_fixed_monomial_multiplication`

One declaration of `Hilbert16.Blueprint.FlagCalculus.Symbols`, in its own module.
-/

noncomputable section

namespace Hilbert16.Blueprint

open Set Filter
open scoped Topology

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

namespace Packages

end Packages

/-- Multiplication by a fixed real exponential monomial composes the symbol
construction with raw arithmetic, retaining the monomial's translated tree. -/
theorem packet_fixed_monomial_multiplication (C : PacketCore Tag F n b)
    (D : PacketData C) (V : PacketPathSupply C D) (γ : Space m) :
    ∃ M : MonomialPacket C γ,
      ∃ P : PolynomialPacket (monomialPacketTuple C D V M) (.mul (.input 0) (.input 1)),
        ∀ sign, (P.core.tree.array sign).toHahnSeries =
          (C.tree.array sign).toHahnSeries * (M.core.tree.array sign).toHahnSeries := by
  let M := (Packages.packet_exponential_monomial C D V γ).some
  let A := monomialPacketTuple C D V M
  let P := (Packages.packet_polynomial_calculus C D V A
    (monomialPacketTupleEvalMap C D V M) (.mul (.input 0) (.input 1))).some
  exact ⟨M, P, P.formal⟩
