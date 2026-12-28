import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
/-! # The selected current-monomial product with its original operands -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A residual and its current normalizing monomial are literal operands of
one selected polynomial product. The tuple may also contain other residuals,
as in a finite family of frame polynomials. The Taylor unit is retained from
the monomial construction rather than inferred from its real values.
Source: `04-calculus.tex:315–354,1089–1118`; `11-counting.tex:872–894`. -/
structure MonomialProductRecipe (P Q : RealPacketField Tag F n b)
    (exponent : Retest.FlagExponent m) where
  base : RealPacketField Tag F n b
  arity : ℕ
  tuple : PacketTuple base.core arity
  rawIndex : Fin arity
  monomialIndex : Fin arity
  monomial : MonomialPacket P.core (exponentCoordinates m (-exponent))
  taylor_unit : monomial.formalUnit =
    Hilbert16.ExponentialMonomial.taylorUnit P.core (exponentCoordinates m (-exponent))
  raw_core : tuple.core rawIndex = P.core
  raw_data : HEq (tuple.data rawIndex) P.data
  monomial_core : tuple.core monomialIndex = monomial.core
  monomial_data : HEq (tuple.data monomialIndex) monomial.data
  realization : PolynomialRealization tuple
    (.mul (.input rawIndex) (.input monomialIndex)) Q.core Q.data

end Hilbert16.TerminalModels.TerminalRecipe
