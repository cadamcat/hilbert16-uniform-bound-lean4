import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationConstruction
/-! # The finite normalization and squares recipe of a retained terminal scalar -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- The finite sum of the squares of all residual operands, including the
empty sum. Source: `11-counting.tex:872–879`; `04-calculus.tex:245–313`. -/
def squaresPolynomial (s : ℕ) : PacketPolynomial s :=
  (Finset.univ.toList.map
    (fun j : Fin s => PacketPolynomial.mul (PacketPolynomial.input j)
      (PacketPolynomial.input j))).foldl PacketPolynomial.add
    (PacketPolynomial.constant 0)

/-- Keep every residual normalization and the actual sum-of-squares operation
on these same normalized fields. The primitive recipe of the raw operands is
a separate input; this record makes no primitive-library membership assertion.
Source: `11-counting.tex:872–894`; `04-calculus.tex:245–354,1089–1118`. -/
structure ResidualScalarRecipe {Tag : Type} {m n k s : ℕ}
    {F : FlagSignature m k} {b : Space n} (C : RealPacketField Tag F n b)
    (raw normalized : Fin s → RealPacketField Tag F n b)
    (exponent : Fin s → Retest.FlagExponent m) (scalar : RealPacketField Tag F n b) where
  normalization : ∀ j, ResidualNormalizationRecipe (raw j) (exponent j) (normalized j)
  squares : RealPolynomialRecipe C normalized (squaresPolynomial s) scalar

end Hilbert16.TerminalModels.TerminalRecipe
