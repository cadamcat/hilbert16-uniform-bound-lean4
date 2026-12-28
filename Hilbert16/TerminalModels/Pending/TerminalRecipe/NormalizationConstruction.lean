import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
/-! # The retained current-monomial normalization of each terminal residual -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

variable {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}

/-- A formally zero residual uses the unchanged packet; a shifted residual
uses the actual polynomial product with its canonical current monomial.
Source: `11-counting.tex:872–879`; `04-calculus.tex:315–354,1089–1118`. -/
inductive ResidualNormalizationRecipe (P : RealPacketField Tag F n b) :
    Retest.FlagExponent m → RealPacketField Tag F n b → Type 1 where
  | unchanged : ResidualNormalizationRecipe P 0 P
  | shifted {exponent : Retest.FlagExponent m} {Q : RealPacketField Tag F n b}
      (recipe : MonomialProductRecipe P Q exponent) :
      ResidualNormalizationRecipe P exponent Q

end Hilbert16.TerminalModels.TerminalRecipe
