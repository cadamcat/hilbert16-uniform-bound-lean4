import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Systems
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
/-! # Finite provenance through residual normalization and squares -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination

/-- Carry the original residual's finite construction through its retained
normalization, using the selected product in the shifted case.
Source: `04-calculus.tex:315–354`; `11-counting.tex:872–879`. -/
def ResidualNormalizationRecipe.provenance
    {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
    {P Q : RealPacketField Tag F n b} {exponent : Retest.FlagExponent m}
    (recipe : ResidualNormalizationRecipe P exponent Q)
    (source : FiniteFieldRecipe P) : FiniteFieldRecipe Q :=
  match recipe with
  | .unchanged => source
  | .shifted product => .monomialProduct product source

/-- Combine the actual normalized residual constructions by the retained
sum-of-squares operation on those same operands and output field.
Source: `04-calculus.tex:245–354`; `11-counting.tex:872–894`. -/
def ResidualScalarRecipe.provenance
    {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    {C : RealPacketField Tag F n b} {raw normalized : Fin s → RealPacketField Tag F n b}
    {exponent : Fin s → Retest.FlagExponent m} {scalar : RealPacketField Tag F n b}
    (recipe : ResidualScalarRecipe C raw normalized exponent scalar)
    (source : ∀ j, FiniteFieldRecipe (raw j)) : FiniteFieldRecipe scalar :=
  .realPolynomial recipe.squares
    (fun j => (recipe.normalization j).provenance (source j))

end Hilbert16.TerminalModels.TerminalRecipe
