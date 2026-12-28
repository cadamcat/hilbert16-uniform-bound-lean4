import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.InitialChartField
import Hilbert16.TerminalAtlas.InitialChartFieldOf
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
import Hilbert16.TerminalModels.Pending.TerminalRecipe.InitialContextPolynomial
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SemanticZeroConstruction
/-!
# Finite field recipes with their original chart sources

Every coordinate, monomial and semantic zero retains the field supplying
its flag. Constant initial fields retain their actual chart construction,
including when a polynomial has no operands.
Source: 04-calculus.tex:90–158,245–354,1107–1144;
11-counting.tex:838–894.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.TerminalModels.TerminalRecipe
open scoped Topology

/-- A finite construction that retains a chart source at every leaf and
at each polynomial context. The constant case uses the literal initial
field on the supplied extension and free room.
Source: 04-calculus.tex:90–158,245–354,1107–1144;
11-counting.tex:838–894. -/
inductive ChartFramedFieldRecipe : {Tag : Type} → {m n k : ℕ} →
    {F : FlagSignature m k} → {b : Space n} →
    RealPacketField Tag F n b → Type 1 where
  | primitive {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {C : RealFlagCoordinates F n b} {P : RealPacketField (FlagLift F) F n b} :
      Hilbert16.RawPackets.PrimitiveChartFieldConstruction C P → ChartFramedFieldRecipe P
  | chartConstant {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
      {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)
      (htail : ∀ᶠ q in atTop, (fun j => C.reference q (Fin.natAdd n j)) ∈ V) :
      ChartFramedFieldRecipe (initialChartFieldOf C hm E hV hVsub htail).field
  | coordinate {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P Q : RealPacketField Tag F n b} {j : Fin n} :
      ChartFramedFieldRecipe P → OrdinaryCoordinatePacket P j Q → ChartFramedFieldRecipe Q
  | functionSource {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P Q : RealPacketField Tag F n b} {U : Set (ComplexSpace n)}
      {G : ComplexSpace n → ℂ} {g : Space n → ℝ} {hg : AnalyticAt ℝ g b} :
      ChartFramedFieldRecipe P → OrdinaryFunctionSourceConstruction P U G g hg Q →
      ChartFramedFieldRecipe Q
  | monomial {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P : RealPacketField Tag F n b} {exponent : Space m}
      {M : MonomialPacket P.core exponent} :
      ChartFramedFieldRecipe P → (c : MonomialFieldConstruction P exponent M) →
      ChartFramedFieldRecipe c.field
  | monomialProduct {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P Q : RealPacketField Tag F n b} {exponent : Retest.FlagExponent m} :
      MonomialProductRecipe P Q exponent → ChartFramedFieldRecipe P → ChartFramedFieldRecipe Q
  | realPolynomial {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {C Q : RealPacketField Tag F n b} {s : ℕ}
      {Y : Fin s → RealPacketField Tag F n b} {p : PacketPolynomial s} :
      ChartFramedFieldRecipe C → RealPolynomialRecipe C Y p Q →
      (∀ j, ChartFramedFieldRecipe (Y j)) → ChartFramedFieldRecipe Q
  | semanticZero {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P Q : RealPacketField Tag F n b} :
      ChartFramedFieldRecipe P → SamePacketFlag P Q → SemanticZeroRecipe Q →
      ChartFramedFieldRecipe Q

/-- Forget the retained chart sources without changing any selected field,
operand, polynomial or normalization. -/
def ChartFramedFieldRecipe.toFinite {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {P : RealPacketField Tag F n b}
    (recipe : ChartFramedFieldRecipe P) : FiniteFieldRecipe P :=
  match recipe with
  | .primitive c => .primitive c
  | .chartConstant C hm E hV hVsub htail =>
      .realPolynomial (initialChartFieldOf_polynomialRecipe C hm E hV hVsub htail).some
        (fun j => Fin.elim0 j)
  | .coordinate _ c => .coordinate c
  | .functionSource source c => .functionSource source.toFinite c
  | .monomial _ c => .monomial c
  | .monomialProduct c source => .monomialProduct c source.toFinite
  | .realPolynomial _ c source => .realPolynomial c (fun j => (source j).toFinite)
  | .semanticZero _ _ c => .semanticZero c

/-- Carry the exact residual through its selected normalization. -/
def ChartFramedFieldRecipe.normalize {Tag : Type} {m n k : ℕ}
    {F : FlagSignature m k} {b : Space n} {P Q : RealPacketField Tag F n b}
    {exponent : Retest.FlagExponent m}
    (recipe : ResidualNormalizationRecipe P exponent Q)
    (source : ChartFramedFieldRecipe P) : ChartFramedFieldRecipe Q :=
  match recipe with
  | .unchanged => source
  | .shifted product => .monomialProduct product source

/-- The selected normalization and squares operation retain the source
context as well as the same residual fields and scalar. -/
def ChartFramedFieldRecipe.scalar {Tag : Type} {m n k s : ℕ}
    {F : FlagSignature m k} {b : Space n} {C : RealPacketField Tag F n b}
    {raw normalized : Fin s → RealPacketField Tag F n b}
    {exponent : Fin s → Retest.FlagExponent m} {scalar : RealPacketField Tag F n b}
    (recipe : ResidualScalarRecipe C raw normalized exponent scalar)
    (context : ChartFramedFieldRecipe C) (source : ∀ j, ChartFramedFieldRecipe (raw j)) :
    ChartFramedFieldRecipe scalar :=
  .realPolynomial context recipe.squares
    (fun j => normalize (recipe.normalization j) (source j))

end Hilbert16.TerminalAtlas
