import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SemanticZeroConstruction
/-! # Finite construction provenance of a terminal real field -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- A finite construction from the original primitive and ordinary sources,
selected current monomials, actual polynomial operations and semantic zeros.
Every operation retains its original field, core and packet data.
Source: `04-calculus.tex:90–158,245–354`; `11-counting.tex:838–894`. -/
inductive FiniteFieldRecipe : {Tag : Type} → {m n k : ℕ} →
    {F : FlagSignature m k} → {b : Space n} →
    RealPacketField Tag F n b → Type 1 where
  /-- A primitive field with its original chart realization and library. -/
  | primitive {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {C : RealFlagCoordinates F n b}
      {P : RealPacketField (FlagLift F) F n b} :
      Hilbert16.RawPackets.PrimitiveChartFieldConstruction C P → FiniteFieldRecipe P
  /-- An ordinary coordinate retains its actual coordinate construction. -/
  | coordinate {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P Q : RealPacketField Tag F n b} {j : Fin n} :
      OrdinaryCoordinatePacket P j Q → FiniteFieldRecipe Q
  /-- A function leaf retains the source field and its actual construction. -/
  | functionSource {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P Q : RealPacketField Tag F n b} {U : Set (ComplexSpace n)}
      {G : ComplexSpace n → ℂ} {g : Space n → ℝ} {hg : AnalyticAt ℝ g b} :
      FiniteFieldRecipe P → OrdinaryFunctionSourceConstruction P U G g hg Q →
      FiniteFieldRecipe Q
  /-- The selected monomial carries its own canonical field and data. -/
  | monomial {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P : RealPacketField Tag F n b} {exponent : Space m}
      {M : MonomialPacket P.core exponent} (c : MonomialFieldConstruction P exponent M) :
      FiniteFieldRecipe c.field
  /-- A normalization retains the original operand and selected product. -/
  | monomialProduct {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P Q : RealPacketField Tag F n b} {exponent : Retest.FlagExponent m} :
      MonomialProductRecipe P Q exponent → FiniteFieldRecipe P → FiniteFieldRecipe Q
  /-- A polynomial is constructed from the same finite family of operands. -/
  | realPolynomial {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {C Q : RealPacketField Tag F n b} {s : ℕ}
      {Y : Fin s → RealPacketField Tag F n b} {p : PacketPolynomial s} :
      RealPolynomialRecipe C Y p Q → (∀ j, FiniteFieldRecipe (Y j)) → FiniteFieldRecipe Q
  /-- The original field vanishes on its full real room and both formal signs. -/
  | semanticZero {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P : RealPacketField Tag F n b} :
      SemanticZeroRecipe P → FiniteFieldRecipe P

end Hilbert16.TerminalModels.TerminalRecipe
