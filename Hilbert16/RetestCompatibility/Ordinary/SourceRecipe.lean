import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.ComplexGermAdapter
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.Normalization.SamePacketFlag
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.DifferentiationData
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FrameSeedWindow
import Hilbert16.Blueprint.FlagCalculus.ImplicitGraphPacketData
import Hilbert16.Blueprint.FlagCalculus.LiftedImplicitGraphsData
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PacketEvaluationRecovery
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.Field
import Hilbert16.Blueprint.FlagCalculus.SourceCapabilities
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.FlagCalculus.TransitionOrigins
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.OrdinaryInputs
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.RealLiftFields
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.OrdinaryPacketPackages.Restriction.Core
import Hilbert16.OrdinaryPacketPackages.Sharp.Data
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.AnalyticConstruction
import Hilbert16.RetestCompatibility.Ordinary.ImplicitConstruction
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.InitialChartCore
/-!
# Recursive sources before derivative-coordinate selection

Every leaf retains an initial chart or a primitive library realization.
The other constructors retain the selected packet operation and recursively
retain all its inputs, including the equations of an implicit solve.
Source: 04-calculus.tex:90–158,210–402,623–652,1068–1144;
05-elimination.tex:233–239,264–268,310–332.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RetestCompatibility

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.OneRateLayers Hilbert16.TerminalAtlas
open Hilbert16.PacketCalculus Hilbert16.OrdinaryPacketPackages
open Hilbert16.TerminalModels.TerminalRecipe

/-- A primitive source retains the actual library, chart evaluation and full
output datum. The two identities concern the selected core and datum, not
only their real values. Source: 04-calculus.tex:90–158,1077–1087;
11-counting.tex:838–871. -/
structure PrimitiveFieldSource {m n k : ℕ} {F : FlagSignature m k}
    {b : Space n} (C : RealFlagCoordinates F n b)
    (P : RealPacketField (FlagLift F) F n b) where
  arity : ℕ
  kernel : ScalarKernel arity
  model : PrimitiveCertificate kernel
  library : RetestablePrimitiveLibrary model
  input : PrimitiveFlagMap model C
  word : List (Fin arity)
  extension : FlagChartExtension C
  freeRoom : Set (Space k)
  packet : ChartFramePacket input word extension freeRoom
  core : P.core = packet.core
  data : HEq P.data packet.data
  canonical_array : packet.core.tree.array =
    (library.packet m n k F b C input word).core.tree.array

/-- Finite construction syntax available before derivative coordinates are
selected. Packet-data preparation changes no raw core. A product restriction
uses the literal restricted core; affine and linear transports retain their
full independent-coordinate identities. No arbitrary field is a leaf.
Source: 04-calculus.tex:34–77,90–158,210–402,623–652,1068–1144;
05-elimination.tex:264–268,310–332. -/
inductive SourceFieldRecipe : {Tag : Type} → {m n k : ℕ} →
    {F : FlagSignature m k} → {b : Space n} →
    RealPacketField Tag F n b → Type 1 where
  | primitive {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {C : RealFlagCoordinates F n b} {P : RealPacketField (FlagLift F) F n b} :
      PrimitiveFieldSource C P → SourceFieldRecipe P
  | chartConstant {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
      {V : Set (Space k)} (hV : IsOpen V) (hVsub : V ⊆ C.freeDomain)
      {P : RealPacketField (FlagLift F) F n b} :
      P.core = initialChartCore C hm E V hV hVsub → SourceFieldRecipe P
  | coordinate {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P Q : RealPacketField Tag F n b} {j : Fin n} :
      SourceFieldRecipe P → OrdinaryCoordinatePacket P j Q → SourceFieldRecipe Q
  | functionSource {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P Q : RealPacketField Tag F n b} {U : Set (ComplexSpace n)}
      {G : ComplexSpace n → ℂ} {g : Space n → ℝ} {hg : AnalyticAt ℝ g b} :
      SourceFieldRecipe P → OrdinaryFunctionSourceConstruction P U G g hg Q →
      SourceFieldRecipe Q
  | polynomial {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
      {C Q : RealPacketField Tag F n b} {Y : Fin s → RealPacketField Tag F n b}
      {p : PacketPolynomial s} (tuple : PacketTuple C.core s)
      (input_core : ∀ j, tuple.core j = (Y j).core)
      (input_data : ∀ j, HEq (tuple.data j) (Y j).data)
      (packet : PolynomialPacket tuple p) :
      Q.core = packet.core → HEq Q.data packet.data →
      SourceFieldRecipe C → (∀ j, SourceFieldRecipe (Y j)) → SourceFieldRecipe Q
  | framedPolynomial {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
      {C Q : RealPacketField Tag F n b} {Y : Fin s → RealPacketField Tag F n b}
      {p : PacketPolynomial s} (tuple : PacketTuple C.core s)
      (input_core : ∀ j, tuple.core j = (Y j).core)
      (input_data : ∀ j, HEq (tuple.data j) (Y j).data)
      (packet : FramePolynomialPacket tuple p) :
      Q.core = packet.core → HEq Q.data packet.data →
      SourceFieldRecipe C → (∀ j, SourceFieldRecipe (Y j)) → SourceFieldRecipe Q
  | loosePolynomial {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
      {C Q : RealPacketField Tag F n b} {Y : Fin s → RealPacketField Tag F n b}
      {p : PacketPolynomial s} (tuple : PacketTuple C.core s)
      (input_core : ∀ j, tuple.core j = (Y j).core)
      (input_data : ∀ j, HEq (tuple.data j) (Y j).data)
      (maps : ∀ j, LooseEvaluationMap C.core (tuple.core j)) :
      Q.core = polyOrdinaryTerminalCore tuple p →
      HEq Q.data (polyOrdinaryPacketData tuple maps p C.data) →
      SourceFieldRecipe C → (∀ j, SourceFieldRecipe (Y j)) → SourceFieldRecipe Q
  /-- Independent differentiation uses the retained owning symbols of this
  field and its selected datum. Source: `04-calculus.tex:356–390`. -/
  | derivative {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P Q : RealPacketField Tag F n b} (symbols : OwningDerivativeSymbols P.core)
      (retained : symbols = DerivativePassive.retainedSymbols P.core P.data)
      (slot : Fin n) (packet : IndependentDerivativePacket P.core symbols (Fin.castAdd k slot, false)) :
      Q.core = packet.core → HEq Q.data packet.data →
      SourceFieldRecipe P → SourceFieldRecipe Q
  /-- A monomial keeps the finite Taylor unit of its exponent.
  Source: `04-calculus.tex:315–354`. -/
  | monomial {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P Q : RealPacketField Tag F n b} {exponent : Space m}
      (packet : MonomialPacket P.core exponent)
      (taylor_unit : packet.formalUnit = Hilbert16.ExponentialMonomial.taylorUnit P.core exponent) :
      Q.core = packet.core → HEq Q.data packet.data →
      SourceFieldRecipe P → SourceFieldRecipe Q
  /-- Retain the selected raw operand and current monomial in their original
  mapped or framed product. Unused tuple entries are not operands of this
  expression. Source: 04-calculus.tex:290–346; 11-counting.tex:872–879. -/
  | monomialProduct {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P Q : RealPacketField Tag F n b} {exponent : Retest.FlagExponent m} :
      MonomialProductRecipe P Q exponent → SourceFieldRecipe P → SourceFieldRecipe Q
  /-- A real polynomial retains the same context and actual operand data.
  Source: 04-calculus.tex:245–313; 11-counting.tex:872–879. -/
  | realPolynomial {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
      {C Q : RealPacketField Tag F n b} {Y : Fin s → RealPacketField Tag F n b}
      {p : PacketPolynomial s} :
      SourceFieldRecipe C → RealPolynomialRecipe C Y p Q →
      (∀ j, SourceFieldRecipe (Y j)) → SourceFieldRecipe Q
  /-- Separation identifies a formally and actually zero residual on its
  original chart. Source: 03-separation.tex:222–253; 11-counting.tex:872–879. -/
  | semanticZero {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P Q : RealPacketField Tag F n b} :
      SourceFieldRecipe P → SamePacketFlag P Q →
      (∀ x ∈ Q.core.realDomain, Q.value x = 0) → Q.core.tree.array.IsZero →
      SourceFieldRecipe Q
  | reprepare {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P Q : RealPacketField Tag F n b} :
      SourceFieldRecipe P → Q.core = P.core → SourceFieldRecipe Q
  | productRoom {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P Q : RealPacketField Tag F n b} (room : ProductRoom P.core) :
      SourceFieldRecipe P → Q.core = room.core → SourceFieldRecipe Q
  /-- Exact restriction to the last ordinary coordinate's zero section keeps
  the entire pulled-back raw core and the selected output's packet data.
  Its regime is prepared on that core, rather than required to be the old
  regime on the section. Source: `04-calculus.tex:1089–1118`;
  `05-elimination.tex:724–735`. -/
  | zeroSection {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
      {P : RealPacketField Tag F (n + 1) 0} {Q : RealPacketField Tag F n 0} :
      SourceFieldRecipe P → Q.core = Hilbert16.OrdinaryProducers.pullbackCore P.core →
      SourceFieldRecipe Q
  /-- Change the independent ordinary inputs, keep the free inputs, and use
  the complexification of that same real map.
  Source: `04-calculus.tex:95–109,210–241`. -/
  | linearTransport {Tag : Type} {m n n' k : ℕ} {F : FlagSignature m k}
      {b : Space n} {b' : Space n'} {P : RealPacketField Tag F n b}
      {Q : RealPacketField Tag F n' b'} (ordinary : Space n' →L[ℝ] Space n)
      (base : ordinary b' = b) (input : Space (n' + k) →L[ℝ] Space (n + k))
      (complexInput : ComplexSpace (n' + k) →L[ℂ] ComplexSpace (n + k))
      (ordinary_block : ∀ x j,
        input x (Fin.castAdd k j) = ordinary (fun l => x (Fin.castAdd k l)) j)
      (free_block : ∀ x j, input x (Fin.natAdd n j) = x (Fin.natAdd n' j))
      (complexification : ∀ x : Space (n' + k),
        complexInput (fun i => (x i : ℂ)) = fun i => (input x i : ℂ)) :
      SourceFieldRecipe P → OrdinaryPacketTransport P Q ordinary base input complexInput →
      SourceFieldRecipe Q
  /-- A full passive transport identifies its original field with the exact
  zero section of the selected extension, including independent raw trees.
  Source: `04-calculus.tex:210–241,1089–1118`; `05-elimination.tex:724–735`. -/
  | passiveSection {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
      {P : RealPacketField Tag F n 0} {Q : RealPacketField Tag F (n + 1) 0} :
      SourceFieldRecipe Q →
      OrdinaryPacketTransport P Q (passiveOrdinaryProjection n 1)
        (by funext j; rfl) (passiveInputProjection n 1 k) (passiveInputProjection n 1 k) →
      SourceFieldRecipe P
  | affineTransport {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
      {b c : Space n} {P : RealPacketField Tag F n b} {Q : RealPacketField Tag F n c}
      (linear : Space n ≃L[ℝ] Space n) :
      SourceFieldRecipe P → AffineOrdinaryPacketTransport P c linear Q → SourceFieldRecipe Q
  | realLiftReselection {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P : RealPacketField Tag F n b} :
      SourceFieldRecipe P → (lift : Space (n + k) → Tag) →
      (equal : Set.EqOn lift P.core.realLift P.core.realDomain) →
      SourceFieldRecipe (P.reselectRealLift lift equal)
  /-- Keep the selected global cutoff representative and its original input.
  Source: `04-calculus.tex:95–100`; `05-elimination.tex:236–239`. -/
  | sharpField {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b : Space n}
      {P : RealPacketField Tag F n b} :
      SourceFieldRecipe P → (determination : Tag) → (direction : Fin (n + k)) →
      SourceFieldRecipe (Hilbert16.OrdinaryPacketPackages.sharpField P determination direction)
  | pointCast {Tag : Type} {m n k : ℕ} {F : FlagSignature m k} {b c : Space n}
      {P : RealPacketField Tag F n b} :
      SourceFieldRecipe P → (equal : b = c) → SourceFieldRecipe (equal ▸ P)
  | analytic {Tag : Type} {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
      {C Q : RealPacketField Tag F n b} {Y : Fin s → RealPacketField Tag F n b} :
      SourceFieldRecipe C → AnalyticFieldConstruction C Y Q →
      (∀ i, SourceFieldRecipe (Y i)) → SourceFieldRecipe Q
  | implicitScalar {OldTag Tag : Type} {m n k q : ℕ}
      {F : FlagSignature m k} {b : Space n} {root : Space q}
      {P : RealPacketField OldTag F (n + q) (Fin.append b root)}
      {Q : RealPacketField Tag F n b} :
      (construction : ImplicitScalarConstruction P Q) →
      SourceFieldRecipe P → (∀ i, SourceFieldRecipe (construction.system.field i)) →
      SourceFieldRecipe Q
  | implicitCoordinate {OldTag Tag : Type} {m n k q : ℕ}
      {F : FlagSignature m k} {b : Space n} {root : Space q}
      {P : RealPacketField OldTag F (n + q) (Fin.append b root)}
      {Q : RealPacketField Tag F n b} :
      (construction : ImplicitScalarConstruction P Q) →
      SourceFieldRecipe P → (∀ i, SourceFieldRecipe (construction.system.field i)) →
      (i : Fin q) → SourceFieldRecipe (construction.graphData.realField i)

end Hilbert16.RetestCompatibility
