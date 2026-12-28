import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeededFrameAtom
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.Scalar
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarAssemblyRecipe
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Eval
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketCentralOperation
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketLateralCentralFormula
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketRestriction
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.Series
import Hilbert16.Blueprint.FlagCalculus.FramePackage.Atom
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibrary
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.Matching.ReferenceCoverage
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketFormulas
import Hilbert16.Blueprint.Pending.FrameExtendMap
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.ExponentialMonomial.MonomialPacket
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.FrameMaps.Pending.DisplayedMapScaleAssembly
import Hilbert16.FrameMaps.Pending.FramePolynomialFamily
import Hilbert16.FrameMaps.Pending.KeepsJoins
import Hilbert16.FramePolynomial.CutoffCore
import Hilbert16.Blueprint.RequestShape
import Hilbert16.FramePolynomial.Atom
import Hilbert16.FramePolynomial.CanonicalFamilyOrigin
import Hilbert16.FramePolynomial.CanonicalJoint
import Hilbert16.FramePolynomial.DataOfPath
import Hilbert16.FramePolynomial.History
import Hilbert16.FramePolynomial.HistoryNext
import Hilbert16.FramePolynomial.Pending.CanonicalProductRule
import Hilbert16.FramePolynomial.Pending.FramePolyJoint
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparationKeepsJoins
import Hilbert16.FramePolynomial.Pending.FrameProductRuleData
import Hilbert16.FramePolynomial.Plan
import Hilbert16.FramePolynomial.RequestAvailability
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.FramePolynomial.Pending.FramePolyEstimates
import Hilbert16.FramePolynomial.Pending.FramePolyRecipe
import Hilbert16.FramePolynomial.Pending.LiteralLibraryExtension
import Hilbert16.FramePolynomial.Pending.PacketLibraryOfData
import Hilbert16.OwningSymbols.FiniteRequestUnion
import Hilbert16.OwningSymbols.RequestUnion
import Hilbert16.Retest.FormalArray
import Hilbert16.Retest.PrefixSupport
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.CanonicalScaledMonomialPacket
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.Extend
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.Family
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.ShiftedCentral
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.ShiftedFacts
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationFrame.Tuple
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps
/-! # Retained scalar compilation of atomic packets on a frame -/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPacketCovers

/-- The sourced normalization and the assembly selected from that exact
normalization, with all metadata and output-field identities retained.
Source: 11-counting.tex:872–894,911–923. -/
structure SourceScalarCompilation {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (source : TerminalRawPacketData T) where
  normalization : ScalarNormalizationSourceData source source.raw_source
  assembly : ScalarAssemblyRecipeData source normalization.normalization

/-- Retain the actual frame residuals, their normalization and squares,
and the final common system from one sequence of constructor selections.
Source: 11-counting.tex:838–879,911–923. -/
structure FrameAtomicScalarCompilation {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {P : TerminalAtomicPresentation T}
    (D : TerminalFrameAtomicPacketData P) where
  raw : FrameAtomicRawCompilation D
  normalization : Σ N : Hilbert16.RawPackets.ScalarNormalizationData raw.toRawData,
    ResidualScalarRecipe raw.toRawData.context raw.toRawData.raw
      N.normalized N.exponent N.scalar
  assembly : ScalarAssemblyRecipeData raw.toRawData normalization.1

end Hilbert16.TerminalModels.TerminalRecipe
