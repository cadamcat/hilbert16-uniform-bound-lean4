import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePlannedSeeds
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FramePolynomialPacket
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.FramePackage.SeedRecipe
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.ExponentialMonomial.SeriesTail
import Hilbert16.FrameMaps.FiniteMapDomainPreparation
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.FinitePayloadLibraryData
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.PayloadCommonProduction
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadLawSupplier
import Hilbert16.FramePolynomial.PayloadPacketOfData
import Hilbert16.FramePolynomial.Pending.CanonicalFramePolyPath.Design.ConstructedTransportInputs
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.Source.AtomicResidualContextSupply
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortFrameSelectionDomains
import Hilbert16.RawPackets.AtomicFramePacketConstruction
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.AtomicResidualRawCompilation
import Hilbert16.RawPackets.ConcreteChartFramedRawSelection
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.AtomicResidualPacketData.NativeControls
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.AtomicRoomTransport
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.MapRoomTransport
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.PolynomialRoomTransport
import Hilbert16.RawPackets.Pending.AtomicResidualScalarNormalization.RoomTransportDef
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.Scalar
import Hilbert16.Retest.FormalArray
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Recipe
import Hilbert16.TerminalAtlas.RootAdapter.JointInput
import Hilbert16.TerminalAtlas.RootAdapter.Pending.OriginalAtomicUniformSupplier
import Hilbert16.TerminalAtlas.RootAdapter.Pending.OriginalLargeContextUniform
import Hilbert16.TerminalAtlas.RootAdapter.Pending.OriginalScalarTerminalShape
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedOriginalUniformSquare
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicScalarCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
/-! # The uniform original scalar with its terminal representatives

The literal atomic library supplies the controlled families through the
residuals, inverse monomials and square sum. Select the normalization
with the uniform datum law and terminal raws on that square.
Source: `04-calculus.tex:95–122,223–241,245–354`, `11-counting.tex:838–894`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom
open Hilbert16.ExponentialMonomial Hilbert16.FramePolynomial Hilbert16.LocalElimination
open Hilbert16.RawPackets Hilbert16.RawPackets.ResidualNormalization Hilbert16.RawPacketCovers
open Hilbert16.TerminalModels.TerminalRecipe

variable {a n m extra : ℕ} {S : OpenSystem a n m} {G : OpenSystem.Generated S extra}
  {sequence : ℕ → Space (a + n + extra)} {T : DivergentTerminalGraph G sequence}
  {A : TerminalAtomicPresentation T}

/-- Choose an original large-frame candidate with both uniform laws and
the terminal raw shape of the constructed scalar. -/
theorem exists_uniform_large_candidate (H : AtomicFrameChart A)
    (zero : ∀ q, sequence q ∈ G.zeros)
    (room : H.roomFree = H.coordinates.freeDomain)
    (forward : ForwardFreeSet H.signature H.point H.roomFree)
    (sources : ∀ j, PrimitiveLibraryForwardPlanSources (T.call j).primitive.library)
    (large : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ (raw : ChartFramedRawData T) (N : ScalarNormalizationSourceData raw.packet raw.packet.raw_source),
      Candidate H zero raw N ∧ UniformDatumLaw raw.packet.context.core ∧
      UniformDatumLaw N.normalization.scalar.core ∧
      ∀ sign ν, N.normalization.scalar.core.raw sign (PacketLabel.leaf raw.packet.scaleCount ν) =
        ordinaryLifted raw.packet.Tag raw.packet.freeCount (N.normalization.scalar.core.coefficient sign ν) := by
  classical
  obtain ⟨D, laws, library, X, registered, built⟩ :=
    atomicResidualRawCompilation_with_contextLaws_exists H room forward (fun j _ => sources j) large
  have construction : AtomicFramePacketConstruction H D := ⟨X,built⟩
  obtain ⟨maps, context, contextEq, literal, atomic, normal, uniform⟩ :=
    atomicFrameConstruction_uniformPayloadSupplier D X registered built
  obtain ⟨ht, hmaps, hp⟩ := atomicPreparation_transport_and_domains H D construction
  obtain ⟨c, hc, r, enum, prepare₁, refines₁, hdomains₁, hliteral₁, href₁,
    L₁, hcontext₁, hgrowth₁, hseeds₁, hold₁, index, hindex, Z, prepare₂, refines₂,
    hdomains₂, hliteral₂, href₂, L₂, hcontext₂, hgrowth₂, hseeds₂, hold₂, hnew₂, hrecipes,
    data, paths, hregime, hguards, C, hpoly, hid, hcore, hsource⟩ := library
  have ht₁ : RoomTransport D.context.core prepare₁ := by
    rw [hliteral₁]
    apply roomTransport_finiteMaps r D.prepare D.refines
      (fun _ => D.context.core) (fun x => (D.atomic (enum x).val).core)
      (fun x => ((D.atomic_source (enum x).val).getRight (enum x).property).val)
      (fun _ => D.library.growthBound c) ht hp
    intro x
    apply hmaps (enum x).val
    exact Sum.eq_right_iff_getRight_eq.mpr ⟨(enum x).property, rfl⟩
  have prepareWords := AtomicResidualPacketData.atomicResidualPreparation_readsWords D
    (AtomicResidualPacketData.construction_native_readsWords H D construction) c r enum
    hliteral₁ (fun i => L₁.growthBound (index i)) L₁.contextGrowthBound hliteral₂
  have ht₂ : RoomTransport D.context.core prepare₂ := by
    rw [hliteral₂]
    exact roomTransport_finitePolynomials
      (frameLiteralTuple D.leaf) T.equationCount prepare₁ refines₁
      (fun j => (A.polynomial j).complex)
      (fun i => L₁.growthBound (index i)) L₁.contextGrowthBound ht₁
  have paidLiteral := hrecipes maps literal fun x =>
    atomic (enum x).val ((D.atomic_source (enum x).val).getRight (enum x).property)
      (Sum.eq_right_iff_getRight_eq.mpr ⟨(enum x).property, rfl⟩)
  have paidContext := hcontext₂.trans (hcontext₁.trans contextEq)
  obtain ⟨contextRecipe, atomRecipe⟩ := chartFramedRecipes_of_atomicFrameConstruction H D construction
  let raw : ChartFramedRawData T :=
    { packet := C.toRawData
      context_recipe := contextRecipe.some
      recipe := fun j => .realPolynomial contextRecipe.some (C.recipe j) (fun i => (atomRecipe i).some) }
  have transport : SourcePreparationTransport C.source := by
    rw [hsource]
    exact (sourcePreparationTransport_library _ _ _ _ _ _ _ _).mpr ⟨hdomains₂, ht₂, prepareWords⟩
  have lib : IsFrameLibrarySource C.source := by
    rw [hsource]
    trivial
  have paid : SourcePayloadLaw C.source := by
    rw [hsource]
    refine ⟨maps, context, paidContext, paidLiteral, normal, ?_⟩
    intro hstates working workingRefines ι W L words s B labels same p Z fit ctx recipes
    obtain ⟨datum,path,starts,rebases,growth,_⟩ :=
      uniform hstates working workingRefines W L words B labels same p Z fit ctx recipes
    exact ⟨datum,path,starts,rebases,growth⟩
  have largeFrame : LargeFrame H raw :=
    ⟨large,⟨D,X,C,registered,built,rfl⟩,transport,lib,laws,paid⟩
  have selected : ∃ N : ScalarNormalizationSourceData raw.packet C.source,
      (∃ Z : ItemDomainLists raw.packet.scaleCount raw.packet.ordinaryCount raw.packet.point,
        N.normalization.scalar.core = framePolyPayloadCore N.recipe.squares.tuple
          (sumSquaresPoly T.equationCount) Z) ∧ UniformDatumLaw N.normalization.scalar.core := by
    rw [hsource]
    exact normalizationSource_of_roomTransport_with_uniform_square raw.packet D.hstates D.base
      L₂ prepareWords Sum.inr _ hdomains₂ ht₂ paidContext paidLiteral normal uniform
  obtain ⟨N,⟨Z,exactCore⟩,law⟩ := selected
  have complex : ComplexDatumLaw N.normalization.scalar.core := by
    obtain ⟨datum,path,starts,rebases,growth,_⟩ := law
    exact ⟨datum,path,starts,rebases,growth⟩
  refine ⟨raw,N,⟨laws.forward,complex,.inl largeFrame⟩,largeFrame.uniform_original_context,law,?_⟩
  rw [exactCore]
  exact terminal_raw_of_framePolyPayloadCore N.recipe.squares.tuple (sumSquaresPoly T.equationCount) Z

#print axioms exists_uniform_large_candidate

end Hilbert16.TerminalAtlas.RootAdapter
