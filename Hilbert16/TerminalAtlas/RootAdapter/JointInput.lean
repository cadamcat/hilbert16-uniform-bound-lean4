import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Elimination.PacketCharts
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
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.Tools.TrimmedTest
import Hilbert16.FrameMaps.FiniteMapDomainPreparation
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.FinitePayloadLibraryData
import Hilbert16.FramePolynomial.LiteralLibraryRecipes
import Hilbert16.FramePolynomial.PayloadCommonProduction
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadLawSupplier
import Hilbert16.FramePolynomial.PayloadPacketOfData
import Hilbert16.FramePolynomial.Pending.CanonicalFramePolyPath.Design.ConstructedTransportInputs
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.GrowthTransport
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.FramePolynomial.PreparationDomainPullbacksDef
import Hilbert16.LocalElimination.Source.AtomicPayloadLawSupplier
import Hilbert16.LocalElimination.Source.AtomicResidualContextSupply
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.Source.TerminalScalarParent
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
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
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Recipe
import Hilbert16.TerminalAtlas.RootAdapter.Assembly
import Hilbert16.TerminalAtlas.RootAdapter.Residuals
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicScalarCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
/-! # The two scalar constructions before selecting the initial retest

The library giving the terminal calls is retained for every substituted
input and derivative word. In the large-clock case the raw fields come
from the actual atomic frame. In the bounded case the normalization is
the selected mapped square sum.
Source: `04-calculus.tex:90–127,245–354,1107–1144`,
`11-counting.tex:838–925`. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Hilbert16.LocalElimination Hilbert16.FramePolynomial
open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets
open Hilbert16.RawPacketCovers Hilbert16.TerminalAtlas Hilbert16.TerminalModels.TerminalRecipe
open Hilbert16.RawPackets.ResidualNormalization Hilbert16.OneRateLayers.PathSupply
open Hilbert16.CleanRoom

variable {a n m extra : ℕ} {S : OpenSystem a n m}
  {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
  {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}

/-- Retain the actual large-clock primitive family on the same
packet as the compiled residuals, before normalizing them.
Source: `11-counting.tex:838–879`. -/
def LargeFrame (H : AtomicFrameChart A) (raw : ChartFramedRawData T) : Prop :=
  (∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) ∧
  (∃ (D : TerminalFrameAtomicPacketData A) (X : AtomicFrameContext H)
    (C : FrameAtomicRawCompilation D),
    X.RegisteredForward ∧ AtomicFramePacketConstructionAt H D X ∧ raw.packet = C.toRawData) ∧
  SourcePreparationTransport raw.packet.raw_source ∧ IsFrameLibrarySource raw.packet.raw_source ∧
  FieldTestLaws raw.packet.context ∧ SourcePayloadLaw raw.packet.raw_source

/-- A candidate scalar comes from the actual raw family and must
already have the full complex law. The frame case permits joint
selection of the normalization and its extensions.
Source: `04-calculus.tex:95–109,245–354`, `11-counting.tex:863–895`. -/
def Candidate (H : AtomicFrameChart A) (zero : ∀ q, sequence q ∈ G.zeros)
    (raw : ChartFramedRawData T)
    (N : ScalarNormalizationSourceData raw.packet raw.packet.raw_source) : Prop :=
  RootForwardFreeRoom raw.packet.context.core ∧ ComplexDatumLaw N.normalization.scalar.core ∧
  (LargeFrame H raw ∨
    ∃ bounded : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary,
      let selected := mappedChartFramedCommonSystemWithSquares H bounded zero
      raw = selected.val.1 ∧ HEq N selected.val.2.compilation.normalization)

/-- The selected construction still supplies the original finite
residual formula before any normalization.
Source: `11-counting.tex:838–879`. -/
theorem Candidate.residuals {H : AtomicFrameChart A} {zero : ∀ q, sequence q ∈ G.zeros}
    {raw : ChartFramedRawData T}
    {N : ScalarNormalizationSourceData raw.packet raw.packet.raw_source}
    (c : Candidate H zero raw N) (room : H.roomFree = H.coordinates.freeDomain) :
    Residuals raw.packet := by
  rcases c.2.2 with ⟨_,⟨D,X,C,_,construction,eq⟩,_⟩ | ⟨bounded,eq,_⟩
  · rw [eq]
    exact frame_residuals H D ⟨X,construction⟩ C
  · rw [eq]
    exact mapped_residuals H bounded room

/-- The original normalization must carry terminal representatives. -/
theorem Candidate.excludes_trimmed {H : AtomicFrameChart A} {zero : ∀ q, sequence q ∈ G.zeros}
    {raw : ChartFramedRawData T}
    {N : ScalarNormalizationSourceData raw.packet raw.packet.raw_source}
    (c : Candidate H zero raw N)
    (Q : PacketCore raw.packet.Tag raw.packet.signature raw.packet.ordinaryCount raw.packet.point) :
    N.normalization.scalar.core ≠ Tools.TrimmedTest.trimmed Q := by
  intro eq
  have law := c.2.1
  rw [eq] at law
  exact Tools.TrimmedTest.no_law_of_trimmed Q law

/-- The selected mapped tuple and its own output law give the
bounded candidate on precisely the mapped raw chart.
Source: `11-counting.tex:853–894`. -/
theorem mapped_candidate (H : AtomicFrameChart A)
    (bounded : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary)
    (zero : ∀ q, sequence q ∈ G.zeros)
    (room : H.roomFree = H.coordinates.freeDomain)
    (forward : ForwardFreeSet H.signature H.point H.roomFree) :
    ∃ raw : ChartFramedRawData T, ∃ N, Candidate H zero raw N := by
  let selected := mappedChartFramedCommonSystemWithSquares H bounded zero
  let N := selected.val.2.compilation.normalization
  have law : ComplexDatumLaw N.normalization.scalar.core := by
    have eq : N.normalization.scalar.core =
        Hilbert16.PacketCalculus.polyOrdinaryTerminalCore N.recipe.squares.tuple
          (sumSquaresPoly T.equationCount) := selected.property.2
    rw [eq]
    exact selectedSquareOutputLaw H bounded zero room
  have roomLaw {Tag : Type} (K : PacketCore Tag H.signature H.ordinaryCount H.point)
      (eq : K.freeDomain = H.roomFree) : RootForwardFreeRoom K := by
    change ForwardFreeSet H.signature H.point K.freeDomain
    rw [eq]
    exact forward
  exact ⟨selected.val.1,N,mappedChartFramedRaw_forwardFreeRoom H bounded roomLaw,
    law,.inr ⟨bounded,rfl,HEq.rfl⟩⟩

/-- Keep the registered forward context of the selected cohort and the
literal compilation of the residuals through both library extensions.
Source: `04-calculus.tex:95–158,245–313`, `11-counting.tex:864–894`. -/
theorem large_candidate (H : AtomicFrameChart A)
    (zero : ∀ q, sequence q ∈ G.zeros)
    (room : H.roomFree = H.coordinates.freeDomain)
    (forward : ForwardFreeSet H.signature H.point H.roomFree)
    (sources : ∀ j, PrimitiveLibraryForwardPlanSources (T.call j).primitive.library)
    (large : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ raw : ChartFramedRawData T, ∃ N, Candidate H zero raw N := by
  classical
  obtain ⟨D, laws, library, X, registered, built⟩ :=
    atomicResidualRawCompilation_with_contextLaws_exists H room forward (fun j _ => sources j) large
  have construction : AtomicFramePacketConstruction H D := ⟨X,built⟩
  have payload := atomicFrameConstruction_payloadLaw D X registered built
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
  obtain ⟨context, atomic⟩ := chartFramedRecipes_of_atomicFrameConstruction H D construction
  let raw : ChartFramedRawData T :=
    { packet := C.toRawData
      context_recipe := context.some
      recipe := fun j => .realPolynomial context.some (C.recipe j) (fun i => (atomic i).some) }
  have transport : SourcePreparationTransport C.source := by
    rw [hsource]
    exact (sourcePreparationTransport_library _ _ _ _ _ _ _ _).mpr ⟨hdomains₂, ht₂, prepareWords⟩
  have lib : IsFrameLibrarySource C.source := by
    rw [hsource]
    trivial
  have paid : SourcePayloadLaw C.source := by
    rw [hsource]
    obtain ⟨maps, context, hctx, base, atomic, normal, law⟩ := payload
    refine ⟨maps, context, hcontext₂.trans (hcontext₁.trans hctx), hrecipes maps base ?_, normal, law⟩
    intro x
    exact atomic (enum x).val ((D.atomic_source (enum x).val).getRight (enum x).property)
      (Sum.eq_right_iff_getRight_eq.mpr ⟨(enum x).property, rfl⟩)
  obtain ⟨compilation,law⟩ := sourceScalarCompilation_with_payloadLaw raw.packet transport lib paid
  exact ⟨raw,compilation.normalization,laws.forward,law,
    .inl ⟨large,⟨D,X,C,registered,built,rfl⟩,transport,lib,laws,paid⟩⟩

#print axioms Candidate.residuals
#print axioms Candidate.excludes_trimmed
#print axioms mapped_candidate
#print axioms large_candidate

end Hilbert16.TerminalAtlas.RootAdapter
