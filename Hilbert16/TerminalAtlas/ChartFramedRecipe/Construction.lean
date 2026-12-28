import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapSamples
import Hilbert16.LocalElimination.Source.AtomicRawMapSamples
import Hilbert16.LocalElimination.Source.ScalarNormalizationWithSamples
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Pending.FieldPropertyTransport
import Hilbert16.RawPackets.Scalar
import Hilbert16.TerminalAtlas.ChartFramedRecipe.MappedAtoms
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Recipe
import Hilbert16.TerminalModels.Pending.TerminalRecipe.AtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ConstructedSelection
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ConstructedSourceSelection
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicScalarCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarAssemblyRecipe
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
/-!
# Retaining chart sources through terminal scalar compilation

The raw fields, their context, the normalization and its assembly are
selected together. The resulting recipe belongs to that same scalar.
Source: 04-calculus.tex:245–354; 11-counting.tex:838–894,911–923.
-/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalAtlas

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPackets Hilbert16.RawPacketCovers
open Hilbert16.TerminalModels.TerminalRecipe
open Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

/-- Raw terminal residuals retain the chart construction of their original
context and of every residual field, including their selected packet data. -/
structure ChartFramedRawData {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence) where
  packet : TerminalRawPacketData T
  context_recipe : ChartFramedFieldRecipe packet.context
  recipe : ∀ j, ChartFramedFieldRecipe (packet.raw j)

/-- Forget only the retained chart construction. -/
def ChartFramedRawData.erase {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (D : ChartFramedRawData T) :
    ConstructedRawData T where
  packet := D.packet
  recipe := fun j => (D.recipe j).toFinite

/-- The supplied atomic compilation retains the original context and
operands in each of its actual polynomial residuals. -/
def ChartFramedRawData.ofAtomicCompilation
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    {D : TerminalAtomicPacketData A} (C : AtomicRawCompilation D)
    (context : ChartFramedFieldRecipe D.context)
    (atomic : ∀ i, ChartFramedFieldRecipe (D.atomic i)) : ChartFramedRawData T where
  packet := C.toRawData
  context_recipe := context
  recipe := fun j => .realPolynomial context (C.recipe j) atomic

/-- Compile the literal selected context and atoms into their raw residuals. -/
def ChartFramedAtomSelection.toRawData
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    {H : AtomicFrameChart A} (D : ChartFramedAtomSelection H) : ChartFramedRawData T :=
  ChartFramedRawData.ofAtomicCompilation (constructAtomicRawCompilation D.packet)
    D.context_recipe D.atom_recipe

/-- One common system retains the same raw compilation and the chart
construction of its scalar through the assembly's whole-field identities. -/
structure ChartFramedCommonSystemSource {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (raw : ChartFramedRawData T) where
  compilation : SourceScalarCompilation raw.packet
  scalar_recipe : ChartFramedFieldRecipe compilation.assembly.system.scalar

/-- The original source record is recovered without selecting another
normalization, assembly or common system. -/
def ChartFramedCommonSystemSource.erase {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {raw : ChartFramedRawData T}
    (C : ChartFramedCommonSystemSource raw) : ConstructedCommonSystemSource raw.erase where
  compilation := C.compilation
  scalar_recipe := C.scalar_recipe.toFinite

/-- Retain the chart-framed scalar recipe through the supplied source
compilation and its same selected assembly. -/
def ChartFramedRawData.constructCommonSystem
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} (D : ChartFramedRawData T)
    (C : SourceScalarCompilation D.packet) : ChartFramedCommonSystemSource D := by
  classical
  let scalarSource : ChartFramedFieldRecipe C.normalization.normalization.scalar :=
    ChartFramedFieldRecipe.scalar C.normalization.recipe D.context_recipe D.recipe
  let HasRecipe : ∀ {Tag : Type} {m n k : ℕ} {F : FlagSignature m k}
      {b : Space n}, RealPacketField Tag F n b → Prop :=
    fun P => Nonempty (ChartFramedFieldRecipe P)
  have hscalar : Nonempty (ChartFramedFieldRecipe C.assembly.system.scalar) :=
    Hilbert16.RawPackets.realPacketField_property_of_metadata (@HasRecipe)
      C.assembly.scaleCount C.assembly.freeCount C.assembly.ordinaryCount
      C.assembly.signature C.assembly.point C.assembly.tag C.assembly.scalar ⟨scalarSource⟩
  exact { compilation := C, scalar_recipe := hscalar.some }

/-- Bounded-clock atoms produce actual raw residuals with retained chart
sources before normalization or assembly.
Source: 04-calculus.tex:90–158,245–354; 11-counting.tex:838–879. -/
theorem exists_mappedChartFramedRawData
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hsmall : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary) :
    Nonempty (ChartFramedRawData T) := by
  exact ⟨(chartFramedAtomSelection H hsmall).toRawData⟩

/-- Select the actual raw residuals, their normalized maps and their square
sum together on the same initial chart.
Source: `04-calculus.tex:95–109,223–241,245–354`,
`11-counting.tex:864–894`. -/
def mappedChartFramedSquaresWithSamples
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (bounded : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary)
    (_zero : ∀ q, sequence q ∈ G.zeros) :
    {P : Σ raw : ChartFramedRawData T, ChartFramedCommonSystemSource raw //
      P.2.compilation.normalization.MappedSquares ∧ P.2.compilation.normalization.SquareSampleMaps} := by
  let atoms := chartFramedAtomSelectionWithSamples H bounded
  let compiled := constructAtomicRawCompilationWithSamples atoms.val.packet
    (fun i => (atoms.property.2 i).some)
  let raw := atoms.val.toRawData
  let chosen := exists_scalarNormalization_with_samples raw.packet
    (fun j => (compiled.val.residual j).evalMap) (fun j => (compiled.property j).some)
  let N := chosen.choose
  let source : SourceScalarCompilation raw.packet :=
    { normalization := N
      assembly := (exists_scalarAssembly_recipe raw.packet N.normalization N.recipe).some }
  exact ⟨⟨raw,raw.constructCommonSystem source⟩,chosen.choose_spec⟩

/-- The mapped atomic producer, its raw residuals and their common scalar
are supplied together, keeping the same source compilation. -/
def mappedChartFramedCommonSystemWithSquares
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hsmall : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary)
    (hzero : ∀ q, sequence q ∈ G.zeros) :
    {P : Σ raw : ChartFramedRawData T, ChartFramedCommonSystemSource raw //
      P.2.compilation.normalization.MappedSquares} :=
  let selected := mappedChartFramedSquaresWithSamples H hsmall hzero
  ⟨selected.val, selected.property.1⟩

/-- Retain the chart-framed construction of the mapped scalar. -/
def mappedChartFramedCommonSystem
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (hsmall : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary)
    (hzero : ∀ q, sequence q ∈ G.zeros) :
    Σ raw : ChartFramedRawData T, ChartFramedCommonSystemSource raw :=
  (mappedChartFramedCommonSystemWithSquares H hsmall hzero).1

end Hilbert16.TerminalAtlas
