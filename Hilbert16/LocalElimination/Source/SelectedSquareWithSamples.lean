import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapLaw
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.MapSamples
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.PolynomialTransport.PolynomialMapSamples
import Hilbert16.LocalElimination.Source.ScalarNormalizationWithSamples
import Hilbert16.LocalElimination.Source.SelectedSquareInitialContext
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.PacketCalculus.OrdinaryTerminalPolynomial
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.Scalar
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicScalarCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
/-! # The common chart and square sum with the actual local maps -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.TerminalAtlas

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets
  Hilbert16.RawPacketCovers Hilbert16.TerminalModels.TerminalRecipe Hilbert16.PacketCalculus
  Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial Hilbert16.LocalElimination
open scoped Topology

/-- The retained initial chart and the normalization's actual map
transports give the full test law for its finite square sum.
Source: `03-separation.tex:91–112,1211–1287`,
`04-calculus.tex:95–109,223–241,245–354,663–817`,
`11-counting.tex:864–894`. -/
theorem mappedChartFramedSquaresWithSamples_outputLaw
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (bounded : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary)
    (zero : ∀ q, sequence q ∈ G.zeros)
    (room : H.roomFree = H.coordinates.freeDomain) :
    let selected := mappedChartFramedSquaresWithSamples H bounded zero
    ComplexDatumLaw (polyOrdinaryTerminalCore selected.1.2.compilation.normalization.recipe.squares.tuple
      (sumSquaresPoly T.equationCount)) := by
  let selected := mappedChartFramedSquaresWithSamples H bounded zero
  let N := selected.val.2.compilation.normalization
  let X := N.recipe.squares.tuple
  let maps := fun j => (selected.property.2 j).some.1
  let p := sumSquaresPoly T.equationCount
  have law : ComplexDatumLaw selected.val.1.packet.context.core :=
    selectedSquareContextLaw H bounded zero room
  exact core_law_of_map X maps p law (fun j => (selected.property.2 j).some.2.property)
    (polynomialMapSamples X maps p (fun j => (selected.property.2 j).some.2.val))

#print axioms mappedChartFramedSquaresWithSamples_outputLaw

end Hilbert16.TerminalAtlas
