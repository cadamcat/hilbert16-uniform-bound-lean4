import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.ChartRoomContinuation.InitialChartContinuationFromAdmissibleBands
import Hilbert16.LocalElimination.Source.SelectedSquareContextLaw
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.MappedAtoms
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicScalarCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
/-! # The initial chart continuation of the selected square sum -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets
  Hilbert16.RawPacketCovers Hilbert16.TerminalAtlas
  Hilbert16.FramePolynomial.ChartRoomAssembly

/-- The selected square's source context has the initial chart continuation.
Source: `03-separation.tex:91–112`, `04-calculus.tex:663–817`,
`11-counting.tex:864–894`. -/
theorem selectedSquareContextLaw
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (bounded : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary)
    (zero : ∀ q, sequence q ∈ G.zeros)
    (room : H.roomFree = H.coordinates.freeDomain) :
    ComplexDatumLaw (mappedChartFramedCommonSystemWithSquares H bounded zero).1.1.packet.context.core :=
  selectedSquareContextLaw_of_initial H bounded zero room
    (initialChartRoomLifts_from_admissible_bands H.coordinates (H.signature.freeNode H.retainedFree).pos
      (chartFramedAtomSelection H bounded).context.extension)

#print axioms selectedSquareContextLaw

end Hilbert16.LocalElimination
