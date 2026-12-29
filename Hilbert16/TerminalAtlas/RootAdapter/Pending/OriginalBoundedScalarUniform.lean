import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagCalculus.LooseEvaluation
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.ChartRoomContinuation.InitialChartContinuationFromAdmissibleBands
import Hilbert16.LocalElimination.Source.ScalarNormalizationWithSamples
import Hilbert16.TerminalAtlas.RootAdapter.Pending.InitialPolynomialUniform
import Hilbert16.LocalElimination.Source.SelectedSquareInitialContext
/-! # The uniform datum of the original bounded square

Use the captured map reads of the selected square operands on the
literal initial datum of their common chart.
Source: `04-calculus.tex:95–122,223–241,245–354`, `11-counting.tex:864–894`. -/

noncomputable section

namespace Hilbert16.TerminalAtlas.RootAdapter

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom
open Hilbert16.FramePolynomial.ChartRoomAssembly Hilbert16.LocalElimination Hilbert16.OneRateLayers
open Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.RawPacketCovers Hilbert16.TerminalAtlas
open Hilbert16.FramePolynomial Hilbert16.InversePackets.DatumEstimates.CapturedPolynomial

private theorem initialPolynomial_uniform_of_context_eq
    {m n k s : ℕ} {F : FlagSignature m k} {b : Space n}
    (C : RealFlagCoordinates F n b) (hm : 0 < m) (E : FlagChartExtension C)
    (lifts : InitialChartRoomLifts C hm E) {base : PacketCore (FlagLift F) F n b}
    (same : base = initialChartCore C hm E C.freeDomain C.free_open Set.Subset.rfl)
    (A : PacketTuple base s) (maps : ∀ i, LooseEvaluationMap base (A.core i))
    (p : PacketPolynomial s) (reads : ∀ i, PreparationReadsWords (maps i).prepare)
    (transport : ∀ i, MapSampleTransport (maps i)) :
    UniformDatumLaw (polyOrdinaryTerminalCore A p) := by
  subst base
  exact initialPolynomial_uniformDatumLaw C hm E lifts A maps p reads transport

/-- The sampled normalization equips its own square core with uniform
data on the bounded chart. -/
theorem selectedSquare_uniformScalar
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (bounded : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary)
    (zero : ∀ q, sequence q ∈ G.zeros)
    (room : H.roomFree = H.coordinates.freeDomain) :
    let selected := mappedChartFramedCommonSystemWithSquares H bounded zero
    UniformDatumLaw selected.1.2.compilation.normalization.normalization.scalar.core := by
  let selected := mappedChartFramedSquaresWithSamples H bounded zero
  let atoms := chartFramedAtomSelection H bounded
  let hm := (H.signature.freeNode H.retainedFree).pos
  let tuple := selected.val.2.compilation.normalization.recipe.squares.tuple
  let maps := fun j => (selected.property.2 j).some.1
  change UniformDatumLaw selected.val.2.compilation.normalization.normalization.scalar.core
  rw [selected.property.1.2]
  exact initialPolynomial_uniform_of_context_eq H.coordinates hm atoms.context.extension
    (initialChartRoomLifts_from_admissible_bands H.coordinates hm atoms.context.extension)
    (mappedChartFramedRaw_contextCore H bounded room) tuple maps (sumSquaresPoly T.equationCount)
    (fun j => (selected.property.2 j).some.2.property)
    (fun j => (selected.property.2 j).some.2.val)

end Hilbert16.TerminalAtlas.RootAdapter
