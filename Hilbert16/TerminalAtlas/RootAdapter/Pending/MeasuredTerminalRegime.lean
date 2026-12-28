import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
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
import Hilbert16.FramePolynomial.Pending.CanonicalFramePolyPath.Design.ConstructedTransportInputs
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPacketCovers.AtomicFrameCompiler
import Hilbert16.RawPackets.AtomicConcreteCohortFrameSelectionDomains
import Hilbert16.RawPackets.AtomicFramePacketConstruction
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
import Hilbert16.RawPackets.Scalar
import Hilbert16.RawPackets.TerminalConcretePlanSourceChart
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.Retest.FormalArray
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.RootAdapter.JointInput
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredLargeTerminalAssembly
import Hilbert16.TerminalAtlas.RootAdapter.Pending.MeasuredPreparedStart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.NativePreparedStart
import Hilbert16.TerminalAtlas.RootAdapter.Pending.OriginalBoundedScalarUniform
import Hilbert16.TerminalAtlas.RootAdapter.Pending.SelectedUniformLargeCandidate
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ConstructedSelection
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ConstructedSourceSelection
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicScalarCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationOutputSource
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarAssemblyRecipe
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
/-! # The measured initial record in a divergent terminal regime -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.CleanRoom
open Hilbert16.CleanRoom.Refinement Hilbert16.CleanRoom.Route Hilbert16.RawPackets
open Hilbert16.TerminalAtlas Hilbert16.TerminalAtlas.RootAdapter Hilbert16.TerminalModels.TerminalRecipe

/-- The selected terminal graph, raw family and scalar carry a
prepared start on the assembled anchor tail in each divergent regime.
Source: `04-calculus.tex:185–241,1107–1144` and
`11-counting.tex:838–930`. -/
theorem terminalRegime_hasMeasuredNativeStart
    {a n m extra : ℕ} {S : OpenSystem a n m}
    (E : TerminalSystem S) (G : OpenSystem.Generated S extra)
    (sequence : ℕ → Space (a + n + extra)) (zero : ∀ q, sequence q ∈ G.zeros)
    (divergent : ¬ Nonempty (BoundedTerminalJetCorner E G sequence)) :
    ∃ T : DivergentTerminalGraph G sequence,
      ∃ raw : ChartFramedRawData T, ∃ C : ChartFramedCommonSystemSource raw,
        HasPreparedNativeStartWith C.erase.erase.packet.scalar C.erase.erase.packet.anchors
          (measuredStartLists _ _).receipt := by
  classical
  obtain ⟨selected, H, room, forward, sources⟩ :=
    terminal_forward_source_frame_chart_exists E G sequence zero divergent
  have normalization : ∃ (raw : ChartFramedRawData selected.graph)
      (N : ScalarNormalizationSourceData raw.packet raw.packet.raw_source),
      Candidate H zero raw N ∧ UniformDatumLaw N.normalization.scalar.core := by
    by_cases large : ∃ i j word,
        selected.presentation.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary
    · obtain ⟨raw, N, candidate, _, uniform, _⟩ :=
        exists_uniform_large_candidate H zero room forward sources large
      exact ⟨raw, N, candidate, uniform⟩
    · have bounded : ∀ i j word, selected.presentation.atom i = .primitive j word →
          (H.input j).IsOrdinary := by
        intro i j word atom
        exact not_not.mp fun notOrdinary => large ⟨i, j, word, atom, notOrdinary⟩
      obtain ⟨raw, N, candidate⟩ := mapped_candidate H bounded zero room forward
      rcases candidate.2.2 with ⟨h, _⟩ | ⟨small, rawEq, normalEq⟩
      · exact (large h).elim
      · subst raw
        obtain rfl := eq_of_heq normalEq
        exact ⟨_, _, candidate, selectedSquare_uniformScalar H small zero room⟩
  obtain ⟨raw, N, candidate, uniform⟩ := normalization
  obtain ⟨D, s, strict, anchors⟩ := exists_scalarAssembly_recipe_on_tail raw.packet N.normalization N.recipe
  exact ⟨selected.graph, raw, raw.constructCommonSystem ⟨N, D⟩,
    terminalRecipe_hasMeasuredNativeStart candidate room D s strict anchors uniform sources⟩

#print axioms terminalRegime_hasMeasuredNativeStart

end Hilbert16.FramePolynomial
