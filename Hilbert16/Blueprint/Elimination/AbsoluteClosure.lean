import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.CommonFlags
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.Elimination.SourceData
import Hilbert16.Blueprint.ExponentCoordinates
import Hilbert16.Blueprint.FlagCalculus.PreparedEvaluations
import Hilbert16.Blueprint.FlagCalculus.Sequences
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.HeightSelection
import Hilbert16.Blueprint.Matching.AbsoluteZeros
import Hilbert16.Blueprint.Matching.ContextSources
import Hilbert16.Blueprint.Matching.FreeRecovery
import Hilbert16.Blueprint.PacketNonvacuity
import Hilbert16.Blueprint.PrimitiveFieldRetest
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RealPacketConstructors
import Hilbert16.Blueprint.RetestableFields
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.FlagSequences.ExtensionTransport
import Hilbert16.FramePolynomial.Pending.CanonicalFramePolyPath.Design.ConstructedTransportRoute
import Hilbert16.OneRateLayers.Pending.FlagChartExtensionExists
import Hilbert16.OrdinaryProducers.SameRoomDerivative
import Hilbert16.PacketCalculus.PolyPacket
import Hilbert16.RawPackets.FrameAtomSelectionSources
import Hilbert16.RawPackets.Pending.FieldPropertyTransport
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.Retest.FlagInsertion
import Hilbert16.RetestCompatibility.Ordinary.PolynomialConstruction
import Hilbert16.RetestCompatibility.Ordinary.SourceRecipe
import Hilbert16.TerminalAtlas.ChartFramedRecipe.BackgroundTailCoordinates
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Recipe
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalAtlas.InitialChartField
import Hilbert16.TerminalAtlas.InitialChartFieldOf
import Hilbert16.TerminalAtlas.Pending.OrdinaryCoordinates.Recovery
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicRawCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.NormalizationConstruction
import Hilbert16.TerminalModels.Pending.TerminalRecipe.SelectedMonomialConstruction
/-!
# Absolute-zero closure from actual terminal packet elimination

The unbounded alternative keeps the original total tuple, all strict
domains, and the chosen recoverable free input. The bounded alternative
uses its actual analytic graph and the same generated-system zero germs.
-/

noncomputable section

namespace Hilbert16.Blueprint.Elimination

/-- Compile each fixed generated zero sequence into the bounded analytic
alternative or apply exact packet elimination and recover a nonisolated
original total zero. This composition preserves all original parameters,
auxiliary coordinates, graph ties and strict domains.
Source: `05-elimination.tex:1053–1135`; `11-counting.tex:704–936`. -/
theorem terminal_sequential_resolution (a n m : ℕ) (S : OpenSystem a n m)
    (E : TerminalSystem S) : TerminalSequentialResolution S :=
  Hilbert16.FramePolynomial.terminal_sequential_resolution_of_transport a n m S E

/-- Every fixed finite differential/algebraic generated system has finitely
many isolated real zeros with its entire original domain retained. All old
parameters and every added coordinate remain variables in this assertion.
Source: `05-elimination.tex:1053–1135`. -/
theorem terminal_absolute_zero_closure (a n m : ℕ) (S : OpenSystem a n m)
    (E : TerminalSystem S) : S.AbsoluteZeroClosure :=
  absolute_zero_of_terminal_resolution S (terminal_sequential_resolution a n m S E)

#print axioms terminal_sequential_resolution
#print axioms terminal_absolute_zero_closure

end Hilbert16.Blueprint.Elimination
