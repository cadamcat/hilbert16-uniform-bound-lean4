import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Hilbert16.Blueprint.ComplexGerms
import Hilbert16.Blueprint.Elimination.ExactZeroChartRecord
import Hilbert16.EliminationCharts.PacketOrdinaryFlags
import Hilbert16.Blueprint.FlagCalculus.Positive.PositivePacketEstimates
import Hilbert16.Blueprint.FlagCalculus.FramePackage.BaseFrameLibrary
import Hilbert16.Blueprint.FlagCalculus.RealPacketEquation.PacketRealImplicitRoom
import Hilbert16.OrdinaryProducers.SectionCore
import Hilbert16.Blueprint.FlagCalculus.FramePackage.PreparedScaleLossTransport
import Hilbert16.RawPackets.JointFrameCore
import Hilbert16.Blueprint.Terminal.Boundary.KernelBoundaryReduction
import Hilbert16.Blueprint.FlagCalculus.Analytic.AnalyticCoefficientWords
import Hilbert16.Blueprint.Pending.ChartFrameLibraryPlannedSeeds
import Hilbert16.TerminalAtlas.Pending.OrdinaryCoordinates.Recovery
import Hilbert16.Blueprint.FlagCalculus.Symbols.MonomialPacket
import Hilbert16.Blueprint.Elimination.ProductRestriction.ProductRestriction
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.EliminationCenters.PacketDomains
import Hilbert16.Blueprint.FlagCalculus.OrdinaryBackgrounds
import Hilbert16.Blueprint.AffineOrdinaryInputs
import Hilbert16.Blueprint.OrdinaryFunctionSources.OrdinaryFunctionSourceConstruction
import Hilbert16.Blueprint.FlagCalculus.ZeroTargets
import Hilbert16.ExponentialMonomial.TaylorFormal
import Hilbert16.OrdinaryPacketPackages.Sharp.Core
import Hilbert16.RetestCompatibility.Ordinary.MonomialProductConstruction
import Hilbert16.RetestCompatibility.Ordinary.Pending.DerivativePassive.RetainedSymbolCore
import Hilbert16.Blueprint.Matching.JetLifts.BoundedTerminalJetCorner
import Hilbert16.RawPacketCovers.LiteralCover
import Hilbert16.FramePolynomial.Pending.CanonicalFramePolyPath.Design.ConstructedTransportRoute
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

end Hilbert16.Blueprint.Elimination
