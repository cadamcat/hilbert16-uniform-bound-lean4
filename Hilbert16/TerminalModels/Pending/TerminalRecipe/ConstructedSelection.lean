import Hilbert16.Blueprint.Matching.UnboundedRecords.CommonFlagPacketSystem
import Hilbert16.TerminalModels.Pending.TerminalRecipe.AtomicRawCompilation
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicScalarCompilation
import Hilbert16.RawPackets.MixedForwardCohortSources
import Hilbert16.RawPackets.Pending.AtomicMapPackets
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ComposedKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointOriginalFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceBackedDivergentGraph.Substitution
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalArgumentExpressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFinalGraphClock
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointProjection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.FullJetRewriting
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SourceGraphRegimes
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedInfiniteRatioReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedImplicitRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedResidualRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteJetRewriting
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CompositionAnchors
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LastEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedDampedEndpointClockBound
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalCoordinateDivergence
import Hilbert16.TerminalModels.Pending.TerminalRecipe.InitialContextPolynomial
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FiniteProvenance
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.CentralRegime
import Hilbert16.RawPackets.Pending.TerminalAtomicAssembly.AtomicNormalization.Atoms
import Hilbert16.RawPackets.Pending.FieldPropertyTransport
import Hilbert16.RawPackets.Pending.CommonChartExtension
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.StableEventualRoom
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioFiniteInner.CopiedSourceRooms
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.FixedEndpoints
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.MovingMiddle
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideAdmission
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.SideRegimes
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBInfiniteRatioLargeInner.UniformCentralFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteActualSourceGraph
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerBoundaryReduction
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.KernelBoundarySubsequence
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.PrimitiveSelectedOrdinaryClocks
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFullMiddleCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.SourceBackedDivergentGraph.AssemblyStep
/-!
# Retaining the selected terminal constructions

The raw residuals retain their finite recipes before normalization. Their
common scalar is assembled from that same raw family, with the recipe
transported through the complete scalar metadata identities.
Source: 04-calculus.tex:245–354; 11-counting.tex:838–894,911–923.
-/

noncomputable section

namespace Hilbert16.TerminalModels.TerminalRecipe

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open Hilbert16.RawPackets Hilbert16.RawPacketCovers

/-- The original raw residual fields retain their actual finite constructions.
Source: 04-calculus.tex:245–354; 11-counting.tex:838–879. -/
structure ConstructedRawData {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence) where
  packet : TerminalRawPacketData T
  recipe : ∀ j, FiniteFieldRecipe (packet.raw j)

/-- The selected common system retains the construction of its same scalar.
Source: 04-calculus.tex:245–354; 11-counting.tex:872–894,911–923. -/
structure ConstructedCommonSystem {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    (T : DivergentTerminalGraph G sequence) where
  packet : CommonFlagPacketSystem T
  scalar_recipe : FiniteFieldRecipe packet.scalar

end Hilbert16.TerminalModels.TerminalRecipe
