import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalCallFlagInput
import Hilbert16.Blueprint.PacketCoefficients
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.RetestCoordinates
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.LocalElimination.Source.ForwardCohortRoom
import Hilbert16.LocalElimination.Source.ForwardRoomIntersection
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.RawPackets.MixedForwardCohortSources
import Hilbert16.RawPackets.Pending.AtomicFrameContext
import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart
import Hilbert16.RawPackets.PrimitiveChartSource
import Hilbert16.RawPackets.PrimitiveLibraryForwardPlanSources
/-! # Joint atomic frames on the rooms of the actual library cohorts -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.RawPackets

open Hilbert16.Blueprint Hilbert16.LocalElimination Hilbert16.RawPacketCovers

/-- The canonical cohort law specializes to the exact input and derivative
word stored in the chart. Source: 04-calculus.tex:90–158; 11-counting.tex:838–871. -/
theorem atomicFrameChart_forward_sources
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (libraries : ∀ j, PrimitiveLibraryForwardCohorts (T.call j).primitive.library) :
    ∀ j, match H.input j with
      | .ordinary .. => True
      | .primitive input _ => ∀ word, ForwardFreeRoomCohort input word
          ((T.call j).primitive.library.packet H.scaleCount H.ordinaryCount H.freeCount
            H.signature H.point H.coordinates input word).core.tree.array := by
  intro j
  cases H.input j with
  | ordinary => trivial
  | primitive input identity =>
    exact libraries j H.scaleCount H.ordinaryCount H.freeCount H.signature
      H.point H.coordinates input

/-- Construct the context on the finite intersection of the exact selected
cohort rooms. The underlying normalized chart and its actual call inputs
determine the library arrays. Source: 04-calculus.tex:90–158; 11-counting.tex:838–871. -/
theorem AtomicFrameChart.context_with_forward_cohorts
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (parentRoom : H.roomFree = H.coordinates.freeDomain)
    (parentForward : ForwardFreeSet H.signature H.point H.roomFree)
    (libraries : ∀ j, PrimitiveLibraryForwardCohorts (T.call j).primitive.library)
    (large : ∃ i j word, A.atom i = .primitive j word ∧ ¬ (H.input j).IsOrdinary) :
    ∃ X : AtomicFrameContext H, RootForwardFreeRoom X.field.core ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
        X.field.data.uniform_forward_anchors ∧
      Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
        X.field.data.uniform_forward_anchors ∧
      Nonempty (PrimitiveChartFieldConstruction H.coordinates X.field) ∧
      ∀ i j word, A.atom i = .primitive j word → ¬ (H.input j).IsOrdinary →
        ∃ Y : AtomicFrameAtom X (A.atom i),
          Nonempty (PrimitiveChartFieldConstruction H.coordinates Y.field) :=
  atomicFrameBase_with_forward_sources_and_sourceRetention_exists H parentRoom parentForward
    (atomicFrameChart_forward_sources H libraries) large

#print axioms atomicFrameChart_forward_sources
#print axioms AtomicFrameChart.context_with_forward_cohorts

end Hilbert16.RawPackets
