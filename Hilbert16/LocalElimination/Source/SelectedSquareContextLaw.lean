import Hilbert16.Blueprint.Elimination.PacketCharts
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.FlagGeometry
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.Matching.UnboundedRecords.TerminalRawPacketData
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.CleanRoom.Calculus.UniformForwardData
import Hilbert16.CleanRoom.Tools.RefinedInitialUniform
import Hilbert16.FramePolynomial.ChartRoomContinuationStatement
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.Records
import Hilbert16.LocalElimination.TestLaws
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyRebaseDomains
import Hilbert16.OneRateLayers.PathSupply.CertifiedFamilyStartRestrictions
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
import Hilbert16.TerminalAtlas.ChartFramedRecipe.Construction
import Hilbert16.TerminalAtlas.ChartFramedRecipe.MappedAtoms
import Hilbert16.TerminalAtlas.InitialChartCore
import Hilbert16.TerminalModels.Pending.TerminalRecipe.FrameAtomicScalarCompilation
import Hilbert16.TerminalModels.Pending.TerminalRecipe.ScalarNormalizationMaps.SquaresPoly
/-! # The initial chart law on the selected residual context -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.LocalElimination

open Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.RawPackets
  Hilbert16.RawPacketCovers Hilbert16.TerminalAtlas Hilbert16.CleanRoom
  Hilbert16.FramePolynomial

set_option maxHeartbeats 1000000 in
/-- The bounded-clock residuals retain the literal initial chart as their
common context when the frame keeps its chart's free domain.
Source: 04-calculus.tex:90–158,245–313; 11-counting.tex:838–871. -/
theorem mappedChartFramedRaw_contextCore {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (bounded : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary)
    (room : H.roomFree = H.coordinates.freeDomain) :
    let atoms := chartFramedAtomSelection H bounded
    atoms.toRawData.packet.context.core =
      initialChartCore H.coordinates (H.signature.freeNode H.retainedFree).pos
        atoms.context.extension H.coordinates.freeDomain H.coordinates.free_open
        Set.Subset.rfl := by
  let atoms := chartFramedAtomSelection H bounded
  let hm := (H.signature.freeNode H.retainedFree).pos
  change initialChartCore H.coordinates hm atoms.context.extension H.roomFree
    H.roomFree_open H.roomFree_subset = _
  have sameCore (V : Set (Space H.freeCount)) (hV : IsOpen V)
      (sub : V ⊆ H.coordinates.freeDomain) (eq : V = H.coordinates.freeDomain) :
      initialChartCore H.coordinates hm atoms.context.extension V hV sub =
        initialChartCore H.coordinates hm atoms.context.extension H.coordinates.freeDomain
          H.coordinates.free_open Set.Subset.rfl := by
    subst V
    rfl
  exact sameCore H.roomFree H.roomFree_open H.roomFree_subset room

/-- The selected residuals use the initial chart on its original free room.
Apply the initial continuation on that same chart.
Source: `03-separation.tex:91–112`, `04-calculus.tex:663–817`,
`11-counting.tex:864–894`. -/
theorem selectedSquareContextLaw_of_initial
    {a n m extra : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {A : TerminalAtomicPresentation T}
    (H : AtomicFrameChart A)
    (bounded : ∀ i j word, A.atom i = .primitive j word → (H.input j).IsOrdinary)
    (zero : ∀ q, sequence q ∈ G.zeros)
    (room : H.roomFree = H.coordinates.freeDomain)
    (initial : InitialChartRoomLifts H.coordinates (H.signature.freeNode H.retainedFree).pos
      (chartFramedAtomSelection H bounded).context.extension) :
    ComplexDatumLaw (mappedChartFramedCommonSystemWithSquares H bounded zero).1.1.packet.context.core := by
  change ComplexDatumLaw (chartFramedAtomSelection H bounded).toRawData.packet.context.core
  have core := mappedChartFramedRaw_contextCore H bounded room
  change (chartFramedAtomSelection H bounded).toRawData.packet.context.core =
    initialChartCore H.coordinates (H.signature.freeNode H.retainedFree).pos
      (chartFramedAtomSelection H bounded).context.extension H.coordinates.freeDomain
      H.coordinates.free_open Set.Subset.rfl at core
  rw [core]
  obtain ⟨D,supply,start,rebase,growth,_⟩ := initialChart_uniform_of_roomLifts _ _ _ initial
  exact ⟨D,supply,start,rebase,growth⟩

#print axioms mappedChartFramedRaw_contextCore
#print axioms selectedSquareContextLaw_of_initial

end Hilbert16.LocalElimination
