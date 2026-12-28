import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.ChartRoomContinuation.CohortCompactRange
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # The finite plan used by cohort interpolation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

/-- The cohort overlay keeps the actual context's ordinary room and its
empty comparison list. Its real ordinary inputs lie inside the chart's
radius. Source: `04-calculus.tex:46–77,245–313,751–786`. -/
theorem atomicFramePayload_working_interpolation_conditions
    {a n m extra s : ℕ} {S : OpenSystem a n m}
    {G : OpenSystem.Generated S extra} {sequence : ℕ → Space (a + n + extra)}
    {T : DivergentTerminalGraph G sequence} {presentation : TerminalAtomicPresentation T}
    {H : AtomicFrameChart presentation} {X : AtomicFrameContext H}
    (P : AtomicFrameCohort X)
    (hstates : ∀ h, ∃ Q : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
      (X.packet.data.availability.state h).request = (X.packet.data.plan Q).working)
    (prepare : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point →
      PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point)
    (refines : ∀ R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point,
      R.Refines (prepare R))
    {ι : Type} (W : ι → FrameAtom X.packet.core)
    (L : FrameLibraryData X.packet.data (atomicFramePayloadSource P) prepare refines W)
    (prepareWords : PreparationReadsWords prepare)
    (A : PacketTuple X.packet.core s) (index : Fin s → ι)
    (hindex : ∀ e, (W (index e)).core = A.core e)
    (p : PacketPolynomial s) (Z : ItemDomainLists H.scaleCount H.ordinaryCount H.point)
    (fit : FramePolyPayloadLaterFit prepare A p Z
      (fun e => L.growthBound (index e)) L.contextGrowthBound)
    (R : PacketRequest H.scaleCount H.ordinaryCount H.freeCount H.point) :
    let D := atomicFramePolyPayload_contextualData P hstates prepare refines W L prepareWords A index hindex p Z fit
    (D.plan R).comparisons = [] ∧
      ∀ t : Space H.ordinaryCount, complexify t ∈ (D.plan R).working.ordinary.larger →
        t ∈ Metric.ball H.point X.extension.radius := by
  let contextRequest := framePolyPayloadContextRequest A p Z prepare (fun Q =>
    frameContextSourceRequest X.packet.core
      (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q)) R
  constructor
  · exact X.packet.comparisons contextRequest
  · intro t inside
    change complexify t ∈ (X.packet.data.plan contextRequest).working.ordinary.larger at inside
    simpa only [X.packet.ordinaryDomain_frame] using X.packet.data.ordinary_room contextRequest t inside

#print axioms atomicFramePayload_working_interpolation_conditions

end Hilbert16.FramePolynomial.ChartRoomAssembly
