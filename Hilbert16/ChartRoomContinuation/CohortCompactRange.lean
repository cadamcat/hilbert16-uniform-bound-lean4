import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketPolynomial
import Hilbert16.Blueprint.FlagCalculus.Arithmetic.PacketTuple
import Hilbert16.Blueprint.FlagCalculus.DemandItemFits
import Hilbert16.Blueprint.FlagCalculus.FrameInputs
import Hilbert16.Blueprint.FlagCalculus.FramePackage.FrameLibraryData
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationAmplitude
import Hilbert16.Blueprint.FlagCalculus.Interpolation.InterpolationStrip
import Hilbert16.Blueprint.FlagCalculus.Interpolation.LowerJetInterpolant
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationDatum
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationRequest
import Hilbert16.Blueprint.FlagCalculus.Interpolation.OrdinaryInterpolationScheme
import Hilbert16.Blueprint.FlagCalculus.PreparationKeepsHeld
import Hilbert16.Blueprint.FlagChartFrame
import Hilbert16.Blueprint.Matching.UnboundedRecords.DivergentTerminalGraph
import Hilbert16.Blueprint.PacketData
import Hilbert16.Blueprint.PacketRealizations
import Hilbert16.Blueprint.PacketTests
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.Systems
import Hilbert16.FramePolynomial.AtomicPayloadContext
import Hilbert16.FramePolynomial.ContextSourceCut
import Hilbert16.FramePolynomial.PayloadCore
import Hilbert16.FramePolynomial.PayloadReady
import Hilbert16.FramePolynomial.Pending.CutPayloadRebase
import Hilbert16.FramePolynomial.Pending.FramePolyJoint.Request
import Hilbert16.InversePackets.Pending.RetainedInverseTransportPullback.DatumEstimates.ComplexSupply.ChartData.CompactRange
import Hilbert16.RawPacketCovers.AtomicCompiler
import Hilbert16.RawPackets.AtomicFrameCohort
import Hilbert16.RawPackets.AtomicFrameParts
import Hilbert16.RawPackets.FrameChartDefs
/-! # The common ordinary range of selected cohort interpolants -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.FramePolynomial.ChartRoomAssembly

open Hilbert16.Blueprint Hilbert16.PacketCalculus Hilbert16.RawPackets Hilbert16.RawPacketCovers
  Hilbert16.OneRateLayers Hilbert16.LocalElimination Hilbert16.InversePackets.DatumEstimates

set_option maxHeartbeats 1000000 in
/-- The cohort plan uses the ordinary room of its actual prepared context.
That room gives a single compact chart range for the selected interpolants
with sufficiently small amplitude, uniformly before the samples.
Source: `03-separation.tex:91–112`, `04-calculus.tex:46–77,751–786`. -/
theorem atomicFramePayload_compact_interpolation_range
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
    let O := (D.plan R).working.ordinary
    ∃ range : Set (ComplexSpace H.ordinaryCount), IsCompact range ∧
      range ⊆ X.extension.domain ∧ range ⊆ O.larger ∧
      ∃ tolerance : ℝ, 0 < tolerance ∧
        ∀ (Q : OrdinaryInterpolationRequest H.ordinaryCount H.point), Q.room = O →
          ∀ (scheme : OrdinaryInterpolationScheme Q) (seed : OrdinaryInterpolationDatum Q)
            (bump : ℝ), 0 < bump → bump ≤ scheme.scale →
            ∀ I : LowerJetInterpolant Q seed scheme.scale bump scheme.constant,
              ((Q.matchOrder + 3 : ℕ) : ℝ) * scheme.constant * interpolationAmplitude seed bump < tolerance →
              ∀ z ∈ interpolationStrip Q.width, |z.im| ≤ 1 → I.test.value z ∈ range := by
  let contextRequest := framePolyPayloadContextRequest A p Z prepare (fun Q =>
    frameContextSourceRequest X.packet.core
      (frameJointRequest A p (fun e => L.growthBound (index e)) L.contextGrowthBound Q)) R
  exact chartInterpolation_compact_region X.packet contextRequest

#print axioms atomicFramePayload_compact_interpolation_range

end Hilbert16.FramePolynomial.ChartRoomAssembly
