import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedReciprocalCut
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedCompositionDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSeriesActual
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Open successive admissions of the seven-stage composition -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates} {D : MixedZeroSlopeEndpointData U}
  {T : MixedZeroSlopeSecondaryCallData D} (O : MixedZeroSlopeSecondaryOperationData T)

namespace MixedZeroSlopeSecondaryOperationData

def fullEntryDomain : Set (Space a) :=
  mixedUndampedCutDomain C U ∩ (mixedUndampedLeftArguments C U.cut) ⁻¹' O.endpointDomain true

def fullSourceDomain : Set (Space a) :=
  O.fullEntryDomain ∩ O.fullMiddleArguments ⁻¹' U.source.room.kernel.domain

def fullDomain : Set (Space a) :=
  O.fullSourceDomain ∩ O.fullRightArguments ⁻¹' O.endpointDomain false

theorem endpointDomain_open (outer : Bool) : IsOpen (O.endpointDomain outer) :=
  mixedIntegerSeriesDomain_open C (D.fieldRoom outer) D.normalization (D.source outer)
    T.cutData.cut (O.seriesOperations outer)

theorem endpointTransfer_analytic (outer : Bool) :
    AnalyticOnNhd ℝ (O.endpointTransfer outer) (O.endpointDomain outer) :=
  mixedIntegerSeriesTransfer_analytic C (D.fieldRoom outer) D.normalization (D.source outer)
    T.cutData.cut (O.seriesOperations outer)

theorem fullEntryDomain_open : IsOpen O.fullEntryDomain :=
  (show AnalyticOnNhd ℝ (mixedUndampedLeftArguments C U.cut) (mixedUndampedCutDomain C U) from
    fun x hx => mixedUndampedLeftArguments_analytic C U.cut x hx.1).continuousOn.isOpen_inter_preimage
      (mixedUndampedCutDomain_open C U) (O.endpointDomain_open true)

theorem fullFirstValue_analytic : AnalyticOnNhd ℝ O.fullFirstValue O.fullEntryDomain := by
  intro x hx
  exact (O.endpointTransfer_analytic true _ hx.2).comp
    (mixedUndampedLeftArguments_analytic C U.cut x hx.1.1)

theorem fullMiddleArguments_analytic : AnalyticOnNhd ℝ O.fullMiddleArguments O.fullEntryDomain := by
  intro x hx
  exact mixedUndampedStateMiddleArguments_analytic C U.cut x hx.1.1 (O.fullFirstValue_analytic x hx)

theorem fullSourceDomain_open : IsOpen O.fullSourceDomain :=
  O.fullMiddleArguments_analytic.continuousOn.isOpen_inter_preimage
    O.fullEntryDomain_open U.source.room.kernel.domain_open

theorem fullMiddleValue_analytic : AnalyticOnNhd ℝ O.fullMiddleValue O.fullSourceDomain := by
  intro x hx
  exact (U.source.room.kernel.transfer_analytic _ hx.2).comp (O.fullMiddleArguments_analytic x hx.1)

theorem fullRightArguments_analytic : AnalyticOnNhd ℝ O.fullRightArguments O.fullSourceDomain := by
  intro x hx
  exact mixed_endpoint_state_arguments_analytic C false x
    (mixed_reciprocal_cut_analytic C U.cut x hx.1.1.1) (O.fullMiddleValue_analytic x hx)

theorem fullDomain_open : IsOpen O.fullDomain :=
  O.fullRightArguments_analytic.continuousOn.isOpen_inter_preimage
    O.fullSourceDomain_open (O.endpointDomain_open false)

/-- Each successive stage is analytic on the full independent domain
of its strict admissions, before any argument graph ties are imposed.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem fullTransfer_analytic : AnalyticOnNhd ℝ O.fullTransfer O.fullDomain := by
  intro x hx
  exact (O.endpointTransfer_analytic false _ hx.2).comp (O.fullRightArguments_analytic x hx.1)

end MixedZeroSlopeSecondaryOperationData
end Hilbert16.RawPackets
