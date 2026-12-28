import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointAnalytic
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeFullArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSecondaryOperationData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSeriesActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryLargeSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Open successive admissions of the seven-stage composition -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Hilbert16.Blueprint

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  {F : MixedBoundaryLargeSource D limit}
  {T : MixedBoundaryLargeEndpointData F} {B : MixedBoundaryLargeSecondaryCallData T}
  (O : MixedBoundaryLargeSecondaryOperationData B)

namespace MixedBoundaryLargeSecondaryOperationData

def fullEntryDomain : Set (Space a) :=
  F.cutDomain ∩ (F.leftArguments) ⁻¹' O.endpointDomain true

def fullSourceDomain : Set (Space a) :=
  O.fullEntryDomain ∩ O.fullMiddleArguments ⁻¹' F.source.room.kernel.domain

def fullDomain : Set (Space a) :=
  O.fullSourceDomain ∩ O.fullRightArguments ⁻¹' O.endpointDomain false

theorem endpointDomain_open (outer : Bool) : IsOpen (O.endpointDomain outer) :=
  mixedIntegerSeriesDomain_open D.referenceCertificate (T.fieldRoom outer) T.normalization (T.source outer)
    B.cutData.cut (O.seriesOperations outer)

theorem endpointTransfer_analytic (outer : Bool) :
    AnalyticOnNhd ℝ (O.endpointTransfer outer) (O.endpointDomain outer) :=
  mixedIntegerSeriesTransfer_analytic D.referenceCertificate (T.fieldRoom outer) T.normalization (T.source outer)
    B.cutData.cut (O.seriesOperations outer)

theorem fullEntryDomain_open : IsOpen O.fullEntryDomain :=
  (show AnalyticOnNhd ℝ (F.leftArguments) (F.cutDomain) from
    fun x hx => F.leftArguments_analytic hx.1).continuousOn.isOpen_inter_preimage
      (F.cutDomain_open) (O.endpointDomain_open true)

theorem fullFirstValue_analytic : AnalyticOnNhd ℝ O.fullFirstValue O.fullEntryDomain := by
  intro x hx
  exact (O.endpointTransfer_analytic true _ hx.2).comp
    (F.leftArguments_analytic hx.1.1)

theorem fullMiddleArguments_analytic : AnalyticOnNhd ℝ O.fullMiddleArguments O.fullEntryDomain := by
  intro x hx
  exact F.stateArguments_analytic hx.1.1 (O.fullFirstValue_analytic x hx)

theorem fullSourceDomain_open : IsOpen O.fullSourceDomain :=
  O.fullMiddleArguments_analytic.continuousOn.isOpen_inter_preimage
    O.fullEntryDomain_open F.source.room.kernel.domain_open

theorem fullMiddleValue_analytic : AnalyticOnNhd ℝ O.fullMiddleValue O.fullSourceDomain := by
  intro x hx
  exact (F.source.room.kernel.transfer_analytic _ hx.2).comp (O.fullMiddleArguments_analytic x hx.1)

theorem fullRightArguments_analytic : AnalyticOnNhd ℝ O.fullRightArguments O.fullSourceDomain := by
  intro x hx
  exact F.endpointStateArguments_analytic false hx.1.1.1 (O.fullMiddleValue_analytic x hx)

theorem fullDomain_open : IsOpen O.fullDomain :=
  O.fullRightArguments_analytic.continuousOn.isOpen_inter_preimage
    O.fullSourceDomain_open (O.endpointDomain_open false)

/-- Each successive stage is analytic on the full independent domain
of its strict admissions, before any argument graph ties are imposed.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778. -/
theorem fullTransfer_analytic : AnalyticOnNhd ℝ O.fullTransfer O.fullDomain := by
  intro x hx
  exact (O.endpointTransfer_analytic false _ hx.2).comp (O.fullRightArguments_analytic x hx.1)

end MixedBoundaryLargeSecondaryOperationData
end Hilbert16.RawPackets
