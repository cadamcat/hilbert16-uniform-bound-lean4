import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryClockData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteActualEndpoints
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteEndpointPath
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryFiniteSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundaryReferenceCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedEndpointArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteEndpointReanchor
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFiniteFlowOperation
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSeriesIdentity
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # An open three-stage composition in the old independent boundary arguments -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {D : MixedBoundaryClockData C sequence} {limit : Space a}
  (F : MixedBoundaryFiniteSource D limit)

namespace MixedBoundaryFiniteSource

def firstArguments (A : ℝ) (x : Space a) :=
  mixedIntegerSeriesLeft D.referenceCertificate F.normalization A (D.referencePoint x)

def seriesArguments (A : ℝ) (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) (x : Space a) :=
  mixedIntegerSeriesArguments D.referenceCertificate F.fieldRoom F.normalization A
    (O true).operation (D.referencePoint x)

def seriesMiddle (A : ℝ) (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) (x : Space a) : ℝ :=
  mixedIntegerSeriesMiddle D.referenceCertificate F.fieldRoom F.normalization F.source A
    (O true).operation (D.referencePoint x)

def lastArguments (A : ℝ) (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) (x : Space a) :=
  mixedIntegerSeriesRight D.referenceCertificate F.fieldRoom F.normalization F.source A
    (O true).operation (D.referencePoint x)

def seriesTransfer (A : ℝ) (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) (x : Space a) : ℝ :=
  mixedIntegerSeriesTransfer D.referenceCertificate F.fieldRoom F.normalization F.source A
    (fun b => (O b).operation) (D.referencePoint x)

def seriesDomain (A : ℝ) (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) : Set (Space a) :=
  K.domain ∩ D.referencePoint ⁻¹' mixedIntegerSeriesDomain D.referenceCertificate
    F.fieldRoom F.normalization F.source A (fun b => (O b).operation)

theorem seriesDomain_open (A : ℝ) (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) :
    IsOpen (F.seriesDomain A O) :=
  K.domain_open.inter ((mixedIntegerSeriesDomain_open D.referenceCertificate
    F.fieldRoom F.normalization F.source A (fun b => (O b).operation)).preimage
      (continuous_iff_continuousAt.mpr fun x => (D.referencePoint_analytic x).continuousAt))

/-- The successive independent finite flows are analytic on the pulled-back
old domain before any clock, state or coefficient graph ties.
Source: 10-terminal.tex:846–945,973–1029; 11-counting.tex:724–778. -/
theorem seriesTransfer_analytic (A : ℝ) (O : Bool → MixedFiniteFlowOperation D.referenceCertificate) :
    AnalyticOnNhd ℝ (F.seriesTransfer A O) (F.seriesDomain A O) := by
  intro x hx
  exact (mixedIntegerSeriesTransfer_analytic D.referenceCertificate F.fieldRoom
    F.normalization F.source A (fun b => (O b).operation) (D.referencePoint x) hx.2).comp
      (D.referencePoint_analytic x)

theorem firstArguments_actual (A : ℝ) {x : Space a} (hx : x ∈ K.domain) :
    F.firstArguments A x = F.actualEndpointArguments A true x := by
  unfold firstArguments mixedIntegerSeriesLeft actualEndpointArguments endpointArguments
  rw [D.reference_layout,(mixedEndpointTime_endpoints _).1,K.solution_initial x hx,C.input_identity x hx]
  rfl

end MixedBoundaryFiniteSource
end Hilbert16.RawPackets
