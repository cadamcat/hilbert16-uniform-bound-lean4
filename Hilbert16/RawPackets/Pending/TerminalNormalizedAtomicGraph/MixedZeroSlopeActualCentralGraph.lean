import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeActualFirstEndpointState
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeActualSecondaryFlows
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeCentralSourceActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstEndpointStateActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFirstSourceActual
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeFullComposition
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # The central source on the same actual two-call graph -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def MixedUndampedZeroCentralGraphData
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a) (limit : Space a) : Prop :=
  (∃ (rates : MixedUndampedSlopeData S 0) (V : MixedUndampedInteriorCenter C sequence)
      (U : MixedUndampedPreparedSource C V limit 0 rates) (D : MixedZeroSlopeEndpointData U),
    Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, mixedUndampedMiddleArguments (S := S) C U.cut (sequence (V.subsequence n)) ∈
      U.source.room.kernel.domain) ∧ U.WholeMiddle ∧ U.MiddleCallRoom ∧
    ∃ T : MixedZeroSlopeSecondaryCallData D, T.WholeFlow ∧
      (∃ O : MixedZeroSlopeSecondaryOperationData T, O.FullComposition ∧ O.FirstSourceFiniteGraph ∧ O.FirstEndpointFiniteState ∧ O.CentralFiniteGraph)) ∨
  (∃ r : ℝ, 0 < r ∧ Tendsto
    (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r) ∧
    ((∃ j, S.left.rate r j = 0) ∨ ∃ j, S.right.rate r j = 0))

/-- The original inputs construct both the first and central source calls
on one finite graph with independent ambient admissions, retaining the
first endpoint state and both actual canonical libraries and regimes.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789,838–871. -/
theorem mixed_zero_slope_actual_central_graph
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
    {sequence : ℕ → Space a} {limit : Space a}
    (data : MixedUndampedZeroFirstEndpointStateData C sequence limit) :
    MixedUndampedZeroCentralGraphData C sequence limit := by
  rcases data with ⟨rates,V,U,D,ratio,ha,whole,calls,T,hflow,⟨O,full,firstGraph,state⟩⟩ | boundary
  · exact Or.inl ⟨rates,V,U,D,ratio,ha,whole,calls,T,hflow,O,full,firstGraph,state,O.central_finite_graph full⟩
  · exact Or.inr boundary

end Hilbert16.RawPackets
