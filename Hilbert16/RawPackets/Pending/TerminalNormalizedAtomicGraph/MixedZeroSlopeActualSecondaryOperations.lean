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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeActualSecondaryFlows
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryOperationData
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Four ordinary operations from the actual original zero-slope inputs -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def MixedUndampedZeroSecondaryOperationSourceData
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a) (limit : Space a) : Prop :=
  (∃ (rates : MixedUndampedSlopeData S 0) (V : MixedUndampedInteriorCenter C sequence)
      (U : MixedUndampedPreparedSource C V limit 0 rates) (D : MixedZeroSlopeEndpointData U),
    Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, mixedUndampedMiddleArguments (S := S) C U.cut (sequence (V.subsequence n)) ∈
      U.source.room.kernel.domain) ∧ U.WholeMiddle ∧ U.MiddleCallRoom ∧
    ∃ T : MixedZeroSlopeSecondaryCallData D, T.WholeFlow ∧
      Nonempty (MixedZeroSlopeSecondaryOperationData T)) ∨
  (∃ r : ℝ, 0 < r ∧ Tendsto
    (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r) ∧
    ((∃ j, S.left.rate r j = 0) ∨ ∃ j, S.right.rate r j = 0))

/-- The retained original working paths construct all four ordinary
operations on one common selection, while preserving the same three
source libraries, independent rooms and whole secondary flows.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–789,838–871. -/
theorem mixed_zero_slope_actual_secondary_operations
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
    {sequence : ℕ → Space a} {limit : Space a}
    (data : MixedUndampedZeroSecondaryFlowSourceData C sequence limit) :
    MixedUndampedZeroSecondaryOperationSourceData C sequence limit := by
  rcases data with ⟨rates,V,U,D,ratio,ha,whole,calls,T,hflow⟩ | boundary
  · exact Or.inl ⟨rates,V,U,D,ratio,ha,whole,calls,T,hflow,mixed_zero_slope_secondary_operations T⟩
  · exact Or.inr boundary

end Hilbert16.RawPackets
