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
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointAlternative
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallRooms
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual admitted secondary calls from the original zero-slope data -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

def MixedUndampedZeroSecondaryCallSourceData {a : ℕ} {K : ScalarKernel a} {S : MixedSpec}
    (C : MixedCertificate K S) (sequence : ℕ → Space a) (limit : Space a) : Prop :=
  (∃ (rates : MixedUndampedSlopeData S 0) (V : MixedUndampedInteriorCenter C sequence)
      (U : MixedUndampedPreparedSource C V limit 0 rates) (D : MixedZeroSlopeEndpointData U),
    Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, mixedUndampedMiddleArguments (S := S) C U.cut (sequence (V.subsequence n)) ∈
      U.source.room.kernel.domain) ∧ U.WholeMiddle ∧ U.MiddleCallRoom ∧
    Nonempty (MixedZeroSlopeSecondaryCallData D)) ∨
  (∃ r : ℝ, 0 < r ∧ Tendsto
    (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r) ∧
    ((∃ j, S.left.rate r j = 0) ∨ ∃ j, S.right.rate r j = 0))

/-- Both actual endpoint sources receive one fixed cut and a common
subsequence carrying their independent rooms, original-path inputs and
full half-state bounds. The old zero-rate boundary alternative is retained.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_zero_slope_actual_secondary_calls
    {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
    {sequence : ℕ → Space a} {limit : Space a}
    (data : MixedUndampedZeroEndpointSourceData C sequence limit) :
    MixedUndampedZeroSecondaryCallSourceData C sequence limit := by
  rcases data with ⟨rates,V,U,ratio,ha,whole,calls,⟨D⟩⟩ | boundary
  · exact Or.inl ⟨rates,V,U,D,ratio,ha,whole,calls,mixed_zero_slope_secondary_call_rooms D⟩
  · exact Or.inr boundary

end Hilbert16.RawPackets
