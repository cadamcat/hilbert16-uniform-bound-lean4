import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedActualSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedInteriorCenter
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedMiddleSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedPreparedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedRecenteredSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedUndampedSlopeData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeActualSecondaryCalls
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeEndpointData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCallData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryCutData
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedZeroSlopeSecondaryFlow
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedKernel
import Hilbert16.TerminalAnnuli.MixedSolution
/-! # Actual secondary whole flows from the original zero-slope data -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {sequence : ℕ → Space a} {V : MixedUndampedInteriorCenter C sequence}
  {limit : Space a} {rates : MixedUndampedSlopeData S 0}
  {U : MixedUndampedPreparedSource C V limit 0 rates}

/-- The same two actual secondary calls retain their entire original
paths and endpoint transfers, with no change of source library. -/
def MixedZeroSlopeSecondaryCallData.WholeFlow {D : MixedZeroSlopeEndpointData U}
    (T : MixedZeroSlopeSecondaryCallData D) : Prop :=
  ∀ n left,
    EqOn ((D.source left).room.kernel.solution
      (D.secondaryArguments T.cutData.cut (T.subsequence n) left))
      (D.secondaryState T.cutData.cut (T.subsequence n) left) (Icc (0 : ℝ) 1) ∧
    (D.source left).room.kernel.transfer
      (D.secondaryArguments T.cutData.cut (T.subsequence n) left) =
        K.solution (D.originalPoint (T.subsequence n))
          (D.secondaryTime T.cutData.cut (T.subsequence n) left 1)-V.center

def MixedUndampedZeroSecondaryFlowSourceData
    (C : MixedCertificate K S) (sequence : ℕ → Space a) (limit : Space a) : Prop :=
  (∃ (rates : MixedUndampedSlopeData S 0) (V : MixedUndampedInteriorCenter C sequence)
      (U : MixedUndampedPreparedSource C V limit 0 rates) (D : MixedZeroSlopeEndpointData U),
    Tendsto (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, mixedUndampedMiddleArguments (S := S) C U.cut (sequence (V.subsequence n)) ∈
      U.source.room.kernel.domain) ∧ U.WholeMiddle ∧ U.MiddleCallRoom ∧
    ∃ T : MixedZeroSlopeSecondaryCallData D, T.WholeFlow) ∨
  (∃ r : ℝ, 0 < r ∧ Tendsto
    (fun n => (C.layout (sequence n)).2.1/(C.layout (sequence n)).1) atTop (𝓝 r) ∧
    ((∃ j, S.left.rate r j = 0) ∨ ∃ j, S.right.rate r j = 0))

/-- Both original endpoint paths are identified with their actual source
solutions after the joint input selection. The original middle flow,
all three independent rooms and the zero-rate alternative are retained.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_zero_slope_actual_secondary_flows
    (hdamp : S.damped = false) (data : MixedUndampedZeroSecondaryCallSourceData C sequence limit) :
    MixedUndampedZeroSecondaryFlowSourceData C sequence limit := by
  rcases data with ⟨rates,V,U,D,ratio,ha,whole,calls,⟨T⟩⟩ | boundary
  · exact Or.inl ⟨rates,V,U,D,ratio,ha,whole,calls,T,
      fun n left => ⟨T.flow_identity hdamp n left,T.transfer_identity hdamp n left⟩⟩
  · exact Or.inr boundary

end Hilbert16.RawPackets
