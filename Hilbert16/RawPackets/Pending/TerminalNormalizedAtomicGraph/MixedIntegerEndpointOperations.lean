import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveFlags
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.Blueprint.Terminal.Expressions
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerMiddleProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerStripField
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedBoundedWFieldRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedFixedCutOperations
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerActualCall
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerActualMiddleFlow
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerArguments
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerMiddleTransfer
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerOpenDomain
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerProfiles
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerSpec
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedIntegerTrajectory
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedRationalCharges
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.MixedStripOperation
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerField
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.MixedLayout
/-! # Actual endpoint operations retain the same mixed middle source -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- Subsequence selection keeps the SAME source's independent ordinary
ball, clock chamber and positive margins.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
def mixedIntegerCallRoomSubsequence {S : MixedSpec} {v : ℝ}
    {ξ : Space (mixedBoundedWParameterCount S)} {R : MixedBoundedWFieldRoom S v ξ}
    {N : MixedChargeNormalization S} (Q : MixedIntegerSource R N)
    (y : ℕ → LayerPoint (R.integerSpec N)) (room : LargeTerminalCallRoom Q.call y)
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) : LargeTerminalCallRoom Q.call (y ∘ σ) where
  ordinaryLimit := room.ordinaryLimit
  radius := room.radius
  radius_positive := room.radius_positive
  ordinary_converges := room.ordinary_converges.comp hσ
  constraintCount := room.constraintCount
  coefficient := room.coefficient
  lower := room.lower
  admitted := room.admitted
  margin := fun i => by
    obtain ⟨ε,hε,hmargin⟩ := room.margin i
    exact ⟨ε,hε,hσ.eventually hmargin⟩
  regime := (show Tendsto (fun n => Q.call.primitive.model.clock 0 (Q.call.arguments (y n)))
    atTop atTop from room.regime).comp hσ

variable {a : ℕ} {K : ScalarKernel a} {S : MixedSpec} {C : MixedCertificate K S}
  {N : MixedChargeNormalization S} {sequence : ℕ → Space a}
  {ξ : Space (mixedBoundedWParameterCount S)}

def MixedIntegerActualCall.EndpointOperations (V : MixedIntegerActualCall C N sequence ξ) : Prop :=
  ∃ (σ : ℕ → ℕ), StrictMono σ ∧
    ∃ op : Bool → BoundedAnalyticOperation (1+(1+(S.left.count+(S.right.count+(1+S.ordinaryDimension))))),
      (∀ left : Bool,
        (mixedEquiv S.left.count S.right.count S.ordinaryDimension (op left).center).1 = V.cut*(N.scale : ℝ) ∧
        (mixedEquiv S.left.count S.right.count S.ordinaryDimension (op left).center).2.1 = 0 ∧
        Tendsto (fun n => mixedStripOrdinaryArguments C N V.cut left (sequence (σ n)))
          atTop (𝓝 (op left).center) ∧
        (∀ x ∈ K.domain, V.cut ≤ N.clock (C.layout x).1 →
          mixedStripOrdinaryArguments C N V.cut left x ∈ ball (op left).center (op left).radius →
          (op left).value (mixedStripOrdinaryArguments C N V.cut left x) =
            K.solution x (layerStripTime V.cut left (N.clock (C.layout x).1)⁻¹ 1)) ∧
        Tendsto (fun n => K.solution (sequence (σ n))
          (layerStripTime V.cut left (N.clock (C.layout (sequence (σ n))).1)⁻¹ 1))
          atTop (𝓝 ((op left).value (op left).center))) ∧
      Nonempty (LargeTerminalCallRoom V.source.call
        (fun n => mixedIntegerArguments C V.fieldRoom N V.cut (sequence (σ n)))) ∧
      ∀ᶠ n in atTop, sequence (σ n) ∈ mixedIntegerCommonDomain C V.fieldRoom N V.source V.cut ∧
        ∀ left : Bool, mixedStripOrdinaryArguments C N V.cut left (sequence (σ n)) ∈
          ball (op left).center (op left).radius

/-- Original working-state room constructs both endpoint operations
AFTER the middle source and cut. Their selected sequence retains the
SAME source's independent chamber and open middle identity domain.
Source: 10-terminal.tex:890–945,973–1029; 11-counting.tex:724–778,838–871. -/
theorem mixed_integer_actual_endpoint_operations (V : MixedIntegerActualCall C N sequence ξ)
    (working : (PrimitiveCertificate.mixed S C).WorkingRoom)
    (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (W : ℝ) (finite : Tendsto (fun n => (C.layout (sequence n)).2.1) atTop (𝓝 W))
    (whole : V.WholeMiddle) : V.EndpointOperations := by
  obtain ⟨σ,hσ,op,hop⟩ := mixed_fixed_cut_endpoint_operations C N working V.cut V.cut_positive
    sequence admitted large W finite
  refine ⟨σ,hσ,op,hop,?_,?_⟩
  · exact V.independent_room.map fun room => mixedIntegerCallRoomSubsequence V.source
      (fun n => mixedIntegerArguments C V.fieldRoom N V.cut (sequence n)) room σ hσ.tendsto_atTop
  · have hballs : ∀ᶠ n in atTop, ∀ left : Bool,
        mixedStripOrdinaryArguments C N V.cut left (sequence (σ n)) ∈ ball (op left).center (op left).radius :=
      eventually_all.mpr fun left => (hop left).2.2.1.eventually (ball_mem_nhds _ (op left).radius_positive)
    filter_upwards [hσ.tendsto_atTop.eventually whole.2.2.1,hballs] with n hn hop
    exact ⟨hn,hop⟩

end Hilbert16.RawPackets
