import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ComposedKernelRewriting
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.OriginalRatioSelection
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.BoundedKernelReduction
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.MiddleCoordinates
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentLimits
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.ControlSelection
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRoomRestriction
/-! # The selected original additive ratio supplies the action-ratio reduction -/

noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- Original independent admission makes the inner clock nonzero, so a
finite limit of the actual clock ratio gives the exact finite action-ratio
limit on the same sequence. Source: 10-terminal.tex:517–555;
11-counting.tex:724–750. -/
theorem additiveB_selected_action_ratio_limit {a : ℕ} {K : ScalarKernel a} {S : AdditiveBSpec}
    (C : AdditiveBCertificate K S) (sequence : ℕ → Space a)
    (admitted : ∀ n, sequence n ∈ K.domain) (r : ℝ)
    (hratio : Tendsto (fun n => (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1)
      atTop (𝓝 r)) :
    Tendsto (fun n => ((C.layout (sequence n)).2.1 - (C.layout (sequence n)).1) /
      (C.layout (sequence n)).1) atTop (𝓝 (r - 1)) := by
  have heq (n : ℕ) : ((C.layout (sequence n)).2.1 - (C.layout (sequence n)).1) /
      (C.layout (sequence n)).1 = (C.layout (sequence n)).2.1 / (C.layout (sequence n)).1 - 1 := by
    have hq := (primitive_admitted_clock_bounds (.additiveB S C) (sequence n) (admitted n)).1
    change 0 < (C.layout (sequence n)).1 at hq
    rw [sub_div, div_self hq.ne']
  exact (hratio.sub_const 1).congr' (Eventually.of_forall fun n => (heq n).symm)

end Hilbert16.RawPackets
