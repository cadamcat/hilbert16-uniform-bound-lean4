import Hilbert16.Blueprint.Controls
import Hilbert16.Blueprint.Kernels
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedAdmission
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCallRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCoordinates
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedCutMargin
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedRoom
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSource
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.LayerRectifiedSpec
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerKernel
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Actual original layer arguments enter an independent source chamber -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Metric Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

/-- Compact selection of the two inner amplitudes preserves the fixed
source and cut. Their quantitative margin places both limiting vectors
strictly inside that same source's independent admitted chamber.
Source: 10-terminal.tex:973–1029; 11-counting.tex:724–778,838–871. -/
theorem layer_rectified_large_call {a : ℕ} {K : ScalarKernel a} {S : LayerSpec}
    (C : LayerCertificate K S) {η : Space S.ordinaryDimension}
    {W : Set (ComplexSpace (S.ordinaryDimension + 3))}
    {V : ComplexSpace (S.ordinaryDimension + 3) → ℂ}
    (R : LayerRectifiedFieldRoom S η W V) (Q : LayerRectifiedSource R)
    (v A : ℝ) (hA : 0 < A) (hmargin : C.amplitude * Real.exp (-A) < Q.room.amp)
    (sequence : ℕ → Space a) (admitted : ∀ n, sequence n ∈ K.domain)
    (large : Tendsto (fun n => (C.layout (sequence n)).1) atTop atTop)
    (hparam : Tendsto (fun n => layerRectifiedParameter (C.layout (sequence n)).2.2.2.2
      (A / (C.layout (sequence n)).1)) atTop (𝓝 (layerRectifiedParameter η 0)))
    (w : ℝ) (hw : |w| < Q.room.inRad)
    (hinput : Tendsto (fun n => K.solution (sequence n) (A / (C.layout (sequence n)).1) -
      S.base.stateCenter - v) atTop (𝓝 w)) :
    ∃ (σ : ℕ → ℕ), StrictMono σ ∧
      Nonempty (LargeTerminalCallRoom Q.call
        (fun n => layerRectifiedArguments C R v A (sequence (σ n)))) := by
  let b := C.amplitude * Real.exp (-A)
  let P : Set (Space S.left.count × Space S.right.count) := closedBall 0 b ×ˢ closedBall 0 b
  let p := fun n => (layerProfiles S.left A 1 (C.layout (sequence n)).2.1,
    layerProfiles S.right A 1 (C.layout (sequence n)).2.2.1)
  have inside (n : ℕ) : p n ∈ P := by
    have hb := layer_rectified_profiles_bound C A hA.le (sequence n) (admitted n)
    simpa only [p, P, mem_prod, mem_closedBall, dist_zero_right] using hb
  obtain ⟨limit, hlimit, σ, hσ, hconverges⟩ :=
    (isCompact_closedBall (0 : Space S.left.count) b |>.prod
      (isCompact_closedBall (0 : Space S.right.count) b)).tendsto_subseq inside
  have he : ‖limit.1‖ < Q.room.amp :=
    (show ‖limit.1‖ ≤ b by simpa only [P, mem_prod, mem_closedBall, dist_zero_right] using hlimit.1).trans_lt hmargin
  have hh : ‖limit.2‖ < Q.room.amp :=
    (show ‖limit.2‖ ≤ b by simpa only [P, mem_prod, mem_closedBall, dist_zero_right] using hlimit.2).trans_lt hmargin
  have hlayout (x : Space a) : (Q.room.certificate Q.positive).layout (layerRectifiedArguments C R v A x) =
      ((C.layout x).1 - 2 * A, layerProfiles S.left A 1 (C.layout x).2.1,
        layerProfiles S.right A 1 (C.layout x).2.2.1,
        K.solution x (A / (C.layout x).1) - S.base.stateCenter - v,
        layerRectifiedParameter (C.layout x).2.2.2.2 (A / (C.layout x).1)) :=
    (layerEquiv S.left.count S.right.count (S.ordinaryDimension + 1)).apply_symm_apply _
  have hclock : Tendsto
      (fun n => ((Q.room.certificate Q.positive).layout
        (layerRectifiedArguments C R v A (sequence (σ n)))).1) atTop atTop := by
    simp_rw [hlayout]
    simpa only [sub_eq_add_neg, Function.comp_def] using!
      tendsto_atTop_add_const_right atTop (-(2 * A)) (large.comp hσ.tendsto_atTop)
  refine ⟨σ, hσ, layer_rectified_independent_room Q
    (fun n => layerRectifiedArguments C R v A (sequence (σ n))) limit.1 limit.2 w
    hclock ?_ ?_ ?_ ?_ he hh ?_⟩
  · simpa only [hlayout, p, Function.comp_def] using! continuous_fst.tendsto limit |>.comp hconverges
  · simpa only [hlayout, p, Function.comp_def] using! continuous_snd.tendsto limit |>.comp hconverges
  · simpa only [hlayout, Function.comp_def] using! hinput.comp hσ.tendsto_atTop
  · change Tendsto (fun n => ((Q.room.certificate Q.positive).layout
      (layerRectifiedArguments C R v A (sequence (σ n)))).2.2.2.2) atTop
      (𝓝 (layerRectifiedParameter η 0))
    simpa only [hlayout, Function.comp_def] using! hparam.comp hσ.tendsto_atTop
  · change |w - 0| < Q.room.inRad
    simpa only [sub_zero] using hw

end Hilbert16.RawPackets
