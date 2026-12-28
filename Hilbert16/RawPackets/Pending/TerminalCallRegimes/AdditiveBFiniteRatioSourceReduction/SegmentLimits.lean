import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.FieldArguments
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedKernel
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.NormalizedSpec
import Hilbert16.RawPackets.Pending.TerminalCallRegimes.AdditiveBFiniteRatioSourceReduction.SegmentRegime
import Hilbert16.RawPackets.TerminalRegimeGraphDefs
import Hilbert16.TerminalAnnuli.LayerCoordinates
import Hilbert16.TerminalAnnuli.LayerRoom
/-! # Strict ordinary limits of the same normalized segment

Uniform half-box bounds leave strict margins after compact subsequence
selection. Source: 10-terminal.tex:973–1029; 11-counting.tex:734–778.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.Blueprint Hilbert16.TerminalAnnuli
open scoped Topology

variable {S : AdditiveBSpec} {reference : ℝ} {χ : Space S.slow.count}
  {η : Space S.ordinaryDimension} {δ M : ℝ}
  {R : SegmentFieldRoom S reference χ η δ M}

/-- The actual bounded nonclock coordinates, including both full endpoint
profiles and the input state, select a strict ordinary limit on one fixed
kernel. Its divergent clock gives an independent normalized large room. -/
theorem SegmentKernel.subsequence_room (Q : SegmentKernel R)
    (z : ℕ → Space (segmentCount S))
    (hclock : Tendsto (fun n => (layerEquiv _ _ _ (z n)).1) atTop atTop)
    (hparameter : Tendsto (fun n => (layerEquiv _ _ _ (z n)).2.2.2.2) atTop
      (𝓝 (normalCenter S χ η δ M)))
    (hbounded : ∀ᶠ n in atTop,
      ‖(layerEquiv _ _ _ (z n)).2.1‖ ≤ Q.room.amp / 2 ∧
      ‖(layerEquiv _ _ _ (z n)).2.2.1‖ ≤ Q.room.amp / 2 ∧
      |(layerEquiv _ _ _ (z n)).2.2.2.1| ≤ Q.room.inRad / 2) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Nonempty (LargeTerminalCallRoom Q.call (fun n => z (σ n))) := by
  let L := layerEquiv S.left.count S.right.count (parameterCount S)
  let f := fun n => ((L (z n)).2.1, (L (z n)).2.2.1, (L (z n)).2.2.2.1)
  let A := Metric.closedBall (0 : Space S.left.count) (Q.room.amp / 2) ×ˢ
    (Metric.closedBall (0 : Space S.right.count) (Q.room.amp / 2) ×ˢ
      Icc (-Q.room.inRad / 2) (Q.room.inRad / 2))
  have hA : IsCompact A := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hf : ∀ᶠ n in atTop, f n ∈ A := by
    filter_upwards [hbounded] with n hn
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hn.1
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hn.2.1
    · have h := abs_le.mp hn.2.2
      exact ⟨by linarith only [h.1], h.2⟩
  obtain ⟨p, hp, σ, hσ, hconv⟩ := hA.tendsto_subseq' hf.frequently
  have hE : ‖p.1‖ ≤ Q.room.amp / 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hp.1
  have hH : ‖p.2.1‖ ≤ Q.room.amp / 2 := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hp.2.1
  have hv : |p.2.2| ≤ Q.room.inRad / 2 :=
    abs_le.mpr ⟨by linarith only [hp.2.2.1], hp.2.2.2⟩
  refine ⟨σ, hσ, Q.independent_room (fun n => z (σ n)) p.1 p.2.1 p.2.2
    ?_ hconv.fst_nhds hconv.snd_nhds.fst_nhds hconv.snd_nhds.snd_nhds ?_ ?_ ?_ ?_⟩
  · simpa only [Function.comp_apply] using! hclock.comp hσ.tendsto_atTop
  · simpa only [Function.comp_apply] using! hparameter.comp hσ.tendsto_atTop
  · linarith only [hE, Q.room.amp_pos]
  · linarith only [hH, Q.room.amp_pos]
  · linarith only [hv, Q.room.inRad_pos]

end Hilbert16.RawPackets.AdditiveBActionNormalization
