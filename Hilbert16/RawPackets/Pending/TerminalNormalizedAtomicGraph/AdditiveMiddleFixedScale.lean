import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.Blueprint.Systems
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleLimits
import Hilbert16.RawPackets.Pending.TerminalNormalizedAtomicGraph.AdditiveMiddleProfiles
/-! # One multiplicative scale after the actual additive source room -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint
open scoped Topology

/-- One fixed scale raises the inner clock past the already chosen
source threshold and contracts both the logarithmic coefficient and all
signed-power amplitudes. It is independent of the sequence index and of
any old derivative request. Source: 10-terminal.tex:316–330,973–1029;
11-counting.tex:724–778. -/
theorem additiveMiddle_fixed_scale (L : SlowProfileList) (χ : Space L.count)
    (threshold sourceThreshold bound amplitude : ℝ) (hthreshold : 0 < threshold)
    (hamplitude : 0 < amplitude) :
    ∃ A : ℝ, 1 < A ∧ sourceThreshold < A * threshold ∧
      bound / A < amplitude / 2 ∧ ‖additiveMiddleSlowLimit L A χ‖ < amplitude / 2 := by
  have hclock : Tendsto (fun A : ℝ => A * threshold) atTop atTop :=
    tendsto_id.atTop_mul_const hthreshold
  have hsmall : Tendsto (fun A : ℝ => bound / A) atTop (𝓝 (0 : ℝ)) := by
    simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := bound)).mul tendsto_inv_atTop_zero
  have hprofile : Tendsto (fun A => ‖additiveMiddleSlowLimit L A χ‖) atTop (𝓝 (0 : ℝ)) := by
    simpa only [norm_zero] using (additiveMiddleSlowLimit_tendsto_zero L χ).norm
  have hall : ∀ᶠ A : ℝ in atTop, 1 < A ∧ sourceThreshold < A * threshold ∧
      bound / A < amplitude / 2 ∧ ‖additiveMiddleSlowLimit L A χ‖ < amplitude / 2 := by
    filter_upwards [eventually_gt_atTop 1, hclock.eventually_gt_atTop sourceThreshold,
      hsmall.eventually (Iio_mem_nhds (half_pos hamplitude)),
      hprofile.eventually (Iio_mem_nhds (half_pos hamplitude))] with A hA hq hδ hχ
    exact ⟨hA, hq, hδ, hχ⟩
  exact hall.exists

end Hilbert16.RawPackets
