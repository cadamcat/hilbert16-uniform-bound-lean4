import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.CallArgumentAnalysis
/-! # Divergence of the actual unbalanced mixed auxiliary ratio -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- For two positive divergent clocks, an unbalanced ratio gives the
positive divergent auxiliary retained by the mixed construction.
Source: 11-counting.tex:742–747; 08-mixed.tex:209–343. -/
theorem positive_clock_auxiliary_diverges (c₀ c₁ : ℕ → ℝ)
    (h₀ : Tendsto c₀ atTop atTop) (h₁ : Tendsto c₁ atTop atTop)
    (hunbalanced : Tendsto (fun q => c₁ q / c₀ q) atTop (𝓝 0) ∨
      Tendsto (fun q => c₁ q / c₀ q) atTop atTop) :
    Tendsto (fun q => max (c₀ q) (c₁ q) / min (c₀ q) (c₁ q)) atTop atTop := by
  rcases hunbalanced with hzero | hinfinity
  · have hpositive : ∀ᶠ q in atTop, 0 < c₁ q / c₀ q := by
      filter_upwards [h₀.eventually_gt_atTop 0, h₁.eventually_gt_atTop 0] with q hq₀ hq₁
      exact div_pos hq₁ hq₀
    have hright : Tendsto (fun q => c₁ q / c₀ q) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hzero, hpositive⟩
    apply hright.inv_tendsto_nhdsGT_zero.congr'
    filter_upwards [h₀.eventually_gt_atTop 0,
      hzero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with q hq₀ hq
    have horder : c₁ q ≤ c₀ q := ((div_lt_one hq₀).mp hq).le
    simp only [Pi.inv_apply, inv_div, max_eq_left horder, min_eq_right horder]
  · apply hinfinity.congr'
    filter_upwards [h₀.eventually_gt_atTop 0, hinfinity.eventually_ge_atTop 1] with q hq₀ hq
    have horder : c₀ q ≤ c₁ q := by simpa only [one_mul] using (le_div_iff₀ hq₀).mp hq
    simp only [max_eq_right horder, min_eq_left horder]

end Hilbert16.RawPackets
