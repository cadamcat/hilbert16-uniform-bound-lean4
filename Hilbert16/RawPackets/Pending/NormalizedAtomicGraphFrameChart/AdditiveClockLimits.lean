import Hilbert16.RawPackets.Pending.NormalizedAtomicGraphFrameChart.CallArgumentAnalysis
/-! # The outer clock of an actual additive regime -/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets
open Set Filter Hilbert16.Blueprint Hilbert16.FlagSequences
open scoped Topology

/-- A large clock ratio and an inner clock either diverging or converging
above one force the actual outer clock to diverge.
Source: 10-terminal.tex:846–858; 11-counting.tex:838–862. -/
theorem additive_outer_clock_diverges (c₀ c₁ : ℕ → ℝ)
    (hratio : Tendsto (fun q => c₁ q / c₀ q) atTop atTop)
    (hinner : Tendsto c₀ atTop atTop ∨
      ∃ v : ℝ, 1 < v ∧ Tendsto c₀ atTop (𝓝 v)) :
    Tendsto c₁ atTop atTop := by
  have hge : ∀ᶠ q in atTop, 1 ≤ c₀ q := by
    rcases hinner with hdiv | ⟨v, hv, hlim⟩
    · exact hdiv.eventually_ge_atTop 1
    · exact (hlim.eventually (lt_mem_nhds hv)).mono (fun _ h => h.le)
  apply tendsto_atTop_mono' atTop ?_ hratio
  filter_upwards [hge, hratio.eventually_ge_atTop 0] with q hq hnonneg
  calc c₁ q / c₀ q = c₁ q / c₀ q * 1 := (mul_one _).symm
    _ ≤ c₁ q / c₀ q * c₀ q := mul_le_mul_of_nonneg_left hq hnonneg
    _ = c₁ q := div_mul_cancel₀ _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hq))

end Hilbert16.RawPackets
