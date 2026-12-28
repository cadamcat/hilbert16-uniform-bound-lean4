import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartImbalance
import Hilbert16.Blueprint.Elimination.MixedFastCharts.MixedChartPoleFree
import Hilbert16.Blueprint.Elimination.MixedTrees.MixedFastIndex
import Hilbert16.Blueprint.PrimitiveModels
import Hilbert16.MixedLayers.Weighted.FastPresentationValues
import Hilbert16.MixedLayers.Weighted.Pending.FastPoleFreeDisc
import Hilbert16.MixedLayers.Weighted.PoleDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers

/-- The pole-free detuning disk persists under small motion: if the disk of twice the damping argument `D₀` is pole-free at
the ratio `c₀`, which is `δ`-separated, then at any ratio `c` and damping argument `D` within `η` of them, with
`4 M η < δ`, the disk of radius `‖D‖` is pole-free. Source: `08-mixed.tex:646–651,1024–1032`. -/
theorem fastPoleFree_disc_of_near (S : MixedSpec) (ν : ℝ) (c₀ c D₀ D : ℂ) (δ η : ℝ)
    (hsep : (fastPoleLattices S ν).Separated c₀ δ)
    (h₀ : ∀ z : ℂ, ‖z‖ ≤ 2 * ‖D₀‖ → mixedChartPoleFree S (fastFiberOrder ν) c₀ z)
    (hc : ‖c - c₀‖ ≤ η) (hD : ‖D - D₀‖ ≤ η) (hη : 4 * (fastFiberOrder ν : ℝ) * η < δ) :
    ∀ z : ℂ, ‖z‖ ≤ ‖D‖ → mixedChartPoleFree S (fastFiberOrder ν) c z := by
  intro z hz
  intro μ l hl hlM heq
  let z' : ℂ := z - (c - c₀)
  have hshift : c₀ - z' = c - z := by
    dsimp [z']
    ring
  have hDnorm : ‖D‖ ≤ ‖D₀‖ + η := by
    have h := norm_sub_norm_le D D₀
    linarith
  have hz'le : ‖z'‖ ≤ ‖D₀‖ + 2 * η := by
    calc
      ‖z'‖ = ‖z - (c - c₀)‖ := rfl
      _ ≤ ‖z‖ + ‖c - c₀‖ := norm_sub_le _ _
      _ ≤ ‖D‖ + η := add_le_add hz hc
      _ ≤ ‖D₀‖ + η + η := by nlinarith [hDnorm]
      _ = ‖D₀‖ + 2 * η := by ring
  have heq0 : (mixedChartImbalance S μ : ℂ) + (l : ℂ) * (c₀ - z') = 0 := by
    rw [hshift]
    exact heq
  by_cases hlarge : 2 * η ≤ ‖D₀‖
  · have hz'0 : ‖z'‖ ≤ 2 * ‖D₀‖ := by linarith
    have hpole := h₀ z' hz'0
    exact hpole μ l hl hlM heq0
  · have hz'4 : ‖z'‖ < 4 * η := by
      have hlarge' : ‖D₀‖ < 2 * η := lt_of_not_ge hlarge
      linarith
    have hM : (0 : ℝ) ≤ (fastFiberOrder ν : ℝ) := Nat.cast_nonneg _
    have hsmall : (fastFiberOrder ν : ℝ) * ‖z'‖ < δ := by
      calc
        (fastFiberOrder ν : ℝ) * ‖z'‖ ≤ (fastFiberOrder ν : ℝ) * (4 * η) :=
          mul_le_mul_of_nonneg_left hz'4.le hM
        _ = 4 * (fastFiberOrder ν : ℝ) * η := by ring
        _ < δ := hη
    have hpole := fastPoleFree_of_separated_small S ν c₀ δ hsep z' hsmall
    exact hpole μ l hl hlM heq0

end Hilbert16.MixedLayers
