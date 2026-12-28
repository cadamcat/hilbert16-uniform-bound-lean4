import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Ring
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.OneRateLayers.PassageSetup
/-! # Polynomial clock bounds imply any fixed logarithmic sector -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedSepExpansion

open Set Filter Hilbert16.OneRateLayers

theorem exists_polynomial_clock_sector (threshold κ : ℝ) (hκ : 0 < κ) (σ : ℕ) :
    ∃ L₀ : ℝ, ∀ L : ℂ, L₀ ≤ L.re → ‖L‖ ≤ L.re ^ σ → L ∈ clockSector threshold κ := by
  have hev : ∀ᶠ t : ℝ in atTop, κ * (σ : ℝ) * Real.log t < t := by
    filter_upwards [(Real.isLittleO_log_id_atTop.const_mul_left (κ * (σ : ℝ))).bound
      (show (0 : ℝ) < 1 / 2 by norm_num), eventually_gt_atTop (0 : ℝ)] with t ht hpos
    have hb : κ * (σ : ℝ) * Real.log t ≤ 1 / 2 * t := by
      exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, id_eq, abs_of_pos hpos] using ht)
    linarith
  obtain ⟨B, hB⟩ := eventually_atTop.mp hev
  refine ⟨max (max (threshold + 1) 1) B, ?_⟩
  intro L hL hσ
  have hB' : B ≤ L.re := (le_max_right _ _).trans hL
  have hT : threshold + 1 ≤ L.re := ((le_max_left _ _).trans (le_max_left _ _)).trans hL
  have h1 : 1 ≤ L.re := ((le_max_right _ _).trans (le_max_left _ _)).trans hL
  have hnormpos : 0 < ‖L‖ := lt_of_lt_of_le (by linarith : 0 < L.re) (Complex.re_le_norm L)
  refine ⟨by linarith, ?_⟩
  calc
    κ * Real.log ‖L‖ ≤ κ * Real.log (L.re ^ σ) :=
      mul_le_mul_of_nonneg_left (Real.log_le_log hnormpos hσ) hκ.le
    _ = κ * (σ : ℝ) * Real.log L.re := by rw [Real.log_pow]; ring
    _ < L.re := hB L.re hB'

theorem exists_polynomial_comparable_domain (c₀ threshold κ δ : ℝ)
    (hκ : 0 < κ) (hδ : 0 < δ) (σ : ℕ) :
    ∃ L₀ δ₁ : ℝ, 0 < δ₁ ∧ ∀ p : ℂ × ℂ,
      L₀ ≤ p.1.re → ‖p.1‖ ≤ p.1.re ^ σ →
      ‖p.2 - (c₀ : ℂ) * p.1‖ ≤ δ₁ * ‖p.1‖ →
      |(p.2 - (c₀ : ℂ) * p.1).re| ≤ δ₁ * p.1.re →
      p ∈ mixedComparableDomain c₀ threshold κ δ := by
  obtain ⟨B, hB⟩ := exists_polynomial_clock_sector threshold κ hκ σ
  refine ⟨max B 1, δ / 2, by positivity, ?_⟩
  intro p hL hσ hH hHre
  have h1 : 1 ≤ p.1.re := (le_max_right _ _).trans hL
  have hpos : 0 < p.1.re := by linarith
  have hn : 0 < ‖p.1‖ := lt_of_lt_of_le hpos (Complex.re_le_norm _)
  have hne : p.1 ≠ 0 := norm_pos_iff.mp hn
  refine ⟨hB _ ((le_max_left _ _).trans hL) hσ, ?_, ?_⟩
  · have heq : (p.2 - (c₀ : ℂ) * p.1) / p.1 = p.2 / p.1 - (c₀ : ℂ) := by
      field_simp
    rw [← heq, norm_div, div_lt_iff₀ hn]
    nlinarith [mul_pos hδ hn]
  · nlinarith [mul_pos hδ hpos]

end Hilbert16.MixedLayers.MixedSepExpansion
