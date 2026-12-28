import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Hilbert16.MixedLayers.ComparableDomain
import Hilbert16.OneRateLayers.PassageSetup
/-! # Polynomial clock bounds and fixed comparable sectors -/

noncomputable section

namespace Hilbert16.MixedLayers.MixedChargeExpansion

open Set Filter Hilbert16.OneRateLayers

theorem polynomial_clock_sector (threshold slope : ℝ) (hslope : 0 < slope) (σ : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ L : ℂ, R ≤ L.re → ‖L‖ ≤ L.re ^ σ →
      L ∈ clockSector threshold slope := by
  let u : ℝ := slope * (σ : ℝ)
  have hu : 0 ≤ u := by dsimp [u]; positivity
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.def (by positivity : 0 < 1 / (u + 1)))
  refine ⟨max 2 (max (threshold + 1) R), by positivity, fun L hL hpoly => ?_⟩
  have hre2 : 2 ≤ L.re := (le_max_left _ _).trans hL
  have hre : 0 < L.re := by linarith
  have hnorm : 0 < ‖L‖ := hre.trans_le (Complex.re_le_norm L)
  have hb := hR L.re ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  have hlog : Real.log ‖L‖ ≤ (σ : ℝ) * Real.log L.re := by
    have h := Real.log_le_log hnorm hpoly
    simpa only [Real.log_pow] using h
  have hlogpos : 0 < Real.log L.re := Real.log_pos (by linarith)
  have hble : (u + 1) * Real.log L.re ≤ L.re := by
    have h : Real.log L.re ≤ 1 / (u + 1) * L.re := by
      simpa only [Real.norm_eq_abs, abs_of_pos hre, abs_of_pos hlogpos, id_eq] using hb
    have hh := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ u + 1)
    have he : (u + 1) * (1 / (u + 1) * L.re) = L.re := by field_simp
    rwa [he] at hh
  refine ⟨?_, ?_⟩
  · have h := (le_max_left (threshold + 1) R).trans ((le_max_right _ _).trans hL)
    linarith
  · have h := mul_le_mul_of_nonneg_left hlog hslope.le
    dsimp [u] at hble
    nlinarith

theorem polynomial_cone_in_domain (c₀ threshold slope d : ℝ)
    (hslope : 0 < slope) (hd : 0 < d) (σ : ℕ) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ L W : ℂ, R ≤ L.re →
      ‖L‖ ≤ L.re ^ σ → ‖W - (c₀ : ℂ) * L‖ ≤ δ * L.re →
        (L, W) ∈ mixedComparableDomain c₀ threshold slope d := by
  obtain ⟨R, hR, hsector⟩ := polynomial_clock_sector threshold slope hslope σ
  refine ⟨R, d / 2, hR, by positivity, fun L W hL hpoly hH => ?_⟩
  have hre : 0 < L.re := hR.trans_le hL
  have hn : 0 < ‖L‖ := hre.trans_le (Complex.re_le_norm L)
  have hLne : L ≠ 0 := norm_pos_iff.mp hn
  refine ⟨hsector L hL hpoly, ?_, ?_⟩
  · have he : W / L - (c₀ : ℂ) = (W - (c₀ : ℂ) * L) / L := by field_simp
    rw [he, norm_div, div_lt_iff₀ hn]
    have hnorm := mul_le_mul_of_nonneg_left (Complex.re_le_norm L) (by positivity : 0 ≤ d / 2)
    nlinarith
  · exact (Complex.abs_re_le_norm _).trans_lt (hH.trans_lt (by nlinarith))

end Hilbert16.MixedLayers.MixedChargeExpansion
