import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.CosGapShift
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.RatioHalfPlaneShift
import Hilbert16.MixedLayers.Weighted.Pending.FastTransitionShifted.RatioImaginary
/-!
# Clock facts near a fringe clock pair of the small slope
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. (1) `neg_half_lt_re_div_of_near hL hW hL₀ hW₀ h1`. (2) `‖W/L‖ = ‖W‖/‖L‖ ≤ (‖W₀‖ + 1)/(‖L₀‖ - 1)
≤ 2 ‖W₀‖/‖L₀‖` (`norm_le_insert'`, `‖L₀‖ ≥ 16`, `div_le_div_iff₀`). (3,4) `|Re (L - L₀)| ≤ 1` (`Complex.abs_re_le_norm`).
(5) `cosGap_of_near` with the roles of the clocks exchanged (`L₀ := W₀`, `W₀ := L₀`, `K := Kg`, `η := 1`): its gap
hypothesis is `16 Kg ‖W₀‖ Re L₀ ≤ ‖L₀‖ Re W₀`, implied by `hgap` (`Kg ≤ 4 Kg`). (6) `abs_im_div_ge_of_cosGap` with the
roles exchanged (`0 < Re W`, `0 ≤ Re L`, `4 ‖W‖ Re L ≤ ‖L‖ Re W` from `cosGap_of_near` with `K := 4 Kg ≥ 4`) gives
`‖L/W‖ Re W / (2‖W‖) ≤ |Im (L/W)|`; with `W/L = (L/W)⁻¹`, `Im (z⁻¹) = -Im z / ‖z‖^2` (`Complex.inv_im`,
`Complex.normSq_eq_norm_sq`) and `‖W/L‖ = 1/‖L/W‖`, divide by `‖L/W‖^2`. (7) From (6), `|Im (W/L)| ≥ Re W/(2‖L‖) ≥
3/(2‖L‖)`, so `4/|Im (W/L)| ≤ 3 ‖L‖ ≤ 3 (‖L₀‖ + 1) ≤ 6 ‖L₀‖`; `Real.log (6 ‖L₀‖) ≤ 2 + Real.log ‖L₀‖`
(`Real.log 6 ≤ 2`), `‖L₀‖ = ‖L₀/W₀‖ ‖W₀‖ ≤ (2 + ‖L₀/W₀‖)(2 + ‖W₀‖)`, so `Real.log ‖L₀‖ ≤ Re L₀ / Kl` by `hlog`, and
`Re L₀ ≤ Re L + 1`. -/
/-- Near a clock pair `(L₀, W₀)` with large clocks, the half-plane product, the cosine gap `16 · 4 Kg ‖W₀‖ Re L₀ ≤
‖L₀‖ Re W₀` and the logarithmic size bound, every clock pair within `1` has the ratio `h = W/L` in the half-plane
`Re h > -‖h‖/2`, `‖h‖ ≤ 2 ‖W₀‖/‖L₀‖`, real parts at least `3`, the cosine gap `Kg ‖W‖ Re L ≤ ‖L‖ Re W`, the imaginary
part `|Im h| ≥ ‖h‖ Re W/(2‖W‖)` and the logarithmic loss `log (4/|Im h|) ≤ 3 + (Re L + 1)/Kl`. -/
theorem small_clock_facts_of_near {L₀ W₀ L W : ℂ} {Kg Kl : ℝ} (hKg : 1 ≤ Kg) (hKl : 1 ≤ Kl)
    (hL : ‖L - L₀‖ ≤ 1) (hW : ‖W - W₀‖ ≤ 1) (hL₀ : 16 ≤ ‖L₀‖) (hW₀ : 16 ≤ ‖W₀‖)
    (hLre : 4 ≤ L₀.re) (hWre : 4 ≤ W₀.re)
    (h1 : -(‖W₀‖ * ‖L₀‖ / 4) ≤ (W₀ * (starRingEnd ℂ) L₀).re)
    (hgap : 16 * (4 * Kg) * ‖W₀‖ * L₀.re ≤ ‖L₀‖ * W₀.re)
    (hlog : Kl * (Real.log (2 + ‖L₀ / W₀‖) + Real.log (2 + ‖W₀‖)) ≤ L₀.re) :
    -‖W / L‖ / 2 < (W / L).re ∧ ‖W / L‖ ≤ 2 * ‖W₀‖ / ‖L₀‖ ∧ 3 ≤ L.re ∧ 3 ≤ W.re ∧
      Kg * ‖W‖ * L.re ≤ ‖L‖ * W.re ∧ ‖W / L‖ * W.re / (2 * ‖W‖) ≤ |(W / L).im| ∧
      Real.log (4 / |(W / L).im|) ≤ 3 + (L.re + 1) / Kl := by
  -- real parts of the two shifts
  have hLr := abs_le.mp (le_trans (Complex.abs_re_le_norm (L - L₀)) hL)
  have hWr := abs_le.mp (le_trans (Complex.abs_re_le_norm (W - W₀)) hW)
  rw [Complex.sub_re] at hLr hWr
  obtain ⟨hLr1, hLr2⟩ := hLr
  obtain ⟨hWr1, hWr2⟩ := hWr
  -- norms of the shifts
  have hLu : ‖L‖ ≤ ‖L₀‖ + 1 := by linarith [norm_sub_norm_le L L₀]
  have hLl : ‖L₀‖ - 1 ≤ ‖L‖ := by
    have h := norm_sub_norm_le L₀ L
    rw [norm_sub_rev L₀ L] at h
    linarith
  have hWu : ‖W‖ ≤ ‖W₀‖ + 1 := by linarith [norm_sub_norm_le W W₀]
  have hWl : ‖W₀‖ - 1 ≤ ‖W‖ := by
    have h := norm_sub_norm_le W₀ W
    rw [norm_sub_rev W₀ W] at h
    linarith
  have hLpos : 0 < ‖L‖ := by linarith
  have hWpos : 0 < ‖W‖ := by linarith
  have hL₀pos : 0 < ‖L₀‖ := by linarith
  have hW₀pos : 0 < ‖W₀‖ := by linarith
  have hLne0 : ‖L‖ ≠ 0 := hLpos.ne'
  have hWne0 : ‖W‖ ≠ 0 := hWpos.ne'
  have hW₀ne0 : ‖W₀‖ ≠ 0 := hW₀pos.ne'
  have hLre0 : 0 ≤ L.re := by linarith
  -- (1) half-plane property of the ratio
  have hhalf : -‖W / L‖ / 2 < (W / L).re := neg_half_lt_re_div_of_near hL hW hL₀ hW₀ h1
  -- (2) modulus of the ratio
  have hnorm : ‖W / L‖ = ‖W‖ / ‖L‖ := norm_div W L
  have hratio : ‖W / L‖ ≤ 2 * ‖W₀‖ / ‖L₀‖ := by
    rw [hnorm, div_le_div_iff₀ hLpos hL₀pos]
    linarith [mul_le_mul_of_nonneg_right hWu hL₀pos.le,
      mul_le_mul_of_nonneg_left hLl (by linarith : (0:ℝ) ≤ 2 * ‖W₀‖),
      mul_nonneg (sub_nonneg.2 hW₀) (sub_nonneg.2 hL₀)]
  -- (3, 4) real parts
  have hLre3 : 3 ≤ L.re := by linarith
  have hWre3 : 3 ≤ W.re := by linarith
  -- (5) cosine gap, with the clocks exchanged and K = Kg, η = 1
  have hKg0 : 0 ≤ Kg := by linarith
  have hKW : 0 ≤ Kg * ‖W₀‖ * L₀.re := mul_nonneg (mul_nonneg hKg0 (norm_nonneg _)) (by linarith)
  have hgap1 : 16 * Kg * ‖W₀‖ * L₀.re ≤ 1 * ‖L₀‖ * W₀.re := by linarith [hgap, hKW]
  have hcg1 : Kg * ‖W‖ * L.re ≤ 1 * ‖L‖ * W.re :=
    cosGap_of_near (K := Kg) (η := 1) hKg0 (by norm_num) hW hL (by linarith) (by linarith) hgap1
  have hcg1' : Kg * ‖W‖ * L.re ≤ ‖L‖ * W.re := by linarith [hcg1]
  -- (6 preparation) cosine gap with K = 4 Kg, giving 4 ‖W‖ Re L ≤ ‖L‖ Re W
  have hcg4 : 4 * Kg * ‖W‖ * L.re ≤ 1 * ‖L‖ * W.re :=
    cosGap_of_near (K := 4 * Kg) (η := 1) (by linarith) (by norm_num) hW hL (by linarith)
      (by linarith) (by linarith)
  have hgap4 : 4 * ‖W‖ * L.re ≤ ‖L‖ * W.re := by
    linarith [hcg4, mul_nonneg (mul_nonneg (sub_nonneg.2 hKg) (norm_nonneg W)) hLre0]
  -- (6) imaginary part of the reciprocal ratio L / W
  have hIm := abs_im_div_ge_of_cosGap (L := W) (W := L) (by linarith) (by linarith) hgap4
  -- W / L is the inverse of L / W
  have hr : 0 < ‖L / W‖ := by rw [norm_div]; exact div_pos hLpos hWpos
  have hr0 : ‖L / W‖ ≠ 0 := hr.ne'
  have hinv : W / L = (L / W)⁻¹ := (inv_div L W).symm
  have hzim : (W / L).im = -(L / W).im / ‖L / W‖ ^ 2 := by
    rw [hinv, Complex.inv_im, Complex.normSq_eq_norm_sq]
  have habs : |(W / L).im| = |(L / W).im| / ‖L / W‖ ^ 2 := by
    rw [hzim, abs_div, abs_neg, abs_of_pos (pow_pos hr 2)]
  have hnorminv : ‖W / L‖ = 1 / ‖L / W‖ := by
    rw [norm_div W L, norm_div L W, one_div_div]
  have hIm6 : ‖W / L‖ * W.re / (2 * ‖W‖) ≤ |(W / L).im| := by
    rw [habs, hnorminv]
    have key : 1 / ‖L / W‖ * W.re / (2 * ‖W‖) = ‖L / W‖ * W.re / (2 * ‖W‖) / ‖L / W‖ ^ 2 := by
      field_simp
    rw [key]
    exact div_le_div_of_nonneg_right hIm (sq_nonneg _)
  -- (7) the imaginary part of W / L is at least Re W / (2 ‖L‖)
  have hA : ‖W / L‖ * W.re / (2 * ‖W‖) = W.re / (2 * ‖L‖) := by
    rw [hnorm]
    field_simp
  have hImL : W.re / (2 * ‖L‖) ≤ |(W / L).im| := by rw [← hA]; exact hIm6
  have hpos : 0 < |(W / L).im| :=
    lt_of_lt_of_le (div_pos (by linarith) (by linarith)) hImL
  have hWL : W.re ≤ |(W / L).im| * (2 * ‖L‖) := (div_le_iff₀ (by linarith)).mp hImL
  have hLim : 4 / |(W / L).im| ≤ 3 * ‖L‖ := by
    rw [div_le_iff₀ hpos]
    linarith
  have hLim6 : 4 / |(W / L).im| ≤ 6 * ‖L₀‖ := by linarith
  -- logarithms
  have hlog6 : Real.log (6 * ‖L₀‖) = Real.log 6 + Real.log ‖L₀‖ :=
    Real.log_mul (by norm_num) hL₀pos.ne'
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)
    linarith
  have hlog6le : Real.log 6 ≤ 3 := by
    have h6 : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    linarith
  have hlogI : Real.log (4 / |(W / L).im|) ≤ Real.log (6 * ‖L₀‖) :=
    Real.log_le_log (div_pos (by norm_num) hpos) hLim6
  have hfac : ‖L₀‖ = ‖L₀ / W₀‖ * ‖W₀‖ := by
    rw [norm_div]
    field_simp
  have hprod : ‖L₀‖ ≤ (2 + ‖L₀ / W₀‖) * (2 + ‖W₀‖) := by
    have hx := norm_nonneg (L₀ / W₀)
    have ha := norm_nonneg W₀
    have hexp : (2 + ‖L₀ / W₀‖) * (2 + ‖W₀‖) = ‖L₀‖ + (2 * ‖L₀ / W₀‖ + 2 * ‖W₀‖ + 4) := by
      rw [hfac]
      ring
    rw [hexp]
    linarith
  have hp1 : (0:ℝ) < 2 + ‖L₀ / W₀‖ := by linarith [norm_nonneg (L₀ / W₀)]
  have hp2 : (0:ℝ) < 2 + ‖W₀‖ := by linarith
  have hlogL₀ : Real.log ‖L₀‖ ≤ Real.log (2 + ‖L₀ / W₀‖) + Real.log (2 + ‖W₀‖) := by
    rw [← Real.log_mul hp1.ne' hp2.ne']
    exact Real.log_le_log hL₀pos hprod
  have hKl0 : 0 < Kl := by linarith
  have hlogLre : Real.log ‖L₀‖ ≤ L₀.re / Kl := by
    rw [le_div_iff₀ hKl0]
    linarith [mul_le_mul_of_nonneg_left hlogL₀ hKl0.le]
  have hLre' : L₀.re / Kl ≤ (L.re + 1) / Kl :=
    div_le_div_of_nonneg_right (by linarith) hKl0.le
  have hlogfinal : Real.log (4 / |(W / L).im|) ≤ 3 + (L.re + 1) / Kl := by
    linarith
  exact ⟨hhalf, hratio, hLre3, hWre3, hcg1', hIm6, hlogfinal⟩

end Hilbert16.MixedLayers
