import Hilbert16.PackageProofs.RetainedContours.Construction.Trig
/-!
# Pointwise comparisons of band phases

Real inequalities at one point of a working room. The inputs are the phase
`θ` of the own band, the phases of later nodes, their real parts, the signed
height `s` and the rates `Λ`, related by the angular estimates with relative
error `e`. All statements are elementary.
-/

noncomputable section

namespace Hilbert16.PackageProofs.RetainedContours

open Real

/-- A later phase differs from the own phase by at most the rate gap. -/
theorem later_cos_upper {e s R Λj Λi θj θi : ℝ} (he0 : 0 ≤ e) (he : e ≤ 1) (hR : 0 < R)
    (hΛ : Λi ≤ Λj) (hs : |s| ≤ 2 / R)
    (hgap : |θj - θi - s * (Λj - Λi)| ≤ e * |s| * (Λj - Λi)) :
    cos θi ≤ cos θj + 4 * (Λj - Λi) / R := by
  have h1 : |θj - θi| ≤ |s| * (Λj - Λi) * (1 + e) := by
    have h := abs_sub_abs_le_abs_sub (θj - θi) (s * (Λj - Λi))
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hΛ)] at h
    nlinarith [abs_nonneg s]
  have h2 : |s| * (Λj - Λi) * (1 + e) ≤ 4 * (Λj - Λi) / R := by
    have hd : 0 ≤ Λj - Λi := sub_nonneg.2 hΛ
    calc |s| * (Λj - Λi) * (1 + e) ≤ 2 / R * (Λj - Λi) * 2 := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hs hd) (by linarith)
            (by linarith) (by positivity)
      _ = 4 * (Λj - Λi) / R := by ring
  linarith [cos_le_cos_add θj θi]

/-- For nonnegative height a later phase lies between `0` and the own phase. -/
theorem later_phase_between {e s Λj Λi θj θi : ℝ} (he : e ≤ 1) (hs0 : 0 ≤ s)
    (hΛi : 0 ≤ Λi) (hΛ : Λi ≤ Λj)
    (hθi : |θi - s * Λi| ≤ e * |s| * Λi)
    (hgap : |θj - θi - s * (Λj - Λi)| ≤ e * |s| * (Λj - Λi)) :
    0 ≤ θi ∧ θi ≤ θj := by
  rw [abs_of_nonneg hs0] at hθi hgap
  have hd : 0 ≤ Λj - Λi := sub_nonneg.2 hΛ
  constructor
  · nlinarith [(abs_le.1 hθi).1, mul_nonneg hs0 hΛi]
  · nlinarith [(abs_le.1 hgap).1, mul_nonneg hs0 hd]

/-- Lower bound for a later cosine once the height is at least `c/Λj`. -/
theorem later_cos_lower {e s c Λj Λi θj θi : ℝ} (he : e ≤ 1 / 100) (hs0 : 0 ≤ s)
    (hsc : c / Λj ≤ s) (hΛi : 0 ≤ Λi) (hΛ : Λi ≤ Λj)
    (hθj : θj ≤ π / 2)
    (hθi : |θi - s * Λi| ≤ e * |s| * Λi)
    (hgap : |θj - θi - s * (Λj - Λi)| ≤ e * |s| * (Λj - Λi)) :
    2 / π * (c * (99 / 100) * ((Λj - Λi) / Λj)) ≤ cos θi := by
  obtain ⟨h0, h1⟩ := later_phase_between (by linarith) hs0 hΛi hΛ hθi hgap
  have hb := (cos_bounds_near_vertical h0 (le_trans h1 hθj)).1
  rw [abs_of_nonneg hs0] at hgap
  have hd : 0 ≤ Λj - Λi := sub_nonneg.2 hΛ
  have hsd : c * ((Λj - Λi) / Λj) ≤ s * (Λj - Λi) := by
    have : c / Λj * (Λj - Λi) ≤ s * (Λj - Λi) := mul_le_mul_of_nonneg_right hsc hd
    calc c * ((Λj - Λi) / Λj) = c / Λj * (Λj - Λi) := by ring
      _ ≤ _ := this
  have hgl : s * (Λj - Λi) * (99 / 100) ≤ θj - θi := by
    nlinarith [(abs_le.1 hgap).1, mul_nonneg hs0 hd]
  have : c * (99 / 100) * ((Λj - Λi) / Λj) ≤ π / 2 - θi := by nlinarith
  calc 2 / π * (c * (99 / 100) * ((Λj - Λi) / Λj)) ≤ 2 / π * (π / 2 - θi) :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ ≤ cos θi := hb

/-- The later real parts on a good contour. -/
theorem good_later_cos {e s a Λj Λi θj θi : ℝ} (he : e ≤ 1 / 100) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1 / 10) (hθj : θj = arccos a) (hs0 : 0 ≤ s) (hs : s ≤ 2 / Λj)
    (hΛj : 0 < Λj) (hΛi : 0 ≤ Λi) (hΛ : Λi ≤ Λj)
    (hθjs : |θj - s * Λj| ≤ e * |s| * Λj)
    (hθi : |θi - s * Λi| ≤ e * |s| * Λi)
    (hgap : |θj - θi - s * (Λj - Λi)| ≤ e * |s| * (Λj - Λi)) :
    1 / 2 * (a + (Λj - Λi) / Λj) ≤ cos θi ∧ cos θi ≤ 4 * (a + (Λj - Λi) / Λj) := by
  obtain ⟨h0, h1⟩ := later_phase_between (by linarith) hs0 hΛi hΛ hθi hgap
  have hθ2 : θj ≤ π / 2 := by rw [hθj]; exact arccos_le_pi_div_two.2 ha0
  obtain ⟨ha_lo, ha_hi⟩ := pi_div_two_sub_arccos ha0 (by linarith)
  rw [← hθj] at ha_lo ha_hi
  have hpi : π < 3.15 := pi_lt_d2
  have hpi' : 3 < π := pi_gt_three
  rw [abs_of_nonneg hs0] at hθjs hgap
  have hd : 0 ≤ Λj - Λi := sub_nonneg.2 hΛ
  -- the height is at least `1/Λj`
  have hsl : 1 / Λj ≤ s := by
    have hθl : 1.01 ≤ θj := by nlinarith
    have : 1.01 ≤ s * Λj * (1 + e) := by nlinarith [(abs_le.1 hθjs).2]
    have hsΛ : 0 ≤ s * Λj := mul_nonneg hs0 hΛj.le
    have := mul_le_mul_of_nonneg_left he hsΛ
    rw [div_le_iff₀ hΛj]; nlinarith
  have hsd1 : (Λj - Λi) / Λj ≤ s * (Λj - Λi) := by
    have := mul_le_mul_of_nonneg_right hsl hd
    calc (Λj - Λi) / Λj = 1 / Λj * (Λj - Λi) := by ring
      _ ≤ _ := this
  have hsd2 : s * (Λj - Λi) ≤ 2 * ((Λj - Λi) / Λj) := by
    have := mul_le_mul_of_nonneg_right hs hd
    calc s * (Λj - Λi) ≤ 2 / Λj * (Λj - Λi) := this
      _ = 2 * ((Λj - Λi) / Λj) := by ring
  have hgl : s * (Λj - Λi) * (99 / 100) ≤ θj - θi := by
    nlinarith [(abs_le.1 hgap).1, mul_nonneg hs0 hd]
  have hgu : θj - θi ≤ s * (Λj - Λi) * (101 / 100) := by
    nlinarith [(abs_le.1 hgap).2, mul_nonneg hs0 hd]
  obtain ⟨hb1, hb2⟩ := cos_bounds_near_vertical h0 (le_trans h1 hθ2)
  set D := (Λj - Λi) / Λj
  have hD : 0 ≤ D := div_nonneg hd hΛj.le
  constructor
  · have hx : (99 / 100) * (a + D) ≤ π / 2 - θi := by nlinarith
    have : 1 / 2 * (a + D) ≤ 2 / π * ((99 / 100) * (a + D)) := by
      rw [show 2 / π * ((99 / 100) * (a + D)) = (99 / 50) / π * (a + D) by ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hx (show (0:ℝ) ≤ 2 / π by positivity)]
  · have hx : π / 2 - θi ≤ 4 * (a + D) := by nlinarith
    linarith

/-- The sine of a phase near the vertical direction. -/
theorem sin_near_vertical {θ c : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ π / 2) (hc0 : 0 ≤ c)
    (hc : cos θ ≤ c) (hc1 : c ≤ 1 / 10) : 99 / 100 ≤ sin θ := by
  have hcos0 : 0 ≤ cos θ := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) h1
  have := sin_ge_of_cos_le h0 (by linarith [pi_pos]) (c := c) (by rwa [abs_of_nonneg hcos0])
    (by linarith)
  nlinarith

end Hilbert16.PackageProofs.RetainedContours
