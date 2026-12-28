import Mathlib.Analysis.Complex.Basic
/-!
# The imaginary part of a ratio of clocks with a cosine gap
-/

noncomputable section

namespace Hilbert16.MixedLayers

/- Proof sketch. `L ≠ 0` and `W / L = W * conj L / ‖L‖²` (`Complex.div_re`/`Complex.div_im`, `Complex.normSq_eq_norm_sq`),
so `(W / L).im = (W.im * L.re - W.re * L.im) / ‖L‖²` and `‖W / L‖ = ‖W‖ / ‖L‖`. From the gap and `L.re ≤ ‖L‖`:
`W.re ≤ ‖W‖ / 4`, so `W.im² = ‖W‖² - W.re² ≥ (15/16) ‖W‖²` (`Complex.sq_norm`/`Complex.normSq_apply`) and
`|W.im| ≥ (3/4) ‖W‖`; also `|W.re * L.im| ≤ W.re ‖L‖ ≤ ‖W‖ L.re / 4` (`Complex.abs_im_le_norm`). Hence
`|W.im L.re - W.re L.im| ≥ (3/4) ‖W‖ L.re - (1/4) ‖W‖ L.re = ‖W‖ L.re / 2` and
`|(W / L).im| ≥ ‖W‖ L.re / (2 ‖L‖²) = ‖W / L‖ L.re / (2 ‖L‖)`. -/
/-- A clock whose cosine is at most a quarter of the other's has a ratio with a large imaginary part:
`|Im (W / L)| ≥ ‖W / L‖ Re L / (2 ‖L‖)`. -/
theorem abs_im_div_ge_of_cosGap {L W : ℂ} (hL : 0 < L.re) (hW : 0 ≤ W.re)
    (hgap : 4 * ‖L‖ * W.re ≤ ‖W‖ * L.re) :
    ‖W / L‖ * L.re / (2 * ‖L‖) ≤ |(W / L).im| := by
  -- Moduli and coordinate bounds.
  have hLre : L.re ≤ ‖L‖ := Complex.re_le_norm L
  have hLim : |L.im| ≤ ‖L‖ := Complex.abs_im_le_norm L
  have hl : 0 < ‖L‖ := lt_of_lt_of_le hL hLre
  have hl' : ‖L‖ ≠ 0 := hl.ne'
  have hr0 : 0 ≤ ‖W‖ := norm_nonneg W
  have hr2 : ‖W‖ ^ 2 = W.re * W.re + W.im * W.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  -- The cosine gap: 4 W.re ≤ ‖W‖, since W.re ≤ ‖W‖ and the gap is measured against ‖L‖ ≥ L.re.
  have hcgap : 4 * W.re ≤ ‖W‖ := by
    have h1 : ‖W‖ * L.re ≤ ‖W‖ * ‖L‖ := mul_le_mul_of_nonneg_left hLre hr0
    have h2 : 4 * ‖L‖ * W.re ≤ ‖W‖ * ‖L‖ := le_trans hgap h1
    have h3 : (4 * W.re - ‖W‖) * ‖L‖ ≤ 0 := by linarith
    have h4 : 4 * W.re - ‖W‖ ≤ 0 := by
      by_contra hcon
      have := mul_pos (not_le.mp hcon) hl
      linarith
    linarith
  -- Imaginary part of W: |W.im| ≥ (3/4) ‖W‖, because W.re² ≤ ‖W‖²/16.
  have hd : 3 * ‖W‖ / 4 ≤ |W.im| := by
    have hsq : (3 * ‖W‖ / 4) ^ 2 ≤ W.im ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hcgap) hW, mul_nonneg (sub_nonneg.2 hcgap) hr0]
    have h3 : 0 ≤ 3 * ‖W‖ / 4 := by positivity
    have h4 := sq_le_sq.1 hsq
    rwa [abs_of_nonneg h3] at h4
  -- Cross term: |W.re * L.im| ≤ ‖W‖ L.re / 4.
  have hcross : W.re * |L.im| ≤ ‖W‖ * L.re / 4 := by
    have h1 : W.re * |L.im| ≤ W.re * ‖L‖ := mul_le_mul_of_nonneg_left hLim hW
    nlinarith
  -- Imaginary part of the quotient.
  have hdiv : (W / L).im = (W.im * L.re - W.re * L.im) / ‖L‖ ^ 2 := by
    rw [Complex.div_im, ← Complex.sq_norm]
    ring
  have hnorm : ‖W / L‖ = ‖W‖ / ‖L‖ := norm_div W L
  -- Lower bound on the numerator |W.im L.re - W.re L.im| ≥ ‖W‖ L.re / 2.
  have hkey : ‖W‖ * L.re / 2 ≤ |W.im * L.re - W.re * L.im| := by
    have h1 := abs_sub_abs_le_abs_sub (W.im * L.re) (W.re * L.im)
    rw [abs_mul, abs_mul, abs_of_pos hL, abs_of_nonneg hW] at h1
    have h2 : 3 * ‖W‖ / 4 * L.re ≤ |W.im| * L.re :=
      mul_le_mul_of_nonneg_right hd hL.le
    linarith
  -- Rewrite the left-hand side as (‖W‖ L.re / 2) / ‖L‖².
  have hlhs : ‖W / L‖ * L.re / (2 * ‖L‖) = (‖W‖ * L.re / 2) / ‖L‖ ^ 2 := by
    rw [hnorm]
    field_simp
  rw [hdiv, hlhs, abs_div, abs_of_pos (pow_pos hl 2)]
  exact div_le_div_of_nonneg_right hkey (sq_nonneg _)

end Hilbert16.MixedLayers
