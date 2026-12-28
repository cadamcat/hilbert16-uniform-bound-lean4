import Hilbert16.MixedLayers.Weighted.Pending.SmallTransition.SectorDefs
/-!
# Open cones as annular sectors
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex

/- Proof sketch. Put `t := w / u`; `Im t = Im (conj u * w) / ‖u‖² > 0`, so `φ := arg t ∈ (0, π)` and `u ≠ 0`.
Write `x • u + y • w = u * (x + y * t)`. For `x, y > 0`, `s := x + y t` has `Im s = y Im t > 0` and
`Im (conj s * t) = x Im t > 0`, so `arg s ∈ (0, φ)` (`Complex.arg_lt_pi_iff`, `Complex.arg_pos`-style lemmas, or
`arg s = arg t - arg (t / s)` with both arguments in `(0, π)`). Then `x • u + y • w = ρ * exp ((θ₁ + arg s) I)` with
`ρ = ‖x • u + y • w‖` (`Complex.abs_mul_exp_arg_mul_I` for `u` and `s`; `exp_add`), and `θ₁ + arg s ∈ (θ₁, θ₁ + φ)`.
Off the closed cone: if `x • u + y • w = ρ exp (θ I)` with `ρ ∈ [r₀, R]`, `r₀ > 0`, `θ ∈ [θ₁, θ₁ + φ]`, then
`s = (ρ / ‖u‖) exp ((θ - θ₁) I)` has angle `α := θ - θ₁ ∈ [0, φ]`; writing `s = x' + y' t` with real
`y' = Im s / Im t ≥ 0` (since `sin α ≥ 0`) and `x' = Im (conj s * t) / Im t ≥ 0` (since `sin (φ - α) ≥ 0`), uniqueness of
the real coordinates (`t ∉ ℝ`) gives `x = x' ≥ 0`, `y = y' ≥ 0`, contradicting `x < 0 ∨ y < 0`. -/

/-- A complex number with positive imaginary part has positive argument. -/
private lemma cone_arg_pos {z : ℂ} (hz : 0 < z.im) : 0 < arg z := by
  have h0 : 0 ≤ arg z := arg_nonneg_iff.mpr hz.le
  by_contra h
  have harg : arg z = 0 := le_antisymm (not_lt.mp h) h0
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr (fun h' => by rw [h'] at hz; simp at hz)
  have hs := sin_arg z
  rw [harg, Real.sin_zero] at hs
  have := div_pos hz hn
  linarith

/-- If `0 ≤ arg w`, `arg z ≤ π` and `Im (conj z * w) > 0`, then `arg z < arg w`. -/
private lemma cone_arg_lt_of_cross {z w : ℂ} (hw : 0 ≤ arg w) (hz : arg z ≤ Real.pi)
    (hc : 0 < (starRingEnd ℂ z * w).im) : arg z < arg w := by
  have hcross : (starRingEnd ℂ z * w).im = ‖z‖ * ‖w‖ * Real.sin (arg w - arg z) := by
    have h1 := norm_mul_cos_arg z
    have h2 := norm_mul_sin_arg z
    have h3 := norm_mul_cos_arg w
    have h4 := norm_mul_sin_arg w
    rw [Real.sin_sub, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linear_combination (-(‖w‖ * Real.sin (arg w))) * h1 + (-z.re) * h4
      + (‖w‖ * Real.cos (arg w)) * h2 + z.im * h3
  by_contra h
  have h' : arg w ≤ arg z := not_lt.mp h
  have hsin : Real.sin (arg w - arg z) ≤ 0 :=
    Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
  have hprod : ‖z‖ * ‖w‖ * Real.sin (arg w - arg z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsin
  linarith

/-- Polar form of a product: the moduli multiply and the arguments add. -/
private lemma cone_mul_eq_polar (a b : ℂ) :
    a * b = ((‖a‖ * ‖b‖ : ℝ) : ℂ) * exp (((arg a + arg b : ℝ) : ℂ) * I) := by
  conv_lhs => rw [← norm_mul_exp_arg_mul_I a, ← norm_mul_exp_arg_mul_I b]
  push_cast
  rw [add_mul, Complex.exp_add]
  ring

/-- A point of the open cone spanned by `u` and the counterclockwise later `w`, at distance in `(r₀, R)` from the vertex,
lies in the open annular sector between the angles `arg u` and `arg u + arg (w / u)`. -/
theorem inSector_of_cone (V u w : ℂ) (huw : 0 < (starRingEnd ℂ u * w).im) {x y r₀ R : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hr₀ : r₀ < ‖(x : ℂ) * u + (y : ℂ) * w‖) (hR : ‖(x : ℂ) * u + (y : ℂ) * w‖ < R) :
    InSector V r₀ R (arg u) (arg u + arg (w / u)) (V + ((x : ℂ) * u + (y : ℂ) * w)) := by
  unfold InSector
  have hu : u ≠ 0 := by
    rintro rfl
    simp at huw
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t = w / u := ⟨_, rfl⟩
  rw [← ht]
  have hw : w = u * t := by
    rw [ht]
    field_simp
  -- `conj u * w = ‖u‖² t`, hence `Im t > 0`
  have hconj : starRingEnd ℂ u * w = ((‖u‖ ^ 2 : ℝ) : ℂ) * t := by
    rw [hw, ← mul_assoc, Complex.conj_mul', Complex.ofReal_pow]
  have ht_im : 0 < t.im := by
    have h : 0 < ‖u‖ ^ 2 * t.im := by
      have h0 := huw
      rw [hconj, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at h0
      exact h0
    by_contra hneg
    have hneg' : t.im ≤ 0 := not_lt.mp hneg
    have hprod : ‖u‖ ^ 2 * t.im ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hneg'
    linarith
  -- `x u + y w = u s` with `s = x + y t`, and `0 < arg s < arg t`
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s = (x : ℂ) + (y : ℂ) * t := ⟨_, rfl⟩
  have hz : (x : ℂ) * u + (y : ℂ) * w = u * s := by
    rw [hs, hw]
    ring
  have hs_re : s.re = x + y * t.re := by
    rw [hs]
    simp
  have hs_im : s.im = y * t.im := by
    rw [hs]
    simp
  have hs_pos : 0 < s.im := by
    rw [hs_im]
    exact mul_pos hy ht_im
  have hcs : 0 < (starRingEnd ℂ s * t).im := by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im, hs_re, hs_im]
    have e : (x + y * t.re) * t.im + -(y * t.im) * t.re = x * t.im := by ring
    rw [e]
    exact mul_pos hx ht_im
  have harg_s : 0 < arg s := cone_arg_pos hs_pos
  have harg_lt : arg s < arg t := cone_arg_lt_of_cross (arg_nonneg_iff.mpr ht_im.le) (arg_le_pi s) hcs
  refine ⟨‖(x : ℂ) * u + (y : ℂ) * w‖, ⟨hr₀, hR⟩, arg u + arg s, ⟨?_, ?_⟩, ?_⟩
  · linarith
  · linarith
  · rw [hz, norm_mul]
    congr 1
    exact cone_mul_eq_polar u s

end Hilbert16.MixedLayers
