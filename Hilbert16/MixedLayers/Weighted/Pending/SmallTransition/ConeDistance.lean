import Mathlib.Analysis.Complex.Basic
/-!
# Distance of a point of a cone to an edge line
-/

noncomputable section

namespace Hilbert16.MixedLayers

open Complex

/- Proof sketch. `(starRingEnd ℂ ((x : ℂ) * u + (y : ℂ) * w) * w).im = x * (starRingEnd ℂ u * w).im`, because
`(starRingEnd ℂ w * w).im = 0` (`Complex.conj_mul'` or `Complex.normSq` form) and `x, y` are real
(`map_add`, `map_mul`, `Complex.conj_ofReal`, `Complex.mul_im`, `simp; ring`). Then `|z.im| ≤ ‖z‖`
(`Complex.abs_im_le_norm`) and `‖conj v * w‖ = ‖v‖ * ‖w‖`. -/
/-- The coefficient `x` of `x u + y w` is controlled by its norm: `|x| |Im (conj u · w)| ≤ ‖x u + y w‖ ‖w‖`. -/
theorem abs_mul_abs_im_le_norm_add_mul (u w : ℂ) (x y : ℝ) :
    |x| * |(starRingEnd ℂ u * w).im| ≤ ‖(x : ℂ) * u + (y : ℂ) * w‖ * ‖w‖ := by
  -- The imaginary part of `conj (x u + y w) * w` is `x` times that of `conj u * w`.
  have hsplit : starRingEnd ℂ ((x : ℂ) * u + (y : ℂ) * w) * w
      = (x : ℂ) * (starRingEnd ℂ u * w) + (y : ℂ) * (starRingEnd ℂ w * w) := by
    rw [map_add, map_mul, map_mul]
    simp only [Complex.conj_ofReal]
    ring
  have key : (starRingEnd ℂ ((x : ℂ) * u + (y : ℂ) * w) * w).im
      = x * (starRingEnd ℂ u * w).im := by
    rw [hsplit]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  calc |x| * |(starRingEnd ℂ u * w).im|
      = |x * (starRingEnd ℂ u * w).im| := by rw [abs_mul]
    _ = |(starRingEnd ℂ ((x : ℂ) * u + (y : ℂ) * w) * w).im| := by rw [key]
    _ ≤ ‖starRingEnd ℂ ((x : ℂ) * u + (y : ℂ) * w) * w‖ := abs_im_le_norm _
    _ = ‖(x : ℂ) * u + (y : ℂ) * w‖ * ‖w‖ := by
        rw [norm_mul, Complex.norm_conj]

end Hilbert16.MixedLayers
