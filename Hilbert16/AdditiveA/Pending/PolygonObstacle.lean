import Hilbert16.Blueprint.Elimination.AdditiveLinearization.AdditivePolygon
import Hilbert16.Blueprint.PrimitiveModels
/-! # Polygon membership from the obstacle inequality -/

noncomputable section

namespace Hilbert16.AdditiveA

open Hilbert16.Blueprint.Elimination

/- Proof sketch. Unfold `additivePolygon`. `|w.re| ≤ ‖w‖ ≤ 2R < factor R`
(`Complex.abs_re_le_norm`, `8 < factor`, `0 < R`), so both real-part bounds hold (`abs_lt`).
`factor R - |w.re| ≥ 8R - 2R = 6R`, so `slope (factor R - |w.re|) > 2 · 6R > 2R ≥ ‖w‖ ≥ |w.im|`
(`Complex.abs_im_le_norm`, `nlinarith` with `2 < slope`). The obstacle conjunct is `hobs`. -/
/-- A point of modulus at most twice the outer frozen modulus that clears the
obstacle line lies in the lateral polygon. Source: `06-additive.tex:193–213`. -/
theorem mem_additivePolygon_of_obstacle {factor slope obstacle tilt q R : ℝ} {upper : Bool}
    (hfactor : 8 < factor) (hslope : 2 < slope) (hR : 0 < R) {w : ℂ} (hw : ‖w‖ ≤ 2 * R)
    (hobs : obstacle * q - tilt * |w.re| < (if upper then w.im else -w.im)) :
    w ∈ additivePolygon factor slope obstacle tilt q R upper := by
  have hre_norm : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
  have him_norm : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hfactorR : 8 * R < factor * R :=
    mul_lt_mul_of_pos_right hfactor hR
  have hre : |w.re| < factor * R := by
    linarith
  have hgap : 6 * R < factor * R - |w.re| := by
    linarith
  have hgap_pos : 0 < factor * R - |w.re| := by
    linarith
  have hgap_scaled : 12 * R < 2 * (factor * R - |w.re|) := by
    linarith
  have hslope_gap : 2 * (factor * R - |w.re|) <
      slope * (factor * R - |w.re|) :=
    mul_lt_mul_of_pos_right hslope hgap_pos
  have him : |w.im| < slope * (factor * R - |w.re|) := by
    have hlarge : 2 * R < slope * (factor * R - |w.re|) := by
      linarith
    exact lt_of_le_of_lt (le_trans him_norm hw) hlarge
  change -factor * R < w.re ∧ w.re < factor * R ∧
    |w.im| < slope * (factor * R - |w.re|) ∧
      obstacle * q - tilt * |w.re| < (if upper then w.im else -w.im)
  rcases abs_lt.mp hre with ⟨hre_lower, hre_upper⟩
  exact ⟨by nlinarith [hre_lower], hre_upper, him, hobs⟩

end Hilbert16.AdditiveA
