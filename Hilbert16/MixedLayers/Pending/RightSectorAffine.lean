import Hilbert16.MixedLayers.RetainedMeromorphicDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:544–548`.

Square the norm and use Re(h)>=-norm(h)/2. For a,b>=0, a^2+2ab*Re(h)+b^2*norm(h)^2 is at least3a^2/4, by the square(b*norm(h)-a/2)^2. This implies the weaker bound a/2<=norm(a+b*h).
Constants: sector away from the negative real direction; bound independent of b. -/
theorem norm_real_add_nonneg_mul_rightSector (a b : ℝ) (h : ℂ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : -‖h‖ / 2 ≤ h.re) :
    a / 2 ≤ ‖(a : ℂ) + (b : ℂ) * h‖ := by
  have hnormSq : ‖(a : ℂ) + (b : ℂ) * h‖ ^ 2 =
      (a + b * h.re) ^ 2 + (b * h.im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im, zero_add]
    ring
  have hnormH : ‖h‖ ^ 2 = h.re ^ 2 + h.im ^ 2 := by
    calc
      ‖h‖ ^ 2 = Complex.normSq h := Complex.sq_norm _
      _ = h.re ^ 2 + h.im ^ 2 := by rw [Complex.normSq_apply]; ring
  have hnormSq' : ‖(a : ℂ) + (b : ℂ) * h‖ ^ 2 =
      a ^ 2 + 2 * a * b * h.re + b ^ 2 * ‖h‖ ^ 2 := by
    rw [hnormSq, hnormH]
    ring
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hcross : a * b * (-‖h‖ / 2) ≤ a * b * h.re :=
    mul_le_mul_of_nonneg_left hh hab
  have hsq : (a / 2) ^ 2 ≤ ‖(a : ℂ) + (b : ℂ) * h‖ ^ 2 := by
    nlinarith [hnormSq', hcross, sq_nonneg (b * ‖h‖ - a / 2)]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq

end Hilbert16.MixedLayers
