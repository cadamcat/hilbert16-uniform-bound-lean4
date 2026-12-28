import Hilbert16.MixedLayers.RetainedMeromorphicDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:596–609`.

Multiply a+b*h by conj(h). Its imaginary part is -a*Im(h), because b*norm(h)^2 is real. The modulus of an imaginary part is at most the complex norm. Norm_mul and norm_conj give the inequality, including h0.
Constants: unconditional real a,b and complex h; no fixed angular lower bound. -/
theorem norm_real_affine_mul_im_le (a b : ℝ) (h : ℂ) : |a| * |h.im| ≤ ‖(a : ℂ) + (b : ℂ) * h‖ * ‖h‖ := by
  have him : (((a : ℂ) + (b : ℂ) * h) * star h).im = -a * h.im := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  calc
    |a| * |h.im| = |a * h.im| := (abs_mul _ _).symm
    _ = |(((a : ℂ) + (b : ℂ) * h) * star h).im| := by
      rw [him]
      simp [abs_mul]
    _ ≤ ‖((a : ℂ) + (b : ℂ) * h) * star h‖ := Complex.abs_im_le_norm _
    _ = ‖(a : ℂ) + (b : ℂ) * h‖ * ‖h‖ := by
      rw [Complex.norm_mul]
      simp [Complex.star_def]

end Hilbert16.MixedLayers
