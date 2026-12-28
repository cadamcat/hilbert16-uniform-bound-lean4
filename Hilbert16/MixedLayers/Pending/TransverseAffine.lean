import Hilbert16.MixedLayers.SmallActualDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Filter Hilbert16.Blueprint Hilbert16.Blueprint.Elimination Hilbert16.OneRateLayers
open scoped BigOperators Topology

/-- Source: `08-mixed.tex:724–746`.

Openness follows from strict inequalities of continuous norm and imaginary part. For h nonzero, the imaginary part of (a+b*h)*conj(h) has modulus |a|*|Im h|; bound it by norm(a+b*h)*norm(h), apply the sector inequality and cancel norm(h). The sector excludes h0.
Constants: sector norm(h)<1 and norm(h)/2<|Im h|; bound independent of real b. -/
theorem mixedSmall_transverse_spec : IsOpen mixedSmallTransverse ∧ ∀ (a b : ℝ) (h : ℂ), h ∈ mixedSmallTransverse →
    |a| / 2 ≤ ‖(a : ℂ) + (b : ℂ) * h‖ := by
  constructor
  · change IsOpen ({h : ℂ | ‖h‖ < 1} ∩ {h : ℂ | ‖h‖ / 2 < |h.im|})
    exact (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (continuous_norm.div_const 2) Complex.continuous_im.abs)
  · intro a b h hh
    change ‖h‖ < 1 ∧ ‖h‖ / 2 < |h.im| at hh
    rcases hh with ⟨_, hsector⟩
    have hnorm : 0 < ‖h‖ := by
      have hIm := Complex.abs_im_le_norm h
      by_contra hn
      have hz : ‖h‖ = 0 := by
        have := norm_nonneg h
        linarith
      rw [hz] at hsector hIm
      linarith
    by_cases ha : a = 0
    · simp [ha]
      positivity
    have himag : (((a : ℂ) + (b : ℂ) * h) * starRingEnd ℂ h).im = -a * h.im := by
      simp [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im]
      ring
    have hproduct : |a| * |h.im| ≤ ‖(a : ℂ) + (b : ℂ) * h‖ * ‖h‖ := by
      calc
        |a| * |h.im| = |(((a : ℂ) + (b : ℂ) * h) * starRingEnd ℂ h).im| := by
          rw [himag]
          simp [abs_mul]
        _ ≤ ‖((a : ℂ) + (b : ℂ) * h) * starRingEnd ℂ h‖ := Complex.abs_im_le_norm _
        _ = ‖(a : ℂ) + (b : ℂ) * h‖ * ‖h‖ := by simp [norm_mul]
    have hsector' : |a| * (‖h‖ / 2) < |a| * |h.im| :=
      mul_lt_mul_of_pos_left hsector (abs_pos.mpr ha)
    have hbound : |a| / 2 * ‖h‖ < ‖(a : ℂ) + (b : ℂ) * h‖ * ‖h‖ := by
      calc
        |a| / 2 * ‖h‖ = |a| * (‖h‖ / 2) := by ring
        _ < |a| * |h.im| := hsector'
        _ ≤ ‖(a : ℂ) + (b : ℂ) * h‖ * ‖h‖ := hproduct
    have hquot : |a| / 2 < ‖(a : ℂ) + (b : ℂ) * h‖ :=
      (mul_lt_mul_iff_of_pos_right hnorm).mp hbound
    exact le_of_lt hquot

end Hilbert16.MixedLayers
