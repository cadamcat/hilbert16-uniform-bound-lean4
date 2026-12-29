import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Hilbert16.SafeColumns.Lattice
/-!
# Sweep stability on an exceptional collar window

A large exceptional constant `D` gives the preceding logarithm the speed
`≳ e^D`. Its collar window `|f_p(u) - f_p(u_*)| ≤ C log(2 + D)` therefore has
real width `O(e^{-D} log(2 + D))`. On this window the polynomially controlled
speed `Z_j Λ_j` of the sweep changes by a bounded factor, so the sweep moves by
`e^{-D} poly(D) = o(1)`. Source: 02-flags.tex:900–917.
-/

noncomputable section

namespace Hilbert16.SafeColumns

open Set

/-- A lower bound for the derivative gives a lower bound for the change. -/
theorem mul_abs_sub_le_of_le_deriv {F : ℝ → ℝ} {s0 m u t : ℝ} (hF : Differentiable ℝ F)
    (hm : ∀ s, s0 ≤ s → m ≤ deriv F s) (hm0 : 0 ≤ m) (hu : s0 ≤ u) (ht : s0 ≤ t) :
    m * |t - u| ≤ |F t - F u| := by
  rcases lt_trichotomy u t with h | h | h
  · obtain ⟨ξ, hξ, heq⟩ := exists_sub_eq_deriv_mul hF h
    have hξm := hm ξ (by linarith [hξ.1])
    have hpos : 0 < t - u := sub_pos.mpr h
    rw [abs_of_pos hpos, heq, abs_of_nonneg (mul_nonneg (hm0.trans hξm) hpos.le)]
    exact mul_le_mul_of_nonneg_right hξm hpos.le
  · subst h; simp
  · obtain ⟨ξ, hξ, heq⟩ := exists_sub_eq_deriv_mul hF h
    have hξm := hm ξ (by linarith [hξ.1])
    have hpos : 0 < u - t := sub_pos.mpr h
    rw [abs_sub_comm t u, abs_sub_comm (F t) (F u), abs_of_pos hpos, heq,
      abs_of_nonneg (mul_nonneg (hm0.trans hξm) hpos.le)]
    exact mul_le_mul_of_nonneg_right hξm hpos.le

/-- Mean value bound on a real segment. -/
theorem abs_sub_le_of_abs_deriv_le_uIcc {f : ℝ → ℝ} {V u t : ℝ} (hf : Differentiable ℝ f)
    (hV : ∀ s ∈ uIcc u t, |deriv f s| ≤ V) : |f t - f u| ≤ V * |t - u| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := deriv f)
    (s := uIcc u t) (fun s _ => (hf s).hasDerivAt.hasDerivWithinAt)
    (fun s hs => by rw [Real.norm_eq_abs]; exact hV s hs) (convex_uIcc u t)
    left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using this

end Hilbert16.SafeColumns
