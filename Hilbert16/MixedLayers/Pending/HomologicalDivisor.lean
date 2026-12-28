import Hilbert16.MixedLayers.FastHomologicalDefs
noncomputable section

namespace Hilbert16.MixedLayers

open Set Hilbert16.Blueprint Hilbert16.Blueprint.Elimination
open scoped BigOperators

/-- Source: `08-mixed.tex:836–850,1084–1092`.

The reverse triangle inequality gives norm(a*h-m)>=m-norm(a*h)>=m/2>0. Use that nonzero divisor and norm_div, and divide by the positive lower bound. Derive the reverse triangle bound from norm_sub_norm_le or norm_sub_le if convenient.
Constants: uniform2*norm(h)/m for every integer state degree m>=1; no dependence on fast index. -/
theorem stateHomological_divisor_bound (a h : ℂ) (m : ℕ) (hm : 1 ≤ m)
    (hsep : ‖a * h‖ ≤ (m : ℝ) / 2) :
    a * h - (m : ℂ) ≠ 0 ∧
      ‖h / (a * h - (m : ℂ))‖ ≤ 2 * ‖h‖ / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    exact_mod_cast (show 0 < m by omega)
  have hnormm : ‖(m : ℂ)‖ = (m : ℝ) := by
    rw [Complex.norm_natCast]
  have hlower : (m : ℝ) / 2 ≤ ‖a * h - (m : ℂ)‖ := by
    have htriangle := norm_sub_norm_le (m : ℂ) (a * h)
    rw [hnormm, norm_sub_rev] at htriangle
    linarith
  have hhalfpos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  have hdiv_ne : a * h - (m : ℂ) ≠ 0 := by
    intro hzero
    have hnormzero : ‖a * h - (m : ℂ)‖ = 0 := norm_eq_zero.mpr hzero
    linarith
  refine ⟨hdiv_ne, ?_⟩
  rw [norm_div]
  calc
    ‖h‖ / ‖a * h - (m : ℂ)‖ ≤ ‖h‖ / ((m : ℝ) / 2) :=
      div_le_div_of_nonneg_left (norm_nonneg h) hhalfpos hlower
    _ = 2 * ‖h‖ / (m : ℝ) := by
      field_simp [ne_of_gt hmpos]

end Hilbert16.MixedLayers
