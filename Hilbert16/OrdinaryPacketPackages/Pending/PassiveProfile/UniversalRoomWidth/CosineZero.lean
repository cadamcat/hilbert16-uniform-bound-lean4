import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
noncomputable section
namespace Hilbert16.OrdinaryPacketPackages.UniversalRoomWidth

theorem first_cosine_zero {u : ℝ} (hu : 1 ≤ u) :
    ∃ t : ℝ, 0 < t ∧ t < 4 / Real.exp u ∧
      Real.exp u * Real.sin t = Real.pi / 2 := by
  have he := Real.exp_pos u
  have he2 : 2 < Real.exp u := Real.exp_one_gt_two.trans_le (Real.exp_le_exp.mpr hu)
  let a := Real.pi / (2 * Real.exp u)
  have ha0 : 0 < a := by dsimp [a]; positivity
  have ha1 : a < 1 := by
    dsimp [a]
    apply (div_lt_one (by positivity)).2
    linarith [Real.pi_lt_four]
  refine ⟨Real.arcsin a, Real.arcsin_pos.2 ha0, ?_, ?_⟩
  · have hs := Real.mul_le_sin (Real.arcsin_pos.2 ha0).le (Real.arcsin_le_pi_div_two a)
    rw [Real.sin_arcsin (by linarith : -1 ≤ a) ha1.le] at hs
    have hs' : 2 * Real.arcsin a ≤ a * Real.pi := by
      apply (div_le_iff₀ Real.pi_pos).1
      simpa [div_mul_eq_mul_div] using hs
    have hprod := mul_le_mul_of_nonneg_right hs' he.le
    have hcancel : a * Real.pi * Real.exp u = Real.pi ^ 2 / 2 := by
      dsimp [a]
      field_simp
    rw [hcancel] at hprod
    have hbound : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
    apply (lt_div_iff₀ he).2
    nlinarith
  · rw [Real.sin_arcsin (by linarith : -1 ≤ a) ha1.le]
    dsimp [a]
    field_simp

end Hilbert16.OrdinaryPacketPackages.UniversalRoomWidth
