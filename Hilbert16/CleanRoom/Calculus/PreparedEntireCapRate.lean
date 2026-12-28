import Hilbert16.CleanRoom.Calculus.PreparedFreeTowerBounds
/-! # Real speed of the entire free-gap continuation -/

set_option autoImplicit false
noncomputable section

namespace Hilbert16.CleanRoom

/-- Differentiate the entire cap with (x'=x) and (y'=vy).
The input functions are the actual uncapped exponential and the tuned
child scale of the free rule. See `02-flags.tex:289–322,426–447`. -/
theorem entireCap_hasDerivAt {x y : ℝ → ℝ} {t v : ℝ}
    (hx : HasDerivAt x (x t) t) (hy : HasDerivAt y (v * y t) t) (nonzero : y t ≠ 0) :
    let ratio := x t / y t
    HasDerivAt (fun u => y u * (1 - Real.exp (-(x u / y u))))
      (y t * (v * (1 - Real.exp (-ratio) - ratio * Real.exp (-ratio)) +
        ratio * Real.exp (-ratio))) t := by
  intro ratio
  have quotient : HasDerivAt (fun u => x u / y u) (ratio * (1 - v)) t := by
    refine (hx.div hy nonzero).congr_deriv ?_
    dsimp only [ratio]
    field_simp
  have term : HasDerivAt (fun u => 1 - Real.exp (-(x u / y u)))
      (0 - Real.exp (-ratio) * -(ratio * (1 - v))) t :=
    (hasDerivAt_const t (1 : ℝ)).sub quotient.neg.exp
  refine (hy.mul term).congr_deriv ?_
  simp only [zero_sub]
  dsimp only [ratio]
  ring

/-- The entire capped gap has positive speed comparable from below by
its own value and from above by the speed of its controlling child times
that value. See `02-flags.tex:426–447`. -/
theorem entireCap_speedBounds {y ratio v : ℝ} (yPositive : 0 < y)
    (ratioPositive : 0 < ratio) (vOne : 1 ≤ v) :
    let g := y * (1 - Real.exp (-ratio))
    let speed := y * (v * (1 - Real.exp (-ratio) - ratio * Real.exp (-ratio)) +
      ratio * Real.exp (-ratio))
    0 < g ∧ g ≤ speed ∧ speed ≤ v * g := by
  intro g speed
  have expSmall : Real.exp (-ratio) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (neg_lt_zero.mpr ratioPositive)
  have lowerTerm : 0 ≤ 1 - Real.exp (-ratio) - ratio * Real.exp (-ratio) := by
    have inverse := mul_le_mul_of_nonneg_right (Real.add_one_le_exp ratio) (Real.exp_pos (-ratio)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at inverse
    linarith only [inverse]
  have factor : 0 ≤ v - 1 := sub_nonneg.mpr vOne
  have lower : (1 - Real.exp (-ratio)) ≤
      v * (1 - Real.exp (-ratio) - ratio * Real.exp (-ratio)) + ratio * Real.exp (-ratio) := by
    nlinarith only [mul_nonneg factor lowerTerm]
  have upper : v * (1 - Real.exp (-ratio) - ratio * Real.exp (-ratio)) + ratio * Real.exp (-ratio) ≤
      v * (1 - Real.exp (-ratio)) := by
    nlinarith only [mul_nonneg factor (mul_nonneg ratioPositive.le (Real.exp_pos (-ratio)).le)]
  exact ⟨mul_pos yPositive (sub_pos.mpr expSmall), mul_le_mul_of_nonneg_left lower yPositive.le,
    (mul_le_mul_of_nonneg_left upper yPositive.le).trans_eq (by dsimp only [g]; ring)⟩

#print axioms entireCap_hasDerivAt
#print axioms entireCap_speedBounds

end Hilbert16.CleanRoom
