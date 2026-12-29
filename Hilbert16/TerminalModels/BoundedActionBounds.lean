import Hilbert16.TerminalModels.BoundedActionProfiles
/-! # Uniform real-interval bounds for bounded-action profiles -/

noncomputable section

namespace Hilbert16.TerminalModels

open Set

/-- The actual positive implicit solution has quantitative bounds for every
nonnegative normalized clock. Source: 10-terminal.tex:333–347. -/
theorem boundedActionTime_bounds (delta M s : ℝ)
    (hd : |delta| < 1 / 4) (hM : 0 ≤ M) (hs : 0 ≤ s) :
    1 + (4 / 5 : ℝ) * M * s ≤ boundedActionTime (delta, M) s ∧
      boundedActionTime (delta, M) s ≤ 1 + (4 / 3 : ℝ) * M * s := by
  let y := boundedActionTime (delta, M) s
  have hy : 1 ≤ y := boundedActionTime_ge_one delta M s hd hM hs
  have hpos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hlog : 0 ≤ Real.log y := Real.log_nonneg hy
  have hlogupper : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hpos
  have hspec : y + delta * Real.log y = 1 + M * s :=
    (boundedActionTime_spec delta M s hd (by nlinarith only [mul_nonneg hM hs])).2.1
  have hdelta := abs_lt.mp hd
  have hl : -(1 / 4 : ℝ) * Real.log y ≤ delta * Real.log y :=
    mul_le_mul_of_nonneg_right hdelta.1.le hlog
  have hu : delta * Real.log y ≤ (1 / 4 : ℝ) * Real.log y :=
    mul_le_mul_of_nonneg_right hdelta.2.le hlog
  constructor <;> change _ ≤ _ <;> nlinarith only [hspec, hl, hu, hlogupper]

end Hilbert16.TerminalModels
