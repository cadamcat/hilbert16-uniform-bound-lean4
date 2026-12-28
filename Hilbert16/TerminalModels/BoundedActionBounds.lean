import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionTime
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

theorem boundedActionEndRatio_bounds (delta M s : ℝ)
    (hd : |delta| < 1 / 4) (hM : 0 ≤ M) (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < boundedActionTime (delta, M) s / (1 + M) ∧
      boundedActionTime (delta, M) s / (1 + M) ≤ 4 / 3 := by
  have hden : 0 < 1 + M := by linarith only [hM]
  have hy := boundedActionTime_ge_one delta M s hd hM hs.1
  refine ⟨div_pos (lt_of_lt_of_le zero_lt_one hy) hden, ?_⟩
  apply (div_le_iff₀ hden).mpr
  have hb := (boundedActionTime_bounds delta M s hd hM hs.1).2
  have hMs := mul_le_mul_of_nonneg_left hs.2 hM
  nlinarith only [hb, hMs]

/-- Negative powers use the initial endpoint and positive powers the final
endpoint; their bounds are independent of the action ratio.
Source: 10-terminal.tex:325–347. -/
theorem boundedActionProfile_bounds (delta M s r : ℝ)
    (hd : |delta| < 1 / 4) (hM : 0 ≤ M) (hs : s ∈ Icc (0 : ℝ) 1) :
    (r ≤ 0 → 0 < boundedActionStartProfile r ((delta, M), s) ∧
      boundedActionStartProfile r ((delta, M), s) ≤ 1) ∧
    (0 ≤ r → 0 < boundedActionEndProfile r ((delta, M), s) ∧
      boundedActionEndProfile r ((delta, M), s) ≤ (4 / 3 : ℝ) ^ r) := by
  have hy := boundedActionTime_ge_one delta M s hd hM hs.1
  have hb := boundedActionEndRatio_bounds delta M s hd hM hs
  constructor
  · intro hr
    exact ⟨Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hy) r,
      Real.rpow_le_one_of_one_le_of_nonpos hy hr⟩
  · intro hr
    exact ⟨Real.rpow_pos_of_pos hb.1 r, Real.rpow_le_rpow hb.1.le hb.2 hr⟩

theorem boundedActionForcingCoefficient_bounds (delta M s : ℝ)
    (hd : |delta| < 1 / 4) (hM : 0 ≤ M) (hs : 0 ≤ s) :
    0 ≤ boundedActionForcingCoefficient ((delta, M), s) ∧
      boundedActionForcingCoefficient ((delta, M), s) ≤ (4 / 3 : ℝ) * M := by
  have hy := boundedActionTime_ge_one delta M s hd hM hs
  have hdelta := (abs_lt.mp hd).1
  have hden : 0 < boundedActionTime (delta, M) s + delta := by
    linarith only [hy, hdelta]
  constructor
  · exact div_nonneg hM hden.le
  · change M / (boundedActionTime (delta, M) s + delta) ≤ (4 / 3 : ℝ) * M
    apply (div_le_iff₀ hden).mpr
    nlinarith only [hy, hdelta, hM,
      mul_nonneg hM (show 0 ≤ boundedActionTime (delta, M) s + delta - 3 / 4 by
        linarith only [hy, hdelta])]

#print axioms boundedActionTime_bounds
#print axioms boundedActionProfile_bounds
#print axioms boundedActionForcingCoefficient_bounds

end Hilbert16.TerminalModels
