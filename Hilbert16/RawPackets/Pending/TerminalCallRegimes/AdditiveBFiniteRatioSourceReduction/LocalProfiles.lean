import Hilbert16.TerminalModels.BoundedActionInverse
import Hilbert16.TerminalModels.BoundedActionProfiles
import Hilbert16.TerminalModels.BoundedActionTime
import Hilbert16.TerminalModels.ComplexActionProfiles
import Hilbert16.TerminalModels.ComplexActionTime
/-! # Physical endpoint powers in local additive action coordinates

Right powers use the physical endpoint of the same local positive inverse.
The action endpoint is a distinct quantity. Both exponent signs and the
exact speed coefficient are retained. Source: 10-terminal.tex:521–555;
11-counting.tex:734–767.
-/

set_option autoImplicit false
noncomputable section
namespace Hilbert16.RawPackets.AdditiveBActionNormalization
open Set Filter Hilbert16.TerminalModels
open scoped Topology

/-- The final time of the same independent local action family. -/
def finalArgument (w : (ℂ × ℂ) × ℂ) : (ℂ × ℂ) × ℂ := (w.1, 1)

theorem analyticAt_finalArgument (w : (ℂ × ℂ) × ℂ) :
    AnalyticAt ℂ finalArgument w := analyticAt_fst.prod analyticAt_const

/-- Both local times use the same holomorphic positive-inverse branch. -/
def profileDomain : Set ((ℂ × ℂ) × ℂ) :=
  complexActionTimeDomain ∩ finalArgument ⁻¹' complexActionTimeDomain

theorem profileDomain_open : IsOpen profileDomain :=
  complexActionTimeDomain_open.inter (complexActionTimeDomain_open.preimage
    (continuous_iff_continuousAt.mpr fun w => (analyticAt_finalArgument w).continuousAt))

/-- A right power is anchored at the physical final endpoint. -/
def rightPower (p : ℝ) (w : (ℂ × ℂ) × ℂ) : ℂ :=
  complexActionStartProfile p w / complexActionStartProfile p (finalArgument w)

theorem analyticOnNhd_rightPower (p : ℝ) : AnalyticOnNhd ℂ (rightPower p) profileDomain := by
  intro w hw
  exact (analyticOnNhd_complexActionStartProfile p w hw.1).div
    ((analyticOnNhd_complexActionStartProfile p _ hw.2).comp (analyticAt_finalArgument w))
    (Complex.exp_ne_zero _)

/-- The holomorphic right power restricts to the exact signed real ratio. -/
theorem rightPower_real (p : ℝ) (w : (ℝ × ℝ) × ℝ)
    (hw : w ∈ boundedActionTimeDomain)
    (hfinal : (w.1, (1 : ℝ)) ∈ boundedActionTimeDomain) :
    rightPower p (actionComplexify w) =
      ((boundedActionTime w.1 w.2 / boundedActionTime w.1 1) ^ p : ℝ) := by
  have hmap : finalArgument (actionComplexify w) = actionComplexify (w.1, (1 : ℝ)) := by
    simp [finalArgument, actionComplexify]
  have hy : 0 ≤ boundedActionTime w.1 w.2 :=
    (lt_trans (by norm_num) (boundedActionCoordinate_spec (boundedActionArgument w) hw).1).le
  have hy₁ : 0 ≤ boundedActionTime w.1 1 :=
    (lt_trans (by norm_num)
      (boundedActionCoordinate_spec (boundedActionArgument (w.1, (1 : ℝ))) hfinal).1).le
  rw [rightPower, hmap, complexActionStartProfile_real p w hw,
    complexActionStartProfile_real p (w.1, (1 : ℝ)) hfinal]
  simp only [boundedActionStartProfile, ← Complex.ofReal_div, Real.div_rpow hy hy₁]

/-- The multiplicative action-state speed has a nonzero implicit divisor. -/
def speed (w : (ℂ × ℂ) × ℂ) : ℂ :=
  complexActionTime w / (complexActionTime w + w.1.1)

theorem analyticOnNhd_speed : AnalyticOnNhd ℂ speed complexActionTimeDomain := by
  intro w hw
  exact (analyticOnNhd_complexActionTime w hw).div
    ((analyticOnNhd_complexActionTime w hw).add (analyticAt_fst.comp analyticAt_fst))
    (complexActionTime_divisor w hw)

theorem speed_real (w : (ℝ × ℝ) × ℝ) (hw : w ∈ boundedActionTimeDomain) :
    speed (actionComplexify w) =
      (boundedActionTime w.1 w.2 / (boundedActionTime w.1 w.2 + w.1.1) : ℝ) := by
  rw [speed, complexActionTime_real w hw]
  simp only [actionComplexify, Complex.ofReal_div, Complex.ofReal_add]

/-- The positive inverse is monotone throughout a nonnegative local time
interval, for either sign of the logarithmic correction. -/
theorem time_monotone (δ M : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M) :
    MonotoneOn (boundedActionTime (δ, M)) (Icc (0 : ℝ) 1) := by
  have hdom (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 3 / 4 < 1 + M * t := by
    nlinarith only [mul_nonneg hM ht.1]
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · intro t ht
    exact (hasDerivAt_boundedActionTime δ M t hδ (hdom t ht)).continuousAt.continuousWithinAt
  · intro t ht
    exact (hasDerivAt_boundedActionTime δ M t hδ (hdom t (interior_subset ht))).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hasDerivAt_boundedActionTime δ M t hδ (hdom t (interior_subset ht))).deriv]
    exact div_nonneg (mul_nonneg hM
      (le_trans (by norm_num) (boundedActionTime_ge_one δ M t hδ hM (interior_subset ht).1)))
      (lt_trans (by norm_num) (boundedActionTime_spec δ M t hδ
        (hdom t (interior_subset ht))).2.2).le

/-- Negative powers are bounded at the local initial end, while positive
powers are bounded at its physical final end. -/
theorem signed_slow_power_le_one (δ M t p : ℝ) (hδ : |δ| < 1 / 4) (hM : 0 ≤ M)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ (if p < 0 then boundedActionTime (δ, M) t ^ p
      else (boundedActionTime (δ, M) t / boundedActionTime (δ, M) 1) ^ p) ∧
    (if p < 0 then boundedActionTime (δ, M) t ^ p
      else (boundedActionTime (δ, M) t / boundedActionTime (δ, M) 1) ^ p) ≤ 1 := by
  have hy := boundedActionTime_ge_one δ M t hδ hM ht.1
  have hy₁ := boundedActionTime_ge_one δ M 1 hδ hM (by norm_num)
  have hypos : 0 < boundedActionTime (δ, M) t := lt_of_lt_of_le zero_lt_one hy
  have hy₁pos : 0 < boundedActionTime (δ, M) 1 := lt_of_lt_of_le zero_lt_one hy₁
  split_ifs with hp
  · exact ⟨(Real.rpow_pos_of_pos hypos p).le, Real.rpow_le_one_of_one_le_of_nonpos hy hp.le⟩
  · refine ⟨(Real.rpow_pos_of_pos (div_pos hypos hy₁pos) p).le,
      Real.rpow_le_one (div_nonneg hypos.le hy₁pos.le) ?_ (le_of_not_gt hp)⟩
    exact (div_le_one hy₁pos).mpr
      (time_monotone δ M hδ hM ht (right_mem_Icc.mpr zero_le_one) ht.2)

end Hilbert16.RawPackets.AdditiveBActionNormalization
