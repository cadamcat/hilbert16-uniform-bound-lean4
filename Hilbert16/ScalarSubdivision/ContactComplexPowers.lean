import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Hilbert16.Blueprint.Controls
import Hilbert16.ScalarSubdivision.ComplexUnitBounds
/-! # Complex contact powers on a fixed neighborhood of zero -/

noncomputable section

namespace Hilbert16.ScalarSubdivision

open Set Hilbert16.Blueprint

def contactComplexPower (r : ℝ) (z : ℂ) : ℂ := (1 + z) ^ (r : ℂ)

theorem contactComplexPower_analytic (r : ℝ) :
    AnalyticOnNhd ℂ (contactComplexPower r) (Metric.ball 0 (1 / 2)) := by
  intro z hz
  have hz' : ‖z‖ < 1 / 2 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
  have hreal : 0 < (1 + z).re := by
    have h := (Complex.abs_re_le_norm z).trans_lt hz'
    rw [Complex.add_re, Complex.one_re]
    linarith [neg_abs_le z.re]
  exact (analyticAt_const.add analyticAt_id).cpow analyticAt_const (Or.inl hreal)

theorem contactComplexPower_zero (r : ℝ) : contactComplexPower r 0 = 1 := by
  simp [contactComplexPower]

theorem contactComplexPower_real (r y : ℝ) (hy : 0 ≤ 1 + y) :
    contactComplexPower r (y : ℂ) = (Real.rpow (1 + y) r : ℝ) := by
  simpa only [contactComplexPower, Real.rpow_eq_pow, Complex.ofReal_add, Complex.ofReal_one]
    using (Complex.ofReal_cpow hy r).symm

/-- The finitely many contact powers become uniformly close to one on
one complex disk, fixed by the exponent list and the requested tolerance.
Source: 09-subdivision.tex:130–146,243–261. -/
theorem contactComplexPowers_close {N : ℕ} (r : Fin N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 2 ∧ ∀ z : ℂ, ‖z‖ < η →
      ∀ i, ‖contactComplexPower (r i) z - 1‖ < ε := by
  let F : ℂ → ComplexSpace N := fun z i => contactComplexPower (r i) z
  have hc : ContinuousAt F 0 := continuousAt_pi.mpr (fun i =>
    (contactComplexPower_analytic (r i) 0 (Metric.mem_ball_self (by norm_num))).continuousAt)
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), min_le_right _ _, fun z hz i => ?_⟩
  have hdist : dist z 0 < δ := by
    rw [dist_zero_right]
    exact hz.trans_le (min_le_left _ _)
  have hnorm : ‖F z - F 0‖ < ε := by simpa only [dist_eq_norm] using hb hdist
  have heq : (F z - F 0) i = contactComplexPower (r i) z - 1 := by
    simp only [Pi.sub_apply, F, contactComplexPower_zero]
  exact (heq ▸ norm_le_pi_norm (F z - F 0) i).trans_lt hnorm

#print axioms contactComplexPower_analytic
#print axioms contactComplexPower_real
#print axioms contactComplexPowers_close

end Hilbert16.ScalarSubdivision
